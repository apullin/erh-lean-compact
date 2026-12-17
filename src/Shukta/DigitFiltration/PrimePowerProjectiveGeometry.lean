module

public import Shukta.DigitFiltration.OrthogonalDigitDecompositions
public import Mathlib
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Shukta.DigitFiltration.ProjectiveLineNorms

/-! Develops common-ray distances and prime-power digit actions, constructs flat cones from compatible opposite families, and proves slice rank and ternary jet estimates. -/

section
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
  rw [box_ray_shifts_of_pairing_additive x' _ _ (by simp [smul_box_smul_same, cone_pairing_smul_right, add_mul]), smul_box_smul_same]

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

-- @[keep_shukta_api]
theorem two_generator_cone_is_additive (x x' : M.F) : IsFlatSubcone {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp⟩,
    fun c _ ⟨a, b, h⟩ ↦ ⟨c * a, c * b, by rw [h, smul_box_distrib, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ ↦ ⟨a + c, b + d, by rw [h, h', box_two_generator_combinations]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  simp (disch := simp [smul_box_smul_same, cone_pairing_smul_right, add_mul]) only [box_two_generator_combinations, pairing_two_ray_shifts_formula,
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

/-- The distance after convolving both filtrations along a common ray converges to its infimum. -/
theorem tendsto_common_ray_shift_dist (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 ↦ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (commonRayDistance Ξ x y)) :=
  (RankedSubspaceSystem.tendsto_convolution_dist_iInf Ξ x y).congr fun _ ↦ by
    rw [cone_box_comm x, cone_box_comm y]

theorem ray_dist_nonneg (Ξ x y : M.F) : 0 ≤ commonRayDistance Ξ x y := Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem ray_dist_le_dist (Ξ x y : M.F) : commonRayDistance Ξ x y ≤ dist x y := by
  unfold commonRayDistance
  grw [ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ 0]
  simp

theorem ray_dist_comm (Ξ x y : M.F) : commonRayDistance Ξ x y = commonRayDistance Ξ y x := by simp [commonRayDistance, dist_comm]

theorem ray_dist_triangle (Ξ x y z : M.F) : commonRayDistance Ξ x z ≤ commonRayDistance Ξ x y + commonRayDistance Ξ y z := by
  obtain ⟨_, _, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simpa only [ray_dist_eq_transport_dist g] using dist_triangle _ _ _

theorem ray_dist_smul (Ξ x y : M.F) (c : ℝ≥0) : commonRayDistance Ξ (c • x) (c • y) = c * commonRayDistance Ξ x y := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp [ray_dist_eq_transport_dist g, d.filtration_morphism_smul, dist_smul_eq_mul_dist]

theorem ray_equiv_of_common_shift_eq {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : IsReductionCompatible Ξ x y :=
  le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ t).trans_eq (by simp [h])) (ray_dist_nonneg ..)

-- @[keep_shukta_api]
theorem IsReductionCompatible.slopeMeasure {Ξ x y : M.F} (h : IsReductionCompatible Ξ x y) :
    x.slopeMeasure = y.slopeMeasure ∧ radialNorm x = radialNorm y ∧ conePairing Ξ x = conePairing Ξ y := by
  obtain ⟨_, d, _, g⟩ := RankedSubspaceSystem.exists_asymptotic_filtration_model M Ξ
  simp only [IsReductionCompatible, ray_dist_eq_transport_dist g, dist_eq_zero] at h
  rw [← d.morphism_filtration_slope_measure x, ← d.morphism_filtration_slope_measure y,
    ← d.morphism_filtration_norm x, ← d.morphism_filtration_norm y, cone_pairing_comm Ξ, cone_pairing_comm Ξ,
    ← g.cone_pairing_eq_joint_moment, ← g.cone_pairing_eq_joint_moment, h]
  simp

theorem ray_equiv_zero_iff_eq {x y : M.F} : IsReductionCompatible 0 x y ↔ x = y := by
  simp [IsReductionCompatible, commonRayDistance]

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
  have h0 i (_ : i ∈ range (N + 1)) : 0 ≤ w i := by positivity
  have h1 : ∑ i ∈ range (N + 1), w i = 1 := by simp [w]; field_simp
  have hx := (weighted_barycenter_pairing_bounds _ _ x h0 h1).2
  have hb := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (d.pairing_opposite_add_nonpos (x i) (localSubspaceOrderHom x N)) (h0 i hi)
  rw [← localSubspaceOrderHom] at hx
  simp only [h, hx] at hb
  have he := hb.trans ((weighted_barycenter_pairing_bounds _ _ _ h0 h1).1 _)
  rw [← localSubspaceOrderHom] at he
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

theorem modular_digit_eq_iff_coordinate_eq (hq : 2 ≤ q) {l} {ω ω'} :
    tensorFunctional q l ω = tensorFunctional q l ω' ↔ ω (digitCoordinate q l) = ω' (digitCoordinate q l) := by
  have h (ω : DigitSampleSpace) := (ω (digitCoordinate q l)).isLt.trans_eq (show AlphabetFamily.size _ = q from Nat.sub_add_cancel hq)
  simp [tensorFunctional, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev ω :=
  linearCombination (ZMod q) fun l ↦ tensorFunctional q (ι l) ω

theorem eval_finsupp_single_one ω l : ev q ι ω (single l 1) = tensorFunctional q (ι l) ω := by simp [ev]

open Classical in
def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) : DigitSampleSpace := fun n ↦
  if h : ∃ l, digitCoordinate q (ι l) = n then Fin.ofNat _ (ev q ι ω (f (single h.choose 1))).val else ω n

theorem eval_pull_endomorphism (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) ω a :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  change _ = ((ev q ι ω).comp f) a
  apply LinearMap.congr_fun
  ext l
  have : NeZero q := ⟨by omega⟩
  have e : ∃ k, digitCoordinate q (ι k) = digitCoordinate q (ι l) := ⟨l, rfl⟩
  simp [ev, pull, tensorFunctional, ι.injective (congrArg Prod.snd e.choose_spec),
    show AlphabetFamily.size (digitCoordinate q (ι l)) = q from Nat.sub_add_cancel hq]

theorem pull_identity_endomorphism (hq : 2 ≤ q) (ω : DigitSampleSpace) : pull ι (1 : Module.End (ZMod q) _) ω = ω := by
  funext n
  rcases em (∃ l, digitCoordinate q (ι l) = n) with ⟨l, rfl⟩ | hn
  · apply (modular_digit_eq_iff_coordinate_eq hq).1
    simp only [← eval_finsupp_single_one, eval_pull_endomorphism ι hq]
    rfl
  · simp [pull, hn]

theorem pull_endomorphism_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : DigitSampleSpace) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  funext n
  rcases em (∃ l, digitCoordinate q (ι l) = n) with ⟨l, rfl⟩ | hn
  · apply (modular_digit_eq_iff_coordinate_eq hq).1
    simp only [← eval_finsupp_single_one, eval_pull_endomorphism ι hq]
    rfl
  · simp [pull, hn]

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

open HasSpliceSupportBounds RenamingPerm

open Equiv Finset in
/-- A digit permutation induced by a basis map is supported on the selected finite block when the map fixes the complement and preserves the block. -/
theorem renaming_of_finsupp_basis_support (hq : 2 ≤ q) (π : Perm DigitSampleSpace) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) {T}
    (digitEvaluationFamily : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (¬∃ l, digitCoordinate q (ι l) = n) → π.symm ω n = ω n)
    (eventually_preserved_condition : ∀ l ∉ T, g (single l 1) = single l 1)
    (tendsto_of_approximation : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l ↦ digitCoordinate q (ι l)) := by
  classical
  rw [← π.symm_symm]
  apply renaming_symm
  refine ⟨fun ω ↦ complCoordPartition_iff.2 ?_, fun ω ω' h ↦ coordPartition_iff.2 ?_⟩
  · intro n hn
    rcases em (∃ l, digitCoordinate q (ι l) = n) with ⟨l, rfl⟩ | hl
    · apply (modular_digit_eq_iff_coordinate_eq hq).1
      rw [← eval_finsupp_single_one, digitEvaluationFamily, eventually_preserved_condition l (fun h ↦ hn (mem_image_of_mem _ h)), eval_finsupp_single_one]
    exact other ω n hl
  · intro n hn
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
    apply (modular_digit_eq_iff_coordinate_eq hq).1
    simp only [← eval_finsupp_single_one, digitEvaluationFamily]
    exact sum_congr rfl fun k hk ↦ by
      simp [tensorFunctional, coordPartition_iff.1 h _ (mem_image_of_mem _ (tendsto_of_approximation l hl hk))]

end Shukta.DigitFiltrations.LinearDigitRenamings
end
end
end
@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Shukta.DigitFiltrations

namespace LinearDigitRenamings
open Matrix

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s : Finset σ}
  {P : Matrix σ σ R → Prop}

/-- Allows distinct source and target rows, with a nonunit coefficient for additions crossing into the selected block. -/
def IsAdmissibleRowAddition (s : Finset σ) (l l' : σ) (c : R) : Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)

structure FrameActionData (s : Finset σ) (P : Matrix σ σ R → Prop) : Prop where
  scale : ∀ g (l : σ) (β : Rˣ), P g → P (g.updateRow l ((β : R) • g l))
  add : ∀ g (l l' : σ) (c : R), IsAdmissibleRowAddition s l l' c → P g → P (g.updateRow l (g l + c • g l'))

theorem is_unit_stable_under_row_ops : FrameActionData s (IsUnit : Matrix σ σ R → Prop) :=
  ⟨fun g l β ↦ by simp [isUnit_iff_isUnit_det, det_updateRow_smul], fun g l l' c h ↦ by simp [isUnit_iff_isUnit_det, det_updateRow_add_smul_self g h.1]⟩

structure EquivariantRankArrow (s t : Finset σ) (g : Matrix σ σ R) : Prop where
  unit : IsUnit g
  block : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done : ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0

variable [IsLocalRing R] {t : Finset σ} {g : Matrix σ σ R}


theorem EquivariantRankArrow.add (h : EquivariantRankArrow s t g) {l l' : σ} {c : R} (hc : IsAdmissibleRowAddition s l l' c) (hl' : l' ∉ t) :
    EquivariantRankArrow s t (g.updateRow l (g l + c • g l')) := by
  refine ⟨is_unit_stable_under_row_ops.add g l l' c hc h.unit, fun k hk k' hk' ↦ ?_, fun j hj k ↦ ?_⟩
  all_goals rcases eq_or_ne k l with rfl | hIdxEq
  · simpa using IsLocalRing.nonunits_add (h.block _ hk _ hk') fun hu ↦ if hl' : l' ∈ s then h.block l' hl' _ hk' (isUnit_of_mul_isUnit_right hu)
      else hc.2 hk hl' (isUnit_of_mul_isUnit_left hu)
  all_goals simp [updateRow_apply, h.block, h.done, *]
  aesop

open Finset in
theorem FrameActionData.induction (hP : FrameActionData s P) (h1 : P 1) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) : P g := by
  refine strongInduction (p := fun u ↦ ∀ g, EquivariantRankArrow s uᶜ g → P g) (fun u ih g h ↦ ?_) .univ g ⟨hg, hs, by simp⟩
  rcases u.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
  · convert h1
    ext l j
    simpa [one_apply] using h.done j (by simp) l
  obtain ⟨j, hju, hjs⟩ : ∃ j ∈ u, j ∈ s → ∀ l ∈ u, l ∈ s := by grind
  have hj : j ∉ uᶜ := by simpa
  have next := ih _ (erase_ssubset hju)
  simp only [compl_erase] at next
  have clear (w : Finset σ) (hjw : j ∉ w) {g} (h : EquivariantRankArrow s uᶜ g)
      (ho : g j j = 1) (hz : ∀ k ∉ w, g k j = if k = j then 1 else 0) : P g := by
    induction w using Finset.induction_on generalizing g with
    | empty => exact next _ ⟨h.unit, h.block, by simp_all [h.done]⟩
    | insert k w hk ih =>
      have ne : k ≠ j := by grind
      convert hP.add _ k j (g k j) ⟨ne, (h.block k · j)⟩
        (ih (by grind) (h.add (c := -g k j) ⟨ne, fun a b ↦ by simpa using h.block k a j b⟩ hj)
          (by simp [ne.symm, ho]) ?_) using 1
      · simp [ne.symm]
      · intro l hl
        rcases eq_or_ne l k with rfl | e
        · simp [ho, ne]
        · simpa [e] using hz l (by simp [e, hl])
  have hUnitPivotSuffices : ∀ {g}, EquivariantRankArrow s uᶜ g → IsUnit (g j j) → P g := by
    rintro g hg ⟨β, hb⟩
    convert hP.scale _ j β (clear (univ.erase j) (by simp) ⟨is_unit_stable_under_row_ops.scale (s := s) g j β⁻¹ hg.unit, fun k hk k' hk' ↦ ?_, fun i hi k ↦ ?_⟩ (by simp_all) (by simp_all)) using 1
    · simp [smul_smul]
    all_goals rcases eq_or_ne k j with rfl | hIdxEq <;> simp [updateRow_apply, hg.block, hg.done, *] <;> grind
  by_cases hSelectedIndex : IsUnit (g j j)
  · simp_all
  obtain ⟨h', e⟩ := h.unit.exists_left_inv
  obtain ⟨l, -, hl⟩ := IsLocalRing.exists_of_isUnit_sum (by simp [← mul_apply, e] : IsUnit (∑ l, h' j l * g l j))
  have hlt : l ∉ uᶜ := fun hl' ↦ by
    have := congrFun (congrFun e j) l
    simp [mul_apply, h.done l hl', (ne_of_mem_of_not_mem hl' hj).symm] at this
    simp_all
  have hc : IsAdmissibleRowAddition s j l (1 : R) :=
    by grind [IsAdmissibleRowAddition, Finset.mem_compl]
  convert hP.add _ j l (-1) ⟨hc.1, by simp_all⟩ (hUnitPivotSuffices (h.add hc hlt) ?_) using 1
  · simp [hc.1.symm]
  simpa [hSelectedIndex] using
    IsLocalRing.isUnit_or_isUnit_of_isUnit_add (by simp_all : IsUnit (g j j + g l j + -g j j))

end LinearDigitRenamings

variable (p : ℕ)

-- @[keep_shukta_api]
def reducedSubspaceHom (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

-- @[keep_shukta_api]
/-- Extracts the digit at a given position in the base expansion of the canonical modular representative. -/
def zmodBaseDigit (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)

-- @[keep_shukta_api]
/-- Drops the least significant digit of a prime-power residue and returns the remaining digits in the smaller residue ring. -/
def dropLowestDigit (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))

def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))

variable {p} [Fact p.Prime]

/-- The canonical ring homomorphism from a positive prime-power residue ring to residues modulo the base prime. -/
private def primePowerReductionHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem lowest_digit_eq_reduction {n : ℕ} x : zmodBaseDigit p 0 x = primePowerReductionHom p n x := by
  simp [zmodBaseDigit, primePowerReductionHom]

theorem zmod_truncate_eq_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    reducedSubspaceHom p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by simp [reducedSubspaceHom]

theorem zmod_truncate_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reducedSubspaceHom p j (x + y) = reducedSubspaceHom p j x + reducedSubspaceHom p j y := by simp [zmod_truncate_eq_cast_hom h, map_add]

theorem zmod_truncate_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reducedSubspaceHom p j (x * y) = reducedSubspaceHom p j x * reducedSubspaceHom p j y := by simp [zmod_truncate_eq_cast_hom h, map_mul]

theorem zmod_truncate_same_exponent {n : ℕ} (x : ZMod (p ^ n)) : reducedSubspaceHom p n x = x := ZMod.natCast_zmod_val x

theorem zmod_truncate_truncate {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    reducedSubspaceHom p i (reducedSubspaceHom p j x) = reducedSubspaceHom p i x := by simp only [reducedSubspaceHom, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p h)]


theorem is_unit_truncate_prime_power {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (reducedSubspaceHom p j x) := (zmod_truncate_eq_cast_hom h x).symm ▸ hx.map _

theorem is_unit_iff_lowest_digit_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ zmodBaseDigit p 0 x ≠ 0 := by
  rw [zmodBaseDigit, pow_zero, Nat.div_one, ne_eq, ZMod.natCast_eq_zero_iff,
    ← ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out n.succ_pos, ZMod.natCast_zmod_val]

private theorem dig {i j : ℕ} (h : i < j) (N : ℕ) : zmodBaseDigit p i (N : ZMod (p ^ j)) = ↑(N / p ^ i) := open Nat in by
  rw [zmodBaseDigit, ZMod.val_natCast, ← add_sub_of_le h.le, pow_add, mod_mul_right_div_self,
    ZMod.natCast_eq_natCast_iff', mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

-- @[keep_shukta_api]
theorem zmod_digit_truncate {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    zmodBaseDigit p i (reducedSubspaceHom p j x) = zmodBaseDigit p i x := dig h _

theorem digit_drop_lowest_digit (i j : ℕ) (x : ZMod (p ^ (j + 1))) : zmodBaseDigit p i (dropLowestDigit p j x) = zmodBaseDigit p (i + 1) x := open Nat ZMod in by
  rw [zmodBaseDigit, zmodBaseDigit, dropLowestDigit, val_cast_of_lt, Nat.div_div_eq_div_mul, ← pow_succ']
  exact Nat.div_lt_of_lt_mul $ pow_succ' p j ▸ val_lt x

theorem lowest_digit_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodBaseDigit p 0 (x + y) = zmodBaseDigit p 0 x + zmodBaseDigit p 0 y := by simp [zmodBaseDigit]

theorem lowest_digit_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    zmodBaseDigit p 0 (x * y) = zmodBaseDigit p 0 x * zmodBaseDigit p 0 y := by simp [zmodBaseDigit]

-- @[keep_shukta_api]
theorem equal_fiber_sizes_truncate {j n : ℕ} (h : j ≤ n) : HasEqualFiberSizes (reducedSubspaceHom p j : ZMod (p ^ n) → _) := by
  convert equal_fiber_sizes_of_surjective_add_hom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.ringHom_surjective _) using 1
  exact funext $ zmod_truncate_eq_cast_hom h

theorem bijective_prime_power_digit_expansion (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => zmodBaseDigit p i x := open Nat ZMod in by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦ val_injective _ ?_, by simp⟩
  have e (k) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with
    | zero => grind
    | succ k ih =>
      rw [mod_pow_succ, mod_pow_succ, ih (by omega)]
      congr 2
      simpa [zmodBaseDigit, natCast_eq_natCast_iff'] using congrFun h ⟨k, hk⟩
  simpa [mod_eq_of_lt (val_lt _)] using e n le_rfl

-- @[keep_shukta_api]
theorem bijective_low_digit_and_drop (j : ℕ) :
    Function.Bijective fun x => (zmodBaseDigit p 0 x, dropLowestDigit p j x) := open Nat ZMod in by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h ↦
    (bijective_prime_power_digit_expansion _).1 (funext ?_), by simp [pow_succ']⟩
  exact Fin.cases (congrArg Prod.fst h) fun i ↦ by
    simpa [digit_drop_lowest_digit] using congrArg (zmodBaseDigit p i) (congrArg Prod.snd h)

private theorem efs {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommGroup β] [AddCommGroup γ] (e : α ≃ β) (f : β →+ γ)
    (hf : Function.Surjective f) : HasEqualFiberSizes (f ∘ e) := fun c ↦ by
  rw [Fintype.card_congr e, ← equal_fiber_sizes_of_surjective_add_hom f hf c]
  exact congrArg (· * _) (Nat.card_congr $ e.subtypeEquiv fun _ ↦ Iff.rfl)

theorem equal_fiber_sizes_base_digit {i n : ℕ} (h : i < n) : HasEqualFiberSizes (zmodBaseDigit p i : ZMod (p ^ n) → _) :=
  efs (.ofBijective _ (bijective_prime_power_digit_expansion n)) (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ZMod p) ⟨i, h⟩) (Function.surjective_eval _)

-- @[keep_shukta_api]
theorem equal_fiber_sizes_drop_lowest_digit (j : ℕ) : HasEqualFiberSizes (dropLowestDigit p j) :=
  efs (.ofBijective _ (bijective_low_digit_and_drop j)) (.snd (ZMod p) _) Prod.snd_surjective

/-- The carry in addition after dropping the lowest digit depends only on the two lowest digits. -/
theorem exists_add_carry_of_low_digits (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    dropLowestDigit p j (x + y) = dropLowestDigit p j x + dropLowestDigit p j y + κ (zmodBaseDigit p 0 x) (zmodBaseDigit p 0 y) := open ZMod Nat in by
  refine ⟨fun a b ↦ if p ≤ a.val + b.val then 1 else 0, fun x y ↦ ?_⟩
  simp [-ZMod.natCast_val, dropLowestDigit, zmodBaseDigit, val_add, pow_succ' p j,
    mod_mul_right_div_self, Nat.add_div (Nat.Prime.pos Fact.out), apply_ite]
  simp_all

/-- The correction to multiplying the higher digits by a fixed residue depends only on the lowest input digit. -/
theorem exists_mul_carry_of_low_digit (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    dropLowestDigit p j (β * x) = reducedSubspaceHom p j β * dropLowestDigit p j x + κ (zmodBaseDigit p 0 x) := open Nat ZMod in by
  refine ⟨fun a ↦ ↑(β.val * a.val / p), fun x ↦ ?_⟩
  simp only [dropLowestDigit, reducedSubspaceHom, zmodBaseDigit, pow_zero, Nat.div_one, val_natCast, val_mul, pow_succ' p j, mod_mul_right_div_self, ZMod.natCast_mod]
  conv_lhs => rw [← mod_add_div x.val p, mul_add, mul_left_comm β.val p, add_mul_div_left _ _ (Nat.Prime.pos Fact.out)]
  grind

theorem drop_digit_and_low_digit_add_shift (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    dropLowestDigit p j (x + up p j y) = dropLowestDigit p j x + y ∧ zmodBaseDigit p 0 (x + up p j y) = zmodBaseDigit p 0 x := open Nat ZMod in by
  rw [show x + up p j y = ↑(x.val + p * y.val) by simp [up], lowest_digit_eq_reduction, map_natCast]
  simp only [dropLowestDigit, val_natCast, pow_succ' p j, mod_mul_right_div_self, ZMod.natCast_mod,
    add_mul_div_left _ _ (Nat.Prime.pos Fact.out)]
  simp [zmodBaseDigit]

theorem shift_digit_truncation_eq_mul_base (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (reducedSubspaceHom p j x) = p * x := by
  rw [up, reducedSubspaceHom, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

/-- A digit of a linear combination is a linear expression in the current input digits plus a correction depending on the lower digits. -/
theorem exists_digit_carry_for_weighted_sum {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      zmodBaseDigit p i (∑ α, a α * x α) = ∑ α, zmodBaseDigit p 0 (a α) * zmodBaseDigit p i (x α) + κ fun α => reducedSubspaceHom p i (x α) := open Nat Finset in by
  let b := p ^ i
  refine ⟨fun z ↦ ↑((∑ k, (a k).val * (z k).val) / b), fun x ↦ ?_⟩
  rw [show ∑ k, a k * x k = ↑((∑ k, (a k).val * ((x k).val % b)) +
      b * ∑ k, (a k).val * ((x k).val / b)) by
    simp [mul_sum, ← sum_add_distrib, mul_left_comm b, ← mul_add, mod_add_div], dig hi, add_mul_div_left _ _ (pow_pos (Nat.Prime.pos Fact.out) i)]
  simp [-ZMod.natCast_val, reducedSubspaceHom, zmodBaseDigit, b, add_comm]

open Filter


/-- The subgroup of linear automorphisms that fix all sufficiently large standard basis vectors. -/
def finitaryLinearAutomorphismGroup (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    simp_all
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    simp

/-- A bound sets a basis cutoff above which the map fixes vectors and below which their images remain in the initial block. -/
def finitaryLinearAutomorphismGroup.HasFiniteSupportBound {R : Type} [CommRing R] (g : finitaryLinearAutomorphismGroup R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n

open LinearDigitRenamings Finset Finsupp finitaryLinearAutomorphismGroup

theorem finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound {R : Type} [CommRing R] (g : finitaryLinearAutomorphismGroup R) : ∀ᶠ n in atTop, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n := by
  obtain ⟨N, h⟩ := eventually_atTop.1 g.2
  filter_upwards [eventually_ge_atTop N, tendsto_finset_range.eventually
    (eventually_ge_atTop ((range N).biUnion fun l ↦ (g.1 (single l 1)).support))] with n hn hb
  grind [HasFiniteSupportBound]

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def constraintProjection (a : ℕ →₀ ZMod q) : DigitSampleSpace → ZMod q := fun ω => a.sum fun l c => c * tensorFunctional q (ι l) ω

/-- Returns the finite set of modular digit coordinates for copy indices in the given prefix. -/
def prefixDigitCoordinates (n : ℕ) : Finset RichIndex := (Finset.range n).image fun l => digitCoordinate q (ι l)

/-- Constructs a homomorphism from finitary linear automorphisms to digit renamings compatible with linear forms and coordinate support bounds. -/
theorem exists_finitary_digit_renaming_hom : ∃ ρ : finitaryLinearAutomorphismGroup (ZMod q) →* DigitRenamingGroup, 2 ≤ q → ∀ g,
    (∀ a, renameDigits (ρ g) (constraintProjection q ι a) = constraintProjection q ι (g.1 a)) ∧
    ∀ n, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n → Renaming (ρ g).1 (prefixDigitCoordinates q ι n) := by
  by_cases hq : 2 ≤ q
  · have hr g n (h : HasFiniteSupportBound g n) := renaming_of_finsupp_basis_support ι hq (LinearDigitRenamings.generated_subspace_action ι hq g.1) g.1
      (eval_pull_endomorphism ι hq _) (fun ω n hn ↦ dif_neg hn) (T := range n) (by simpa using h.1) (by simpa using h.2)
    exact ⟨((LinearDigitRenamings.generated_subspace_action ι hq).comp (finitaryLinearAutomorphismGroup _).subtype).codRestrict _ fun g ↦
      (eventually_has_finite_support_bound g).exists.elim fun n h ↦ ⟨_, hr g n h⟩,
      fun _ g ↦ ⟨fun a ↦ funext fun ω ↦ eval_pull_endomorphism ι hq _ ω a, hr g⟩⟩
  simp_all

def asymptoticSlope : finitaryLinearAutomorphismGroup (ZMod q) →* DigitRenamingGroup := (exists_finitary_digit_renaming_hom q ι).choose

variable {q}

theorem finitary_rename_digit_linear_form (hq : 2 ≤ q) (g : finitaryLinearAutomorphismGroup (ZMod q)) (a) :
    renameDigits (asymptoticSlope q ι g) (constraintProjection q ι a) = constraintProjection q ι (g.1 a) := (exists_finitary_digit_renaming_hom q ι).choose_spec hq g |>.1 a

theorem finitary_renaming_on_prefix_support (hq : 2 ≤ q) {g : finitaryLinearAutomorphismGroup (ZMod q)} {n} (h : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) :
    Renaming (asymptoticSlope q ι g).1 (prefixDigitCoordinates q ι n) := (exists_finitary_digit_renaming_hom q ι).choose_spec hq g |>.2 n h

theorem digit_linear_form_single_one (l : ℕ) : constraintProjection q ι (Finsupp.single l 1) = tensorFunctional q (ι l) := funext fun ω ↦ eval_finsupp_single_one ι ω l

theorem hom_eval_add (a b) : constraintProjection q ι (a + b) = fun ω => constraintProjection q ι a ω + constraintProjection q ι b ω := funext fun ω ↦ map_add (ev q ι ω) a b

theorem digit_linear_form_smul (c : ZMod q) (a) : constraintProjection q ι (c • a) = fun ω => c * constraintProjection q ι a ω := funext fun ω ↦ (ev q ι ω).map_smul c a

theorem digit_linear_form_depends_on_prefix {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (constraintProjection q ι a) (prefixDigitCoordinates q ι n : Set RichIndex) := fun _ _ hω ↦
  sum_congr rfl fun _ hl ↦ by simp [tensorFunctional, hω _ (mem_image_of_mem _ (h hl))]

theorem prefix_digit_tuple_realizes_block (hq : 2 ≤ q) (n : ℕ) :
    (DigitBlock.replicatedSupport (prefixDigitCoordinates q ι n)).Is fun ω (l : Fin n) => tensorFunctional q (ι l) ω := by
  ext x y
  change _ ↔ coordPartition _ x y
  rw [coordPartition, Setoid.ker_def, Setoid.ker_def]
  simp only [funext_iff, Fin.forall_iff, Subtype.forall, modular_digit_eq_iff_coordinate_eq hq, prefixDigitCoordinates,
    DigitBlock.replicatedSupport, forall_mem_image, mem_range]

theorem finitary_renaming_on_support_union (hq : 2 ≤ q) {g : finitaryLinearAutomorphismGroup (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (asymptoticSlope q ι g).1 (s.image (fun l => digitCoordinate q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => digitCoordinate q (ι l)) := by
  rw [← image_union]
  refine renaming_of_finsupp_basis_support ι hq _ _ (fun ω a ↦ congrFun (finitary_rename_digit_linear_form ι hq g a) ω) (fun ω k hk ↦ ?_) ?_ ?_
  · obtain ⟨N, hN⟩ := (eventually_has_finite_support_bound g).exists
    simpa using (congrFun ((finitary_renaming_on_prefix_support ι hq hN).1
      ((asymptoticSlope q ι g).val.symm ω)) ⟨k, fun hm ↦ hk ⟨_, (mem_image.1 hm).choose_spec.2⟩⟩).symm
  all_goals grind

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Reduces every finitely supported coefficient from a prime-power residue ring to its prime residue field. -/
def reduceFinsuppModPrime (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (zmodBaseDigit p 0) (by simp [zmodBaseDigit])

/-- Provides the normalized prime residue section and its nilpotent kernel generator in a prime-power residue ring. -/
private def primeReductionLift (p n : ℕ) [Fact p.Prime] : ReductionLiftData (primePowerReductionHom p n) where
  sec c := c.val
  section_maps_zero := by simp
  section_maps_one := by rw [ZMod.val_one, Nat.cast_one]
  reduce_section_eq c := by simp
  π := p
  nil := ⟨n + 1, by aesop⟩
  dvd x h := by
    refine (ZMod.natCast_zmod_val x) ▸ map_dvd (Nat.castRingHom _) ?_
    simpa only [zmodBaseDigit, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] using (lowest_digit_eq_reduction x).trans h

private theorem reduce_mod_prime_eq_map_range a : reduceFinsuppModPrime a = LinearDigitRenamings.localSubspaceOrderHom (primePowerReductionHom p n) a := Finsupp.ext fun k ↦ lowest_digit_eq_reduction $ a k

/-- Finitary automorphisms reduce surjectively modulo the prime, with lifts that preserve any given finite basis support bound. -/
theorem exists_surjective_finitary_mod_prime : ∃ b : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))) →* finitaryLinearAutomorphismGroup (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a)) ∧ ∀ h m, finitaryLinearAutomorphismGroup.HasFiniteSupportBound h m → ∃ g, b g = h ∧ finitaryLinearAutomorphismGroup.HasFiniteSupportBound g m := open LinearEquiv in by
  let T := primeReductionLift p n
  let b : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))) →* finitaryLinearAutomorphismGroup (ZMod p) :=
    .mk' (fun g ↦ ⟨reduceFinsuppLinearEquiv (primePowerReductionHom p n) g.1, g.2.mono fun k hk ↦ by
        simp [reduceFinsuppLinearEquiv, reduce_end_apply_single_one, hk, reduce_finsupp_single]⟩)
      fun _ _ ↦ Subtype.ext $ toLinearMap_injective $ reduce_finsupp_end_mul _ ..
  have lift h m (hm : HasFiniteSupportBound h m) :
      ∃ g, b g = h ∧ HasFiniteSupportBound g m := by
    obtain ⟨g, hg, hv⟩ := T.exists_linear_equiv_lift_with_basis h.1 _ (fun _ ↦ T.reduce_lift_finsupp _)
    have fix k (hk : m ≤ k) : g (single k 1) = single k 1 := by
      rw [hv, hm.1 k hk, T.lift_finsupp_single_one]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl ↦ hv l ▸ (T.lift_finsupp_support_subset _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h ↦ ?_, fun g a ↦ ?_, lift⟩
  · let ⟨m, hm⟩ := (eventually_has_finite_support_bound h).exists
    grind
  · simp [reduce_mod_prime_eq_map_range]
    exact reduce_end_apply_reduce_vector _ g.1.toLinearMap a

theorem exists_finitary_map_standard_frame {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceFinsuppModPrime (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitaryLinearAutomorphismGroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := open Function in by
  obtain ⟨e, he, hae⟩ := exists_finitary_linear_equiv_of_indep _ h i
  let T := primeReductionLift p n
  obtain ⟨g, -, hg⟩ := T.exists_linear_equiv_lift_with_basis e
    (extend i a fun k ↦ T.lift (e (single k 1))) fun k ↦ by
    rcases em (∃ l, i l = k) with ⟨l, rfl⟩ | hk
    · simp [i.injective.extend_apply, hae, reduce_mod_prime_eq_map_range]
    · simp only [extend_apply' _ _ _ hk, T.reduce_lift_finsupp]
  refine ⟨⟨g, ?_⟩, fun l ↦ (hg _).trans (i.injective.extend_apply ..)⟩
  filter_upwards [he, eventually_all.2 fun l ↦ eventually_ne_atTop (i l)] with k hf ho
  rw [hg, extend_apply' _ _ _ (by aesop), hf, T.lift_finsupp_single_one]

/-- Digit linear forms over a prime-power ring are jointly uniform when their coefficient vectors are independent after reduction modulo the prime. -/
theorem uniform_digit_forms_of_indep_reduction {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceFinsuppModPrime (a i)) : IsLocallyUniform fun ω α => constraintProjection _ ι (a α) ω := by
  have hq : 2 ≤ p ^ (n + 1) := Nat.one_lt_pow n.succ_ne_zero Fact.out
  let e := Fintype.equivFin σ
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame _ (h.comp _ e.symm.injective) Fin.valEmbedding
  convert (uniform_of_distinct_digit_coordinates hq
    (e.toEmbedding.trans (Fin.valEmbedding.trans ι))).renameDigits (asymptoticSlope _ ι g) using 1
  funext ω α
  rw [← e.symm_apply_apply α, ← hg, ← finitary_rename_digit_linear_form ι hq, digit_linear_form_single_one]
  simp

theorem uniform_digit_forms_of_linear_indep {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : IsLocallyUniform fun ω α => constraintProjection p ι (a α) ω := by
  have hq : 2 ≤ p := Nat.Prime.two_le Fact.out
  let i := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨g, hg, ha⟩ := exists_finitary_linear_equiv_of_indep a h i
  convert (uniform_of_distinct_digit_coordinates hq (i.trans ι)).renameDigits (asymptoticSlope p ι ⟨g, hg⟩) using 1
  funext ω α
  rw [← ha α, ← finitary_rename_digit_linear_form ι hq ⟨g, hg⟩, digit_linear_form_single_one]
  rfl

/-- Proves a predicate on invertible matrices with a zero cross-block reduction using unit row scalings and allowed row additions. -/
theorem prime_power_matrix_block_induction {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, zmodBaseDigit p 0 (g l l') = 0) : P g := by
  let R := ZMod (p ^ (n + 1))
  have nz (x : R) : ¬IsUnit x ↔ zmodBaseDigit p 0 x = 0 := by rw [is_unit_iff_lowest_digit_ne_zero, not_not]
  have : Nontrivial R := ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero Fact.out).ne'
  have : IsLocalRing R := .of_nonunits_add fun a b ha hb ↦ (nz _).2 (by rw [lowest_digit_add, (nz _).1 ha, (nz _).1 hb, add_zero])
  refine FrameActionData.induction ⟨hu, fun g l l' c hc h ↦ ?_⟩ h1 hg (by simpa [nz])
  have step (w : R) (H : ∀ g, P g → P (g.updateRow l (g l + w • g l'))) (a : R) :
      P (g.updateRow l (g l + (a * w) • g l')) := by
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => simp_all
    | succ k ih =>
      convert H _ ih using 1
      simp [hc.1.symm, add_mul, add_smul, add_assoc]
  by_cases h' : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := show (p : R) ∣ c from
      (primeReductionLift p n).dvd c ((lowest_digit_eq_reduction c).symm.trans ((nz c).1 (hc.2 h'.1 h'.2)))
    simpa only [mul_comm] using step p (fun A ↦ hp A l l' hc.1) k
  · simpa only [mul_one] using step 1 (fun A hA ↦ by simpa using ha A l l' hc.1 (by tauto) hA) c


/-- Combines two variables along a finite slope and selects the second variable at infinity. -/
def projectiveLinearDigit {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

/-- Selects the second variable at finite slopes and the first variable at infinity. -/
def projectiveComplementDigit {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂


/-- The projective change of digit coordinates preserves joint uniformity and the information in the original pair. -/
theorem projective_pair_uniform_and_equivalent {p q : ℕ} [NeZero q] {E₁ E₂ : DigitSampleSpace → ZMod q} (h : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) :
    IsLocallyUniform (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) ∧
      IsDeterminedBy (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) (commonRefinement E₁ E₂) ∧
      IsDeterminedBy (commonRefinement E₁ E₂) (commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s)) := by
  let e : ZMod q × ZMod q ≃ ZMod q × ZMod q := match s with
    | OnePoint.infty => .prodComm ..
    | (v : ZMod p) => ((Equiv.prodComm ..).trans (Equiv.prodShear (.refl _)
        (fun y : ZMod q ↦ Equiv.addRight (v.val * y)))).trans (.prodComm ..)
  rw [show commonRefinement (projectiveLinearDigit E₁ E₂ s) (projectiveComplementDigit E₁ E₂ s) =
      e ∘ commonRefinement E₁ E₂ by cases s <;> rfl]
  exact ⟨DigitProbabilityLemmas.locally_uniform_comp_equiv h _, fun _ _ ↦ congrArg _, fun _ _ he ↦ e.injective he⟩

-- REGION_B_START
open Topology
open scoped NNReal

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : RankedSubspaceSystem.{0} K}

variable (p) in
/-- A closed relation on pairs of filtrations is stable under scaling, convolution, and the prescribed projective fiber operations. -/
structure IsFiberwiseFiltrationCone (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (primeFieldSection z (primePointEmbedding p s), primeFieldSection z' (primePointEmbedding p s)) ∈ 𝒦

theorem map_filtration_cone_compatibility (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    primeFieldSection (fun v => RankedSubspaceSystem.mapFiltration φ h (z v)) t = RankedSubspaceSystem.mapFiltration φ h (primeFieldSection z t) :=
  projective_conv_map_hom (N := univ.map (primePointEmbedding p)) (z := z ∘ Function.invFun (primePointEmbedding p))
      (s := t) p φ h

theorem IsFiniteNonzeroCovector.finite_norm_of_nonzero_representation {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h'
  exact h.1 (lhom_ext fun l c ↦ by simp [show (single l c : DigitVector p) = c • e p l by simp [e], h' l])

private theorem realization_eq_box_of_level_add {a : SubspaceSystemAction _ M} (X : ProjectiveDigitRealization a) {d i}
    (hd : coordinateCovector p i d = 0) (h0 : d ≠ 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (coordinateCovector p i) := by
  rw [← X.vector_box_eq_of_span_eq (u := d) (v := e p i) (LinearIndependent.pair_iff.2 fun s t hst ↦ by
      simp_all [show t = 0 by simpa [hd] using congrArg (coordinateCovector p i) hst])
    (by simpa using ProjectivePlanePairs.span_pair_eq_span_add_smul d (e p i) (1 : ZMod p))]
  exact ((X.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)).box_box_opposite_cancel
    (X.realizations_compatible_self.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) h0 (Or.inl hd))).symm

variable {𝒦 : Set (M.F × N.F)} (hCone : IsFiberwiseFiltrationCone p 𝒦) {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

namespace IsFiberwiseFiltrationCone

include hCone

theorem pullbackTensorValuation (φ : M'.toSubspaceSystem.Hom M.toSubspaceSystem)
    (h : ∀ A : M'.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (ψ : N'.toSubspaceSystem.Hom N.toSubspaceSystem) (k : ∀ A : N'.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (ψ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    IsFiberwiseFiltrationCone p {x : M'.F × N'.F | (RankedSubspaceSystem.mapFiltration φ h x.1, RankedSubspaceSystem.mapFiltration ψ k x.2) ∈ 𝒦} := by
  open RankedSubspaceSystem in
  exact ⟨hCone.closed.preimage ((isometry_map_filtration φ h).continuous.prodMap (isometry_map_filtration ψ k).continuous),
    fun c x hx ↦ by simpa [map_filtration_smul] using hCone.smul c _ hx,
    fun x hx y hy ↦ by simpa [map_filtration_convolution] using hCone.box _ hx _ hy,
    fun z z' s hz ↦ by simpa [map_filtration_cone_compatibility] using hCone.fib _ _ s hz⟩

/-- A closed pair cone contains consecutive limit coordinates after undoing a common factor of one half. -/
theorem mem_of_box_average_half_limits {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u v}
    (hx : Tendsto (inductiveMean x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (inductiveMean y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  simpa using hCone.smul 2 _ (hCone.closed.mem_of_tendsto (hx.prodMk_nhds hy) (.of_forall fun n ↦ by
    induction n with
    | zero => exact h 0
    | succ n ih =>
      simp only [inductiveMean, geodesic_interpolate_eq_box _ _ (⟨by positivity, by bound⟩ : 1 / ((n:ℝ) + 2) ∈ Set.Icc 0 1)]
      exact hCone.box (_ • inductiveMean x n, _ • inductiveMean y n) (hCone.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
        (hCone.smul _ _ (h (n + 1)))))

theorem generated_subspace_action (g g' : finitaryDigitAutomorphisms p) : IsFiberwiseFiltrationCone p {x : M.F × N.F | (a.actOnFiltration2 g x.1, b.actOnFiltration2 g' x.2) ∈ 𝒦} :=
  hCone.pullbackTensorValuation _ (a.subspaceRank g Unit) _ (b.subspaceRank g' Unit)

end IsFiberwiseFiltrationCone

namespace IsFiberwiseFiltrationCone

variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1) {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b}
  (B : ProfileRepresentation X) (B' : ProfileRepresentation X') {i : ℕ}
  (hH : ∀ φ, IsFiniteNonzeroCovector p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include hCone hM hN hH

/-- Preserves pair membership for a vector and a dual functional when the functional vanishes on a prefix and the required vector pairs occur eventually. -/
theorem perturbed_vector_dual_pair_mem_of_tail (d : DigitVector p) {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.filtrationEntropyProfile γ).F d, (B'.filtrationEntropyProfile γ).F d) ∈ 𝒦 ∧ ((B.filtrationEntropyProfile γ).H φ, (B'.filtrationEntropyProfile γ).H φ) ∈ 𝒦 := open ProjectiveDigitRealization in by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d] ![φ] (by simp_all) (by simp_all)
  simp at hg
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and (eventually_ge_atTop i)).and ((g.2 : ∀ᶠ m in atTop, g.1 (e p m) = e p m).and
    (finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g)))
  have c := hCone.generated_subspace_action (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.filtrationEntropyProfile γ).tendsto_point_swap_averages n
  obtain ⟨hf', hh'⟩ := (B'.filtrationEntropyProfile γ).tendsto_point_swap_averages n
  have A := c.mem_of_box_average_half_limits ?_ hf hf'
  have C := c.mem_of_box_average_half_limits ?_ hh hh'
  · simp_all [vector_equivariant _ g _ (digit_basis_vector_ne_zero 0), covector_equivariant _ g _ (coordinate_covector_is_finite 0)]
  all_goals
    intro l
    simp only [Set.mem_ofPred_eq, ← SubspaceSystemAction.filtration_action_mul2]
    obtain ⟨⟨⟨hem, hFs⟩, him⟩, hgm, hcm⟩ := hn (l + n + 1) (by omega)
    generalize hm : l + n + 1 = m at *
    set G := g * finitaryBasisSwap p 1 m
    have c := hCone.generated_subspace_action (a := a) (b := b) G G
    refine (fun H ↦ B.profile_pair_mem_closed_conv_cone hM hN B' _ c.closed c.smul c.box H
      (fun l t ↦ c.fib _ _ _ fun v ↦ c.smul l _ (H v)) γ _) fun s ↦ c.smul _ _ (c.box (X.F (projectiveDigitVector s),
      X'.F (projectiveDigitVector s)) ?_ (X.H (projectiveDigitCovector s), X'.H (projectiveDigitCovector s)) ?_)
    · simp only [Set.mem_ofPred_eq, vector_equivariant _ _ _ (projective_vector_ne_zero s)]
      cases s <;> simp [G, projectiveDigitVector, finitaryBasisSwap,
        Equiv.swap_apply_of_ne_of_ne zero_ne_one (show 0 ≠ m by omega), hg.1, hgm, hem, hFs]
    · simp only [Set.mem_ofPred_eq, covector_equivariant _ _ _ (projective_covector_is_finite s)]
      refine hH _ ((projective_covector_is_finite s).contragredientAction G) fun k hk ↦ ?_
      have act j : coordinateCovector p j ∘ₗ G.1.symm.toLinearMap =
          contragredientAction g (coordinateCovector p (Equiv.swap 1 m j)) := rfl
      cases s <;> simp only [projectiveDigitCovector, LinearMap.sub_comp, LinearMap.smul_comp, act,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne zero_ne_one (show 0 ≠ m by omega), hcm, hg.2] <;>
        simp [hi k hk, show m ≠ k by omega]

theorem projectiveLineSubspace {d₀ : DigitVector p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : DigitVector p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.filtrationEntropyProfile γ).F d₀, (B'.filtrationEntropyProfile γ).F d₀) ∈ 𝒦 := by
  have hd0 : coordinateCovector p i d₀ = 0 := notMem_support_iff.1 (mt (@hi i) (by simp))
  have H := fun c : ZMod p ↦
    perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH (c • d₀ + e p i) (coordinate_covector_is_finite i)
      (fun l hl ↦ by aesop) (by simp_all)
      (eventually_atTop.2 ⟨i + 1, fun m hm ↦ ⟨by
        simpa using hF 0 (e p m) (digit_basis_vector_ne_zero m) fun l hl ↦ by simp [e] at hl; omega, fun s ↦ by
        rw [add_assoc]
        exact hF c _ (fun h ↦ by simpa [show i ≠ m by omega] using congrArg (coordinateCovector p i) h)
          fun l hl ↦ by
            by_contra
            simp [e, show i ≠ l by omega, show m ≠ l by omega] at hl⟩⟩) γ
  simp only [realization_eq_box_of_level_add _ hd0 h₀]
  simpa using hCone.box _ (hCone.box _ (H 1).1 _ (H 0).1) _ (H 1).2

theorem all (hF : ∀ d : DigitVector p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.filtrationEntropyProfile γ).F d, (B'.filtrationEntropyProfile γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ → (∀ l < i, φ (e p l) = 0) → ((B.filtrationEntropyProfile γ).H φ, (B'.filtrationEntropyProfile γ).H φ) ∈ 𝒦 := by
  have T := fun {v : DigitVector p} {l} (hl : i ≤ l) (hv : v l ≠ 0) ↦ eventually_atTop.2 ⟨l + 1, fun m hm ↦
      And.intro (hF (e p m) (by simp [e]; omega))
        fun s : ZMod p ↦ hF (v + s • e p m) (not_subset.2
          ⟨l, by simp [e, single_apply, show m ≠ l by omega, hv], by simp [hl]⟩)⟩
  refine ⟨fun d h0 ↦ ?_, fun φ hf hq ↦ ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine projectiveLineSubspace hCone hM hN B B' hH h0 hsub (fun c d' hd' hsupp ↦ hF _ ?_) γ
      obtain ⟨l, hl⟩ := support_nonempty_iff.2 hd'
      have he : l ∉ range i := by simpa using hsupp l hl
      exact not_subset.2 ⟨l, by simp [notMem_support_iff.1 (mt (@hsub l) he), mem_support_iff.1 hl], he⟩
    · obtain ⟨l, hl, hli⟩ := not_subset.1 hsub
      have hil : i ≤ l := by simpa using hli
      rw [mem_support_iff] at hl
      exact (perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH _ ((coordinate_covector_is_finite l).smul (inv_ne_zero hl))
        (fun k hk ↦ by simp [show l ≠ k by omega]) (by simp [coordinateCovector, hl])
            (T hil hl) γ).1
  · obtain ⟨l, hl⟩ := hf.finite_norm_of_nonzero_representation
    have hil : i ≤ l := by grind
    exact (perturbed_vector_dual_pair_mem_of_tail hCone hM hN B B' hH ((φ (e p l))⁻¹ • e p l) hf hq
      (by simp_all) (T hil (by simpa [e, single_apply] using hl)) γ).2

end IsFiberwiseFiltrationCone

-- REGION_B_END
open MeasureTheory

variable {p : ℕ} [Fact p.Prime]

/-- A quadratic kernel of the base raised to the fractional part of the input, with matching values at period endpoints. -/
private def logPeriodicQuadraticKernel (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
/-- Integrates the periodic kernel against a measure after shifting the base logarithm of its argument. -/
private def logPeriodicMeasureAverage (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, logPeriodicQuadraticKernel p (Real.logb p μ - u) ∂m
open Real Int in
private lemma rounded_power_integral_eq_periodic_avg {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * logPeriodicMeasureAverage p m (logb p l) := by
  rw [logPeriodicMeasureAverage, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm).mono fun μ hμ ↦ ?_)
  have h0 : 0 < μ := by grind
  dsimp [logPeriodicQuadraticKernel]
  rw [← rpow_intCast, ← neg_sub (logb p l), ← logb_div hl.ne' h0.ne', fract, floor_neg,
    Int.cast_neg, neg_sub_neg, rpow_sub (by positivity), rpow_intCast, rpow_logb (by positivity) (by aesop) (div_pos hl h0)]
  field_simp
-- @[keep_shukta_api]
/-- Finite measures on one base interval with equal mass agree if all rounded-power quadratic integrals are ordered. -/
theorem measure_eq_of_rounded_power_integral_le {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := open Real BoundedMeasurableProfile intervalIntegral in by
  have hp : 1 < p := Fact.out
  have hp0 : (0 : ℝ) < p := by positivity
  have hk (u : ℝ) : logPeriodicMeasureAverage p m u ≤ logPeriodicMeasureAverage p m' u := by
    have hpos := rpow_pos_of_pos hp0 u
    have hh := le _ (toNNReal_pos.2 hpos)
    rw [coe_toNNReal _ hpos.le, rounded_power_integral_eq_periodic_avg hp h hpos, rounded_power_integral_eq_periodic_avg hp h' hpos,
      logb_rpow hp0 (by aesop)] at hh
    simp_all
  refine measure_eq_of_rounding_energies h h' fun l hl ↦ ?_
  simp [profileRoundingEnergy, const, roundUpGeometric, hl.ne']
  rw [rounded_power_integral_eq_periodic_avg hp h (NNReal.coe_pos.2 hl), rounded_power_integral_eq_periodic_avg hp h' (NNReal.coe_pos.2 hl),
    show logPeriodicMeasureAverage p m = logPeriodicMeasureAverage p m' from funext fun u ↦ ?_]
  have hp' : Function.Periodic (logPeriodicQuadraticKernel p) 1 := fun t ↦ by simp [logPeriodicQuadraticKernel]
  have hc : Continuous (logPeriodicQuadraticKernel p) := by
    have hs : Continuous fun y : ℝ ↦ 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by fun_prop (disch := positivity)
    exact hs.continuousOn.comp_fract'' (by simp; ring)
  obtain ⟨C, hC⟩ := (hp'.compact_of_continuous one_ne_zero hc).isBounded.exists_norm_le
  have bd z := hC _ (Set.mem_range_self z)
  have hI (n) [IsFiniteMeasure n] (a) : ∫ u in a..a + 1, logPeriodicMeasureAverage p n u = ∫ _μ, (∫ t in 0..1, logPeriodicQuadraticKernel p t) ∂n := by
    rw [integral_of_le (by linarith)]
    unfold logPeriodicMeasureAverage
    rw [integral_integral_swap]
    · congr 1 with v
      rw [← integral_of_le (by linarith), integral_comp_sub_left
        (logPeriodicQuadraticKernel p), show logb p v - a = logb p v - (a + 1) + 1 by ring,
        hp'.intervalIntegral_add_eq, zero_add]
    · refine Integrable.of_bound ?_ C (.of_forall fun _ ↦ bd _)
      exact (hc.measurable.comp (by unfold logb; fun_prop)).aestronglyMeasurable
  have cont (n) [IsFiniteMeasure n] : Continuous (logPeriodicMeasureAverage p n) :=
    continuous_of_dominated (fun u ↦ (hc.measurable.comp
      (by unfold logb; fun_prop)).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ bd _) (integrable_const C)
      (.of_forall fun _ ↦ hc.comp (by fun_prop))
  refine (hk u).eq_of_not_lt fun hu ↦ ?_
  have lt := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show u < u + 1 by simp) (cont m).continuousOn (cont m').continuousOn
    (fun x _ ↦ hk x) ⟨u, by simp, hu⟩
  simp [hI, Measure.real, hm] at lt

open RankedSubspaceSystem SubspaceSystem SubspaceSystem.Sub

variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- This subtracts the zero-filtration baseline from the rank of a test subspace intersected with a powered filtration step. -/
def centeredRankIntegrand (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  subspaceRank (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then subspaceRank S else 0

/-- This integrates the centered rank of the test subspace along the powered filtration. -/
def integratedFiltrationRank (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, centeredRankIntegrand x S a

theorem integrated_rank_unit_eq_pairing (x : M.F) (S : M.Sub Unit) : integratedFiltrationRank x S = conePairing (ValuedFiltration.unitStep S) x := by
  rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf, integratedFiltrationRank]
  congr 1 with a
  rw [centeredRankIntegrand, subspace_pow_unit_eq, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]

theorem centeredRankIntegrand_eq_zero_of_isEmpty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : centeredRankIntegrand x S = 0 := by
  ext
  simp [centeredRankIntegrand, subspace_eq_of_isEmpty_index S ⊥, subspace_rank_bot]

section Power

variable (M ι) [Nonempty ι]

theorem inv_card_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

/-- This is the finite-power subspace lattice with rank normalized by the cardinality of its index type. -/
abbrev NormalizedPowerSubspace : Type := (M.rescaleRank _ (inv_card_ne_zero ι)).Sub ι

variable {M ι}

/-- This views a subspace of the finite power in the corresponding normalized-rank system. -/
def toNormalizedPowerSubspace (S : M.Sub ι) : NormalizedPowerSubspace M ι := S

theorem val_toNormalizedPowerSubspace (S : M.Sub ι) : val (toNormalizedPowerSubspace S) = subspaceRank S / Fintype.card ι :=
  (rank_rescaled_system M _ (inv_card_ne_zero ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

/-- This order homomorphism sends a unit subspace to its finite power with normalized rank. -/
def normalizedPower : M.Sub Unit →o NormalizedPowerSubspace M ι := ⟨fun U ↦ U.pow ι, fun _ _ h ↦ subspace_coordinate_power_mono h⟩

theorem val_normalizedPower (U : M.Sub Unit) : val (normalizedPower ι U) = val U := by
  change val (toNormalizedPowerSubspace (U.pow ι)) = _
  rw [val_toNormalizedPowerSubspace, subspace_rank_pow_eq_card_mul, lattice_val_eq_subspace_rank, mul_div_cancel_left₀ _ (by positivity)]

def replicateFiltration (x : M.F) : ValuedFiltration (NormalizedPowerSubspace M ι) := ValuedFiltration.mapValuationPreserving (normalizedPower ι) (val_normalizedPower ι) subspace_coordinate_power_top x

theorem norm_normalizedPowerFiltration (x : M.F) : radialNorm (replicateFiltration ι x) = radialNorm x := by
  have h0 : replicateFiltration ι (0 : M.F) = 0 := ValuedFiltration.map_valuation_preserving_zero _ (val_normalizedPower ι) subspace_coordinate_power_top
  rw [radialNorm, radialNorm, ← h0]
  exact ValuedFiltration.dist_map_eq_of_preserves_inf _ (val_normalizedPower ι) _ (subspace_coordinate_power_inf · ·) x 0

variable {ι}

theorem rank_integrand_eq_card_mul_normalized (x : M.F) (S : M.Sub ι) (a : ℝ) : centeredRankIntegrand x S a = Fintype.card ι *
    (val (toNormalizedPowerSubspace S ⊓ (replicateFiltration ι x).step a) - if a ≤ 0 then val (toNormalizedPowerSubspace S) else 0) := by
  change _ = _ * (val (toNormalizedPowerSubspace (S ⊓ (x.step a).pow ι)) - _)
  rw [centeredRankIntegrand, val_toNormalizedPowerSubspace, val_toNormalizedPowerSubspace]
  split <;> simp [mul_sub, mul_div_cancel₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]

/-- Integrated rank in a nonempty finite power is the index cardinality times a pairing in the normalized power system. -/
theorem integrated_rank_eq_card_mul_pairing (x : M.F) (S : M.Sub ι) :
    integratedFiltrationRank x S = Fintype.card ι * conePairing (ValuedFiltration.unitStep (toNormalizedPowerSubspace S)) (replicateFiltration ι x) := by
  rw [integratedFiltrationRank, ValuedFiltration.pairing_unit_step_eq_integral_val_inf, ← integral_const_mul]
  simp_rw [rank_integrand_eq_card_mul_normalized]

end Power

theorem integrated_rank_add_le_box (x y : M.F) (S : M.Sub ι) : integratedFiltrationRank x S + integratedFiltrationRank y S ≤ integratedFiltrationRank (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]
  · simp [integrated_rank_eq_card_mul_pairing, show replicateFiltration ι (x ⊞₂ y) = _ from ValuedFiltration.map_box_of_preserves_inf _ (val_normalizedPower ι) subspace_coordinate_power_top (subspace_coordinate_power_inf · ·) x y, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pairing_sum_le_pairing_box _ _ _) (by positivity)

/-- For each test subspace there is a nonnegative constant bounding its integrated rank above by a multiple of the filtration norm. -/
theorem exists_integrated_rank_norm_bound (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integratedFiltrationRank x S ≤ C * radialNorm x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x ↦ by simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]⟩
  refine ⟨Fintype.card ι * radialNorm (ValuedFiltration.unitStep (toNormalizedPowerSubspace S)),
    mul_nonneg (by positivity) dist_nonneg, fun x ↦ ?_⟩
  rw [integrated_rank_eq_card_mul_pairing, mul_assoc, ← norm_normalizedPowerFiltration ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cone_pairing_le_mul_norm _ _)) (by positivity)

theorem integrated_rank_shifted_indicator (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integratedFiltrationRank ((ValuedFiltration.unitStep U).translateLevels c) S = subspaceRank (M := M) (S ⊓ U.pow ι) + c * subspaceRank S := open ValuedFiltration in by
  cases isEmpty_or_nonempty ι
  · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty, subspace_eq_of_isEmpty_index S ⊥, subspace_rank_bot]
  rw [integrated_rank_eq_card_mul_pairing]
  change _ * conePairing _ ((replicateFiltration ι (unitStep U)).translateLevels c) = _
  rw [pairing_translate_right, show replicateFiltration ι (unitStep U) = unitStep (normalizedPower ι U)
    from map_valuation_preserving_unit_step .., pairing_unit_step_unit_step, slope_moment_unit_step, val_toNormalizedPowerSubspace]
  erw [val_toNormalizedPowerSubspace (S ⊓ U.pow ι)]
  field_simp

theorem integrated_rank_top (x : M.F) : integratedFiltrationRank x (⊤ : M.Sub ι) = Fintype.card ι * x.slopeMoment := by
  rw [← ValuedFiltration.pairing_unit_step_top_eq_moment, ← integrated_rank_unit_eq_pairing, integratedFiltrationRank, integratedFiltrationRank, ← integral_const_mul]
  congr 1 with a
  simp [centeredRankIntegrand, subspace_rank_pow_eq_card_mul, rank_top_eq_card_mul_system_rank]
  grind

/-- The image and preimage inequality also gives supermodularity for the identity matrix. -/
theorem integrated_rank_inequality_of_step_rank (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    integratedFiltrationRank x A + integratedFiltrationRank x B ≤
      integratedFiltrationRank x (A ⊓ B.pullbackTensorValuation t) + integratedFiltrationRank x (A.map t ⊔ B) := by
  have eq (S : M.Sub ι) (T : M.Sub κ) : subspaceRank S + subspaceRank T =
      subspaceRank (M := M) (S ⊓ T.pullbackTensorValuation t) + subspaceRank (M := M) (S.map t ⊔ T) := by
    have e := rank_eq_matrix_image_add_kernel t (S ⊓ T.pullbackTensorValuation t)
    rw [subspace_inf_pullback_map, inf_assoc, ← subspace_pullback_inf, inf_bot_eq] at e
    linarith [rank_eq_matrix_image_add_kernel t S, subspace_rank_modular (S.map t) T]
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) : Integrable (centeredRankIntegrand x T) := by
    cases isEmpty_or_nonempty ι
    · exact centeredRankIntegrand_eq_zero_of_isEmpty x T ▸ integrable_zero _ _ _
    · exact funext (rank_integrand_eq_card_mul_normalized x T) ▸ (ValuedFiltration.integrable_centered_val_inf_step _ _).const_mul _
  unfold integratedFiltrationRank
  rw [← integral_add (hI A) (hI B), ← integral_add (hI _) (hI _)]
  refine integral_mono ((hI A).add (hI B)) ((hI _).add (hI _)) fun a ↦ ?_
  simp only [Pi.add_apply, centeredRankIntegrand, sub_add_sub_comm]
  apply sub_le_sub
  · rw [eq]
    apply add_le_add <;> apply subspace_rank_mono
    · rw [inf_right_comm A]
      exact inf_le_inf_right _ (inf_le_inf_left _ (subspace_pullback_mono _ inf_le_left))
    · exact sup_le (le_inf ((subspace_map_mono _ inf_le_left).trans le_sup_left)
        ((subspace_map_mono _ inf_le_right).trans (matrix_map_pow_le ..))) (inf_le_inf_right _ le_sup_right)
  · split <;> simp [eq A B]

/-- With mean zero and nonpositivity on generated subspaces, vanishing on the generators implies vanishing on the full generated system. -/
theorem integrated_rank_zero_of_generators {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.slopeMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), IsGeneratedSubspace 𝒰 ι S → integratedFiltrationRank x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, integratedFiltrationRank x U = 0) {S : M.Sub ι} (hS : IsGeneratedSubspace 𝒰 ι S) : integratedFiltrationRank x S = 0 := by
  classical
  have bot (ι : Type) [Fintype ι] : integratedFiltrationRank x (⊥ : M.Sub ι) = 0 := by
    simp [integratedFiltrationRank, centeredRankIntegrand, subspace_rank_bot]
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact bot ι
  | @inf ι _ A B hA hB | @sup ι _ A B hA hB =>
    have h := integrated_rank_inequality_of_step_rank x 1 A B
    simp at h
    linarith [le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA =>
    have h := integrated_rank_inequality_of_step_rank x t A ⊥
    simp [bot] at h
    linarith [le _ _ (hA.map t), le _ _ (hA.inf ((IsGeneratedSubspace.bot _).comap t))]
  | @comap ι κ _ _ t B hB =>
    have h := integrated_rank_inequality_of_step_rank x t ⊤ B
    simp [integrated_rank_top, hm] at h
    linarith [le _ _ (hB.comap t), le _ _ (((IsGeneratedSubspace.top ι).map t).sup hB)]

/-- Zero integrated rank on generated unit subspaces forces zero pairing with every filtration whose steps lie in their closure. -/
theorem pairing_zero_of_generated_rank_zero {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.slopeMoment = 0)
    (h : ∀ S, IsGeneratedSubspace 𝒰 Unit S → integratedFiltrationRank x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.generatedSubspaceClosure 𝒰 Unit) :
    conePairing x y = 0 := open ValuedFiltration in by
  have key (T) (hT : T ∈ M.generatedSubspaceClosure 𝒰 Unit) : conePairing (unitStep T) x = 0 := by
    have hc : IsClosed {z : M.F | conePairing z x = 0} :=
      isClosed_eq (continuous_cone_pairing.comp (continuous_id.prodMk continuous_const)) continuous_const
    apply hc.closure_subset
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨B, hB, hd⟩ := hT (ε ^ 2) (by positivity)
    exact ⟨unitStep B, (integrated_rank_unit_eq_pairing x B).symm.trans (h B hB),
      by rw [FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist]
         exact (Real.sqrt_lt' hε).2 hd⟩
  rw [cone_pairing_comm, pairing_eq_integral_centered_step y x]
  simp_all



variable {K : Type} [Field K]
structure BoundedLevel (W : FilteredSubspaceSystem K) where
  M : RankedSubspaceSystem.{0} K
  φ : M.toSubspaceSystem.Hom W.M.toSubspaceSystem
  pairwise_split : RankedSubspaceSystem.IsRankPreservingHom φ
  F : IndexedPartitionFiltration RichIndex → M.F
  map_F : ∀ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → RankedSubspaceSystem.mapFiltration φ (pairwise_split Unit) (F x) = W.F x
  act : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace BoundedLevel
variable {W : FilteredSubspaceSystem K} (b : BoundedLevel W)
theorem map_step_lifted_realization {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem totalValuation : b.M.totalValuation = 1 := b.pairwise_split.totalValuation.symm.trans W.mass
theorem realization_step_equivariant (g : finiteRenamingGroup RichIndex) (x : IndexedPartitionFiltration RichIndex) (a : ℝ) (h : x.HasFiniteFiltrationSupport) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  b.pairwise_split.injective_app_of_rank_preserving $ by
    rw [b.map_act, b.map_step_lifted_realization h, W.realization_step_equivariant g x a h, b.map_step_lifted_realization (isAdmissibleClass_finiteSupport.move h g.2)]
theorem rank_inf_lifted_realization_steps {x x' : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) (h' : x'.HasFiniteFiltrationSupport) (a a' : ℝ) :
    subspaceRank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      subspaceRank (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.map_step_lifted_realization h, ← b.map_step_lifted_realization h', ← Hom.subspace_hom_app_inf, b.pairwise_split]
theorem monotoneMajorant : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport b.F := fun I x x' hx hx' ↦ by
  simpa only [b.rank_inf_lifted_realization_steps hx hx'] using W.chain I x x' hx hx'
theorem exists_fin_subspace_presentation (x x' : IndexedPartitionFiltration RichIndex) (h : x.HasFiniteFiltrationSupport) (h' : x'.HasFiniteFiltrationSupport) : ∃ p q r, ∀ a a',
    subspaceRank (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariateGaussianTailProb p q r a a' := by
  simpa only [b.rank_inf_lifted_realization_steps h h'] using W.normal x x' h h'
theorem scaleFiltration (ξ : ℝ≥0) (x : IndexedPartitionFiltration RichIndex) (hξ : ξ ≠ 0) (h : x.HasFiniteFiltrationSupport) :
    b.F (x.scaleFiltration ξ) = ξ • b.F x := (isometry_map_filtration _ (b.pairwise_split Unit)).injective $ by
  rw [b.map_F _ (isAdmissibleClass_finiteSupport.scale h (by positivity)), map_filtration_smul,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset RichIndex) (x x' : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := (isometry_map_filtration _ (b.pairwise_split Unit)).injective $ by
  rw [map_filtration_convolution, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset RichIndex) (x : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ b.F x := (isometry_map_filtration _ (b.pairwise_split Unit)).injective $ by
  rw [map_filtration_convolution, map_filtration_smul, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩, W.lift ϱ I x h]
theorem common_lift_preserves_distance (ϱ : ℝ≥0) (I : Finset RichIndex) (x x' : IndexedPartitionFiltration RichIndex) (h : x.IsSupportedFiltration I)
    (h' : x'.IsSupportedFiltration I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  simp only [← (isometry_map_filtration b.φ (b.pairwise_split Unit)).dist_eq (b.F _), b.map_F _ ⟨I, h⟩, b.map_F _ ⟨I, h'⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.common_lift_preserves_distance ϱ I x x' h h']
theorem finitePower {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    subspaceRank (M := b.M) (⨆ i, localFiltrationBoxDefect (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      subspaceRank (M := b.M) (⨆ i, localFiltrationBoxDefect (fun r => v r i)
        ((b.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))) := by
  have hs i := c.hasFiniteSupport_replication_pow (h i)
  rw [← b.pairwise_split ρ, ← b.pairwise_split ρ]
  simpa only [b.pairwise_split.rank_preserving_hom_app_iSup, Hom.subspace_hom_app_vector_image,
    b.map_step_lifted_realization (hs _).1, b.map_step_lifted_realization (hs _).2] using W.power c v x a h
def shukta_witness_of_extremal_flat : FilteredSubspaceSystem K where
  M := b.M
  mass := b.totalValuation
  F := b.F
  act := b.act.toSubspaceSystemAction
  subspace_action_preserves_rank := b.act.subspaceRank
  realization_step_equivariant := b.realization_step_equivariant
  chain := b.monotoneMajorant
  normal := b.exists_fin_subspace_presentation
  scale := b.scaleFiltration
  add := b.add
  lift := b.lift
  common_lift_preserves_distance := b.common_lift_preserves_distance
  power := b.finitePower
theorem matrix_map_smul_eq_of_ne_zero (g : finiteRenamingGroup RichIndex) (y : b.shukta_witness_of_extremal_flat.M.F) :
    RankedSubspaceSystem.mapFiltration b.φ (b.pairwise_split Unit) (g • y) = g • RankedSubspaceSystem.mapFiltration b.φ (b.pairwise_split Unit) y :=
  ValuedFiltration.ext (funext fun a ↦ b.map_act g Unit (y.step a))
theorem generated_hull_eq_univ_of_range {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι) :
    b.shukta_witness_of_extremal_flat.M.generatedSubspaceClosure b.shukta_witness_of_extremal_flat.generatingFiltrationSteps ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε ↦ let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := exists_generated_preimage_of_gens b.φ (𝒱 := b.shukta_witness_of_extremal_flat.generatingFiltrationSteps) (𝒰 := W.generatingFiltrationSteps)
      (fun _ ⟨x, a, hx, e⟩ ↦ ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.map_step_lifted_realization hx a⟩) hB
    ⟨A', hA', (isometric_hom_rel_eq b.φ (b.pairwise_split ι) A A').symm.trans_lt (e ▸ hd)⟩
end BoundedLevel
theorem exists_neighborhood_rank_le (W : FilteredSubspaceSystem K) :
    ∃ b : BoundedLevel W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι := by
  classical
  have hF (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) :
      W.F x ∈ Set.range (mapFiltration (W.M.generatedSubsystemInclusion W.generatingFiltrationSteps) (generated_inclusion_preserves_rank Unit)) := by
    rw [range_generated_filtration_map]
    exact fun a ↦ generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := SubspaceSystemAction.action_commutes_with_map (𝒰 := W.generatingFiltrationSteps) ⟨W.act, W.subspace_action_preserves_rank⟩
    fun g U hU ↦ generated_mem_generated_closure (FilteredSubspaceSystem.IsGeneratedSubspace.generated_subspace_action (SubspaceSystem.IsGeneratedSubspace.gen hU) g)
  exact ⟨⟨W.M.gen W.generatingFiltrationSteps, W.M.generatedSubsystemInclusion W.generatingFiltrationSteps, generated_inclusion_preserves_rank,
    fun x ↦ if h : x.HasFiniteFiltrationSupport then (hF x h).choose else 0,
    fun x hx ↦ by grind, act, hact⟩,
    fun ι _ ↦ range_generated_inclusion⟩
namespace Sc
end Sc
end Shukta.DigitFiltrations
-- REGION_A_START
namespace Shukta.DigitFiltrations.DigitProbability
open scoped BigOperators
open MeasureTheory DigitProbabilityLemmas Finset
variable {Γ Δ Θ : Type}

theorem uniform_event_prob_nonneg (A : DigitSampleSpace → Prop) : 0 ≤ uniformEventProb A := measureReal_nonneg
theorem finite_entropy_formula (A : DigitSampleSpace → Prop) : uniformEventProb A ≤ 1 := measureReal_le_one
-- @[keep_shukta_api]
theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono h
theorem fin_prob_congr {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : uniformEventProb A = uniformEventProb B := DigitProbabilityLemmas.fin_prob_congr h
theorem eventProb_eq_zero_of_forall_not {A : DigitSampleSpace → Prop} (h : ∀ ω, ¬A ω) : uniformEventProb A = 0 := digit_prob_eq_zero_of_false h
theorem eventProb_le_add_of_covered {A B C : DigitSampleSpace → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : uniformEventProb A ≤ uniformEventProb B + uniformEventProb C :=
  (uniform_event_prob_mono (B := fun ω ↦ B ω ∨ C ω) fun ω ↦ by grind).trans (measureReal_union_le _ _)
theorem eventProb_le_add_disagreement (Z Z' : DigitSampleSpace → Γ) (P : Γ → Prop) :
    uniformEventProb (fun ω => P (Z ω)) ≤ uniformEventProb (fun ω => P (Z' ω)) + uniformEventProb fun ω => Z ω ≠ Z' ω :=
  eventProb_le_add_of_covered (by grind)

theorem loc_map_pair {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.commonRefinement h').comp fun c ↦ f c.1 c.2
theorem local_const_variable (c : Γ) : Loc fun _ : DigitSampleSpace => c := ⟨∅, fun _ _ _ ↦ rfl⟩
theorem eventProb_eq_sum_of_finite_values {A : DigitSampleSpace → Prop} {W : DigitSampleSpace → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : uniformEventProb A = ∑ w ∈ s, uniformEventProb fun ω => A ω ∧ W ω = w :=
  (sum_joint_atom_prob_eq_event hW hA fun ω _ ↦ hs ω).symm.trans
    (sum_congr rfl fun _ _ ↦ fin_prob_congr fun _ ↦ and_comm)
theorem tight_of_eventual_support_bound {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ DependsOn Z' (I : Set RichIndex) :=
  exists_common_finite_support h h'

theorem indep_const_of_local {Z : DigitSampleSpace → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, local_const_variable (), by simp [uniformEventProb]⟩
-- @[keep_shukta_api]
theorem indep_of_left_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) :
    Indep Y Z' := h.mono hY (determined_by_refl Z')
-- @[keep_shukta_api]
theorem indep_of_right_factor {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') :
    Indep Z Y := h.mono (determined_by_refl Z) hY
theorem eventProb_indep_and_value_eq_mul {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    uniformEventProb (fun ω => P (Z ω) ∧ Z' ω = z) = uniformEventProb (fun ω => P (Z ω)) * uniformEventProb fun ω => Z' ω = z :=
  event_prob_mul_of_indep h P (· = z)
theorem eventProb_eq_uniform_slice_average [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : uniformEventProb (fun ω => P (Z ω) (E ω)) = 𝔼 c, uniformEventProb fun ω => P (Z ω) c := by
  rw [eventProb_eq_sum_of_finite_values (loc_map_pair h.2.1 hE.1 P) hE.1 fun _ ↦ mem_univ _,
    expect_eq_sum_div_card, card_univ, sum_div]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← mul_one_div, ← hE.2 c, ← eventProb_indep_and_value_eq_mul h.symm (P · c) c]
  exact fin_prob_congr fun ω ↦ by grind
open Classical in
theorem eventProb_uniform_eq_indicator_average [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) (P : Γ → Prop) :
    uniformEventProb (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  simp [event_prob_of_locally_uniform hE, SharedLabelAssignment.uniformEventProb, expect_eq_sum_div_card, sum_boole]
open Classical in
/-- For a uniform variable independent of the context, event probability is bounded by the maximum permitted fiber cardinality divided by the target cardinality. -/
theorem eventProb_le_uniform_fiber_card [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    uniformEventProb (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local h.2.1
  have ht ω : Z ω ∈ s.filter fun z ↦ ∃ ω, Z ω = z := by aesop
  rw [eventProb_eq_uniform_slice_average hE h, expect_eq_sum_div_card, card_univ]
  gcongr
  rw [sum_congr rfl fun c _ ↦ (uniform_event_prob_comp_equiv h.2.1 (P · c) ht).trans
    (sum_filter _ _), sum_comm]
  refine (sum_le_sum (g := fun z ↦ m * uniformEventProb fun ω ↦ Z ω = z) fun z hz ↦ ?_).trans_eq
    (by rw [← mul_sum, sum_fiber_dens_eq_one h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (mem_filter.1 hz).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) measureReal_nonneg

open Classical in
/-- For two functions on a finite space, a fiber-preserving permutation realizes the disagreement as a difference of joint event probabilities. -/
private theorem exists_fiber_perm_disagreement_eq {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      SharedLabelAssignment.uniformEventProb (fun x ↦ f x ≠ f' (e x)) =
        SharedLabelAssignment.uniformEventProb (fun x ↦ (k x, f' x) ∈ A) - SharedLabelAssignment.uniformEventProb fun x ↦ (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := univ.filter fun x ↦ f x ≠ f' (e x)
  have mem e x : x ∈ D e ↔ f x ≠ f' (e x) := by aesop
  obtain ⟨⟨e, ke⟩, he⟩ := @Finite.exists_min _ _ _ ⟨⟨1, fun _ ↦ rfl⟩⟩ _ fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} ↦
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq ↦ by
    refine (he ⟨e * Equiv.swap x y, fun z ↦ by aesop⟩).not_gt
      (card_lt_card ⟨fun z hz ↦ ?_, fun sub ↦ (mem _ y).1 (sub hy) ?_⟩)
    · by_cases z = x <;> by_cases z = y <;> simp_all [Equiv.swap_apply_of_ne_of_ne]
    simp_all
  let A := (fun x ↦ (k x, f' (e x))) '' ↑(D e)
  have split : (univ.filter fun x ↦ (k (e x), f' (e x)) ∈ A) =
      D e ∪ univ.filter fun x ↦ (k x, f x) ∈ A := by
    grind
  refine ⟨e, A, ke, ?_⟩
  rw [← finite_uniform_prob_equiv e fun x ↦ (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold SharedLabelAssignment.uniformEventProb
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert ((congrArg card split).trans (card_union_of_disjoint (disjoint_left.2 fun x hx hx' ↦ by grind))).symm
theorem exists_fresh_conditional_sampler [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Δ} {V : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      uniformEventProb (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, uniformEventProb fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := exists_uniform_indep_of_local Γ integerNodeProjectiveConv
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.commonRefinement (hV.commonRefinement u₀.1)
  have hC : DependsOn Z I := fun _ _ e ↦ congrArg Prod.fst (hI e)
  have hT : DependsOn V I := fun _ _ e ↦ congrArg (·.2.1) (hI e)
  have hD : DependsOn E₀ I := fun _ _ e ↦ congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := exists_fiber_perm_disagreement_eq (fun x ↦ Z (extendFromDenseImage I x)) (fun x ↦ E₀ (extendFromDenseImage I x))
    fun x ↦ V (extendFromDenseImage I x)
  obtain ⟨g, hg, act⟩ := exists_renaming_extending_local I e
  let k : DigitRenamingGroup := ⟨g, I, hg⟩
  have tg ω : restrictDigitCoordinates I (g ω) = e (restrictDigitCoordinates I ω) := funext (act ω)
  have dep : DependsOn (fun ω ↦ E₀ ω ≠ V (g ω)) I := fun ω ω' eq ↦ by
    simp only [hD eq, ← apply_fill_restrict_of_depends_on hT (g ω), ← apply_fill_restrict_of_depends_on hT (g ω'), tg, depends_on_restrict_digit_coordinates I eq]
  have := eventProb_eq_uniform_slice_average u₀ i₀ (fun z c ↦ (z, c) ∈ A) ▸ h A
  refine ⟨renameDigits k E₀, u₀.renameDigits k, (funext fun ω ↦ by simpa [k] using (by rw [← apply_fill_restrict_of_depends_on hC (g _), tg, ke, apply_fill_restrict_of_depends_on hC] : Z (g (g.symm ω)) = Z (g.symm ω))) ▸ i₀.renameDigits k,
    (sub_le_iff_le_add'.2 this).trans_eq' ?_⟩
  rw [show (fun ω ↦ renameDigits k E₀ ω ≠ V ω) = renameDigits k fun ω ↦ E₀ ω ≠ V (g ω) by ext; aesop, digit_event_prob_rename k ⟨I, dep⟩, event_prob_eq_finite_coordinate_prob dep, event_prob_eq_finite_coordinate_prob (fun _ _ e ↦ congrArg (· ∈ A) (Prod.ext (hC e) (hT e))), event_prob_eq_finite_coordinate_prob (fun _ _ e ↦ congrArg (· ∈ A) (Prod.ext (hC e) (hD e))), cylProb,
    cylProb, cylProb, ← he]
  congr 1
  funext x
  rw [← apply_fill_restrict_of_depends_on hT (g _), tg, restrict_digits_fill_eq]
/-- An independent uniform approximation for one context can be adjusted to another with error increase bounded by twice their disagreement probability. -/
theorem exists_uniform_approx_indep_new_context [Fintype Γ] [Nonempty Γ] {L L' : DigitSampleSpace → Δ} {V E : DigitSampleSpace → Γ} (hL : Loc L)
    (hV : Loc V) (hE : IsLocallyUniform E) (hi : Indep E L') : ∃ E' : DigitSampleSpace → Γ, IsLocallyUniform E' ∧ Indep E' L ∧
      uniformEventProb (fun ω => E' ω ≠ V ω) ≤ uniformEventProb (fun ω => E ω ≠ V ω) + 2 * uniformEventProb fun ω => L ω ≠ L' ω := by
  refine exists_fresh_conditional_sampler hL hV fun A ↦ ?_
  have h₃ := expect_le_expect (s := univ) fun c _ ↦ eventProb_le_add_disagreement L' L fun z ↦ (z, c) ∈ A
  rw [expect_add_distrib, Fintype.expect_const, ← eventProb_eq_uniform_slice_average hE hi fun z c ↦ (z, c) ∈ A] at h₃
  linarith [fin_prob_congr (A := fun ω ↦ L ω ≠ L' ω) fun _ ↦ ne_comm, eventProb_le_add_disagreement (fun ω ↦ (L ω, V ω)) (fun ω ↦ (L' ω, E ω)) (· ∈ A), eventProb_le_add_of_covered (A := fun ω ↦ (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω ↦ L ω ≠ L' ω)
    (C := fun ω ↦ E ω ≠ V ω) (by grind)]
/-- A finite-valued independent approximation can be chosen from the context, target, and fresh disjoint coordinates without increasing its error. -/
theorem exists_indep_approx_with_fresh_support [Fintype Γ] {Z : DigitSampleSpace → Δ} {V E₀ : DigitSampleSpace → Γ} (hV : Loc V) (h₀ : IsLocallyUniform E₀)
    (hi : Indep E₀ Z) (I : Finset RichIndex) :
    ∃ (E : DigitSampleSpace → Γ) (U : Finset RichIndex), Disjoint I U ∧ IsLocallyUniform E ∧ Indep E Z ∧
      uniformEventProb (fun ω => E ω ≠ V ω) ≤ uniformEventProb (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (commonRefinement (commonRefinement Z V) (restrictDigitCoordinates U)) := by
  have hP := hi.2.1.commonRefinement hV
  have ⟨K, hK⟩ := hP
  obtain ⟨g, U, hd, hg, hf⟩ := IsConditionallyIndependent.exists_renaming_of_fiber_card_eq ⟨hP, h₀.1, hP, fun c z e ↦ by
    by_cases hce : c = e
    · grind
    · simp +contextual [eventProb_eq_zero_of_forall_not, hce]⟩
    (determined_by_refl _)
    (hK.mono (coe_subset.2 (subset_union_left (s₂ := I))))
  have hRenamedVariableEq : renameDigits g Z = Z := congrArg (Prod.fst ∘ ·) hg
  have hgV : renameDigits g V = V := congrArg (Prod.snd ∘ ·) hg
  refine ⟨renameDigits g E₀, U, disjoint_of_subset_left subset_union_right hd, h₀.renameDigits g,
    hRenamedVariableEq ▸ hi.renameDigits g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact digit_event_prob_rename g (loc_map_pair h₀.1 hV (· ≠ ·))






variable {q q' : ℕ}

theorem coordinate_digit_dependsOn_singleton (q l : ℕ) :
    DependsOn (tensorFunctional q l) (({digitCoordinate q l} : Finset RichIndex) : Set RichIndex) := fun ω ω' e ↦
  congrArg (fun a : Fin _ ↦ (a.1 : ZMod q)) (e _ (by simp))

def localPrimeTriple [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (AlphabetFamily.size (digitCoordinate q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans ⟨(·.1), fun x ↦ ⟨x.val, x.val_lt⟩, fun a ↦ Fin.ext (ZMod.val_cast_of_lt a.2), ZMod.natCast_zmod_val⟩
theorem digit_variable_eq_coordinate_equiv [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : DigitSampleSpace) :
    tensorFunctional q l ω = localPrimeTriple h l (ω (digitCoordinate q l)) := rfl

theorem coordinate_digit_uniform [NeZero q] (h : 2 ≤ q) (l : ℕ) : IsLocallyUniform (tensorFunctional q l) :=
  uniform_of_realizes_block_of_card (modular_digit_realizes_singleton_block h l)
    ((card_single_digit_assignments h l).trans (ZMod.card q).symm)

theorem indep_coordinate_digits_of_ne {l l' : ℕ} (ne : digitCoordinate q l ≠ digitCoordinate q' l') : Indep (tensorFunctional q l) (tensorFunctional q' l') :=
  indep_of_disjoint_coordinate_support (coordinate_digit_dependsOn_singleton q l) (coordinate_digit_dependsOn_singleton q' l') (disjoint_singleton.2 ne)

variable {m : ℕ} [NeZero q] [NeZero m]

-- @[keep_shukta_api]
/-- An independent bounded integer shift wraps a uniform residue with probability at most the shift bound divided by the modulus. -/
theorem eventProb_modular_wrap_le {X : DigitSampleSpace → ZMod q} {V : DigitSampleSpace → ℤ} (hX : IsLocallyUniform X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    uniformEventProb (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (eventProb_le_uniform_fiber_card hX hi (fun v x ↦ ((x + v).val : ℤ) ≠ x.val + v)
    fun ω ↦ ?_).trans_eq (by aesop)
  refine (hb ω).trans' ?_
  generalize V ω = v
  exact_mod_cast (by
    refine (Nat.cast_le.2 (card_le_card_of_injOn (fun x : ZMod q ↦ (x.val : ℤ))
      (t := Ico 0 (-v) ∪ Ico (q - v) q) (fun x hx ↦ ?_) (Nat.cast_injective.comp (ZMod.val_injective q)).injOn)).trans ?_
    · have hx' := (mem_filter.1 hx).2
      rw [show x + (v : ZMod q) = ((x.val + v : ℤ) : ZMod q) by simp, ZMod.val_intCast] at hx'
      have := ZMod.val_lt x
      simp only [mem_coe, mem_union, mem_Ico]
      contrapose! hx'
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
      simp 
      grind)



theorem exists_interval_subspace_order_map (hm : m ≤ q) {X : DigitSampleSpace → ZMod q} {Z : DigitSampleSpace → Δ} (hX : IsLocallyUniform X) (hi : Indep X Z) :
    ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧ Indep E Z ∧ uniformEventProb (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  obtain ⟨U, hU, h⟩ := exists_uniform_indep_of_local (ZMod m) (hX.1.commonRefinement hi.2.1)
  have h₁ := (h.box_assoc_on_compatible_points hi).2
  obtain ⟨-, h₂⟩ := h₁.shearTransform hX fun p ↦ Equiv.addRight (p.1.val : ZMod q)
  obtain ⟨hE, h₃⟩ := (h₂.box_assoc_on_compatible_points (indep_of_right_factor h (determined_by_pair_right X Z))).2.shearTransform hU
    fun p ↦ Equiv.subLeft (p.1.val : ZMod m)
  refine ⟨_, hE, indep_of_right_factor h₃ (determined_by_pair_right _ Z), (uniform_event_prob_mono fun ω hE e ↦ hE ?_).trans
    (eventProb_modular_wrap_le hX (indep_of_right_factor h₁ fun _ _ e ↦ by simp_all) (V := fun ω ↦ ((U ω).val : ℤ)) fun ω ↦ by exact_mod_cast (ZMod.val_lt _).le)⟩
  have := congrArg (Int.cast : ℤ → ZMod m) e
  simp at this ⊢
  simp_all

end Shukta.DigitFiltrations.DigitProbability
-- REGION_A_END
namespace Shukta.DigitFiltrations
-- @[keep_shukta_api]
def liftModularBasisVector {q : ℕ} (X : DigitSampleSpace → ZMod q) : DigitSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
-- @[keep_shukta_api]
/-- This reduces an integer-valued random variable pointwise into the specified residue ring. -/
def reduceIntVariable (m : ℕ) (V : DigitSampleSpace → ℤ) : DigitSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
-- @[keep_shukta_api]
def shiftBy {q : ℕ} (X : DigitSampleSpace → ZMod q) (V : DigitSampleSpace → ℤ) : DigitSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
instance instNeZeroNatValPrime_digitFiltration (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩

structure Box (q q' : ℕ) where
  targetDigitIndex : ℕ
  sourceDigitIndex : ℕ
  ne : digitCoordinate q targetDigitIndex ≠ digitCoordinate q' sourceDigitIndex
  g : ℕ → DigitRenamingGroup
  g_add : ∀ v v', g (v + v') = g v * g v'
  reindexSubspace : ∀ v, Renaming (g v).1 {digitCoordinate q targetDigitIndex, digitCoordinate q' sourceDigitIndex}
  shift_adds_source_multiple : ∀ v : ℕ, renameDigits (g v) (tensorFunctional q targetDigitIndex) = shiftBy (tensorFunctional q targetDigitIndex) fun ω => v * liftModularBasisVector (tensorFunctional q' sourceDigitIndex) ω
  shift_fixes_source_digit : ∀ v, renameDigits (g v) (tensorFunctional q' sourceDigitIndex) = tensorFunctional q' sourceDigitIndex
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
open Filter Topology MeasureTheory
open scoped ENNReal
open MetricCone

/-- The filtration is top at the negative radius and bottom at every slope greater than the radius. -/
def HasBoundedSlopeRange {L : Type*} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

/-- The filtration has bounded slopes and each step agrees with the step at the next grid point obtained by rounding up. -/
def HasSlopeGrid {L : Type*} [NormalizedCompleteValuedLattice L] (z : ValuedFiltration L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ HasBoundedSlopeRange z R

variable {K : Type} [Field K] [Infinite K]

/-- This packages a ranked evaluation lattice with a degree, rank-preserving evaluations, and the required loss and lifting properties. -/
structure DegreeEvaluationLattice (M : RankedSubspaceSystem.{0} K) (hM : M.totalValuation = 1) where
  S : Type
  [rk : NormalizedCompleteValuedLattice S]
  evaluation_lattice_mass_one : totalValuation S = 1
  ev : K → S →o M.Sub Unit
  val_eval_eq_family_val : ∀ s x, val (ev s x) = val x
  evaluation_top : ∀ s, ev s ⊤ = ⊤
  constantLift : BoundedLatticeHom (M.Sub Unit) S
  evaluation_constant_section : ∀ s U, ev s (constantLift U) = U
  dg : S → ℝ≥0∞
  completed_degree_const_eq_zero : ∀ U, dg (constantLift U) = 0
  degree_le_of_tendsto_dist_zero : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => ContinuousValuedLattice.valuationDistance (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.toSubspaceSystem.Hom M.toSubspaceSystem,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k), ∃ h : ValuedFiltration S,
    (∀ s a, ev s (h.step a) = ((D.h hM).evaluationFiber (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).degreeDefect ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = ValuedFiltration.unitStep (U v)) →
      (∀ v, D.g v = PolynomialFiltrations.projectiveChartMatrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ conePairing (ValuedFiltration.unitStep x) h
attribute [instance] DegreeEvaluationLattice.rk
end Shukta.DigitFiltrations
-- REGION C1 (editable):
namespace Shukta.DigitFiltrations.DigitReplication

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}



theorem embedded_dual_apply_disjoint_block (h : Disjoint (Set.range ι) (Set.range ι')) (φ : DigitCovector p) (v : DigitVector p) :
    embedDigitCovector ι φ (embedDigitVector ι' v) = 0 := by
  rw [embedDigitCovector, LinearMap.comp_apply, ← map_zero φ]
  congr 1
  ext m
  exact Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem reindex_vector_ne_zero {v : DigitVector p} (h : v ≠ 0) : embedDigitVector ι v ≠ 0 := by
  simpa using (embed_digit_vector_injective ι).ne h

theorem action_fixes_embedded_of_basis_fixed {g : finitaryDigitAutomorphisms p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : DigitVector p) : g.1 (embedDigitVector ι v) = embedDigitVector ι v :=
  LinearMap.congr_fun (Finsupp.basisSingleOne.ext (f₁ := g.1.toLinearMap ∘ₗ embedDigitVector ι) (f₂ := embedDigitVector ι) fun n ↦ by
    simpa [embedDigitVector, e] using h n) v

/-- The homomorphism acts by the same automorphism inside every designated block and fixes every coordinate outside those blocks. -/
def IsBlockDiagonalAction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (embedDigitVector (t l) v) = embedDigitVector (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev HasLeaveOneOutProjection (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem real_ultralimit_compatible_bound {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) (s : Finset L) :
    ∃ δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, IsBlockDiagonalAction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g ↦ ⟨by simp, fun n _ ↦ rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := exists_finitary_reindex_hom (p := p) (t a)
    have hD g := action_fixes_embedded_of_basis_fixed fun k ↦ (hδ g).2 _ fun l hl ↦
      Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl ha)) ⟨k, rfl⟩
    have hR g l (hl : l ∈ s) := action_fixes_embedded_of_basis_fixed fun k ↦
      (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl ha)) ⟨k, rfl⟩)
    have hcomm h g : Commute (ρ h) (δ g) :=
      Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.basisSingleOne.ext fun n ↦ by
        change (ρ h).1 ((δ g).1 (e p n)) = (δ g).1 ((ρ h).1 (e p n))
        obtain ⟨m, rfl⟩ | hna := em (n ∈ Set.range (t a))
        · rw [← embed_digit_vector_basis, hD, (hρ h).1, hD]
        obtain ⟨l, hl, m, rfl⟩ | hns := em (∃ l ∈ s, n ∈ Set.range (t l))
        · rw [(hρ h).2 _ hna, ← embed_digit_vector_basis, (hδ g).1 l hl, hR h l hl]
        push Not at hns
        rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]))
    refine ⟨(ρ.noncommCoprod δ hcomm).comp (.prod (.id _) (.id _)),
      fun g ↦ ⟨fun l hl v ↦ ?_, fun n hn ↦ ?_⟩⟩ <;> change (ρ g).1 ((δ g).1 _) = _
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · simp_all
      · rw [(hδ g).1 l hl, hR g l hl]
    · rw [(hδ g).2 n fun l hl ↦ hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (by simp))]

theorem IsBlockDiagonalAction.contragredientAction [Fintype L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) {δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p}
    (h : IsBlockDiagonalAction t Finset.univ δ)
    (g : finitaryDigitAutomorphisms p) (l : L) (φ : DigitCovector p) : contragredientAction (δ g) (embedDigitCovector (t l) φ) = embedDigitCovector (t l) (contragredientAction g φ) := by
  refine Finsupp.basisSingleOne.ext fun n ↦ ?_
  show embedDigitCovector (t l) φ ((δ g)⁻¹.1 (e p n)) = embedDigitCovector (t l) _ (e p n)
  rw [← map_inv]
  obtain ⟨l', m, rfl⟩ | hb := em (∃ l', n ∈ Set.range (t l'))
  · rw [← embed_digit_vector_basis, (h g⁻¹).1 l' (by simp)]
    by_cases hl : l = l'
    · subst hl
      simp only [embed_covector_apply_embed_vector]
      rfl
    · simp only [embedded_dual_apply_disjoint_block (ht hl)]
  push Not at hb
  rw [(h g⁻¹).2 n fun l' _ ↦ hb l']
  simp [embedDigitCovector, e, hb]

end Shukta.DigitFiltrations.DigitReplication
namespace Shukta.DigitFiltrations
open scoped NNReal
open MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {Ξ x y z : M.F}

theorem IsReductionCompatible.reductionChain_refl (Ξ x : M.F) : IsReductionCompatible Ξ x x := by
  simp [IsReductionCompatible, commonRayDistance]
theorem IsReductionCompatible.trans (h : IsReductionCompatible Ξ x y) (h' : IsReductionCompatible Ξ y z) : IsReductionCompatible Ξ x z := by
  unfold IsReductionCompatible at *
  linarith [ray_dist_triangle Ξ x y z, ray_dist_nonneg Ξ x z]
theorem IsReductionCompatible.smul (h : IsReductionCompatible Ξ x y) (c : ℝ≥0) : IsReductionCompatible Ξ (c • x) (c • y) := by
  simp_all [IsReductionCompatible, ray_dist_smul]
theorem IsReductionCompatible.ray_dist_eq_transport_dist (h : IsReductionCompatible Ξ x y) (z : M.F) : commonRayDistance Ξ x z = commonRayDistance Ξ y z := by
  unfold IsReductionCompatible at h
  linarith [ray_dist_comm Ξ x y, ray_dist_triangle Ξ x y z, ray_dist_triangle Ξ y x z]

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.RelativeFiltrationLimits
open Filter Topology MeasureTheory MetricCone CompleteCAT0Space
open scoped NNReal

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

instance instIsFiniteMeasureRealSlopeGapLaw (x y : M.F) : IsFiniteMeasure (slopeGapLaw x y) := by unfold slopeGapLaw
                                                                                                  infer_instance

theorem slope_difference_mem_lp_two (x y : M.F) : MemLp (fun t : ℝ => t) 2 (slopeGapLaw x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((x.memLp_fst_joint_slope_measure y).sub (x.memLp_snd_joint_slope_measure y))

theorem integrable_gaussian_tail_shifted {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  (h.abs.sub (memLp_const A)).pos_part.integrable_sq

theorem tendsto_dist_truncate_ultralimit {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (· ^ 2)
    (.of_forall fun A ↦ by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA ↦ .of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs t]
      bound)
    h.integrable_sq
    (.of_forall fun t ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA ↦ by
      simp_all))

/-- The squared distance is bounded by twice the clipped second moment plus twice the squared clipping level times the mass. -/
theorem dist_sq_le_clipped_integral_add_mass (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂slopeGapLaw x y) + 2 * A ^ 2 * M.totalValuation := by
  have hint := integrable_gaussian_tail_shifted (slope_difference_mem_lp_two x y) A
  have := integral_mono (slope_difference_mem_lp_two x y).integrable_sq
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t ↦ by
      have h1 : |t| ≤ max (|t| - A) 0 + |A| := by grind
      simp only [Pi.add_apply]
      nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|), pow_le_pow_left₀ (abs_nonneg t) h1 2]
  simp at this
  rw [show ∫ t, t ^ 2 ∂slopeGapLaw x y = dist x y ^ 2 by
      rw [slopeGapLaw, integral_map (by fun_prop) (by fun_prop), ValuedFiltration.dist_sq_eq_slope_difference_moment],
    integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
    show (slopeGapLaw x y).real Set.univ = M.totalValuation by
      rw [slopeGapLaw, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, ValuedFiltration.joint_slope_measure_real_univ]
      rfl] at this
  linarith

theorem pairing_left_box {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (V x : X) :
    conePairing V (x ⊞₂ V) = conePairing V x + conePairing V V := by
  simpa [cone_pairing_self] using ConeCalculus.pairing_box_smul_self_rD V x 1

theorem relative_dist_eq_of_pairing_add {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    commonRayDistance V u u' = dist u u' := by
  simp [commonRayDistance, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h]

theorem relative_dist_shift_eq_of_pairing_add {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    commonRayDistance V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  simp [commonRayDistance, show ∀ (t : ℝ≥0) w, (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w ↦ by
    simpa using box_ray_shift_add w V 1 t, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add h]

theorem slope_difference_box_right_eq_zero (V u : M.F) : slopeGapLaw (u ⊞₂ V) V = slopeGapLaw u 0 := by
  simpa using slope_gap_law_box_of_pairing_additive V u 0 (by simp)

/-- The difference of pairings with a fixed filtration is bounded by the polarization expression using the relative distance. -/
theorem pairing_sub_le_relative_dist_bound (V x u : M.F) :
    conePairing x u - conePairing V u ≤ (dist x V ^ 2 + radialNorm u ^ 2 - commonRayDistance V x (u ⊞₂ V) ^ 2) / 2 := by
  linarith [pow_le_pow_left₀ (ray_dist_nonneg V x (u ⊞₂ V)) (ray_dist_le_dist V x (u ⊞₂ V)) 2,dist_sq_eq_norm_sq_sub_pairing x (u ⊞₂ V), dist_sq_eq_norm_sq_sub_pairing x V, radial_norm_sq_box u V, MetricCone.pairing_sum_le_pairing_box x u V, cone_pairing_comm V u]

/-- An additive pairing and a convolution identity express the squared distance to the reference filtration by a parallelogram formula. -/
theorem dist_sq_of_box_eq_relative_shift {V x y z : M.F} (h : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add (pairing_left_box V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using smul_box_smul_same (1 : ℝ≥0) 1 V] at h1
  simp only [← h1, dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right]
  rw [cone_pairing_comm (x ⊞₂ y) V, h, cone_pairing_comm x V, cone_pairing_comm y V]
  push_cast
  ring

theorem relative_dist_le_of_box_eq {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : commonRayDistance V z x ≤ dist y V :=
  (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ 1).trans (by simpa [← e] using dist_box_le_sum_dist x y x V)

theorem exists_action_of_eventual_subgroups {I : Type} {𝒰 : Ultrafilter I} {P : I → RankedSubspaceSystem.{0} K}
    (U : RankedSubspaceSystem.LatticeUltralimit 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, RankedSubspaceSystem.SubspaceSystemAction (H i) (P i)) :
    ∃ (B : RankedSubspaceSystem.SubspaceSystemAction Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.inducedValuation S) =
        U.inducedValuation fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.exists_equivariant_group_action b
  let π : Γ → ∀ i, H i := fun g i ↦ if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ g : ∀ᶠ i in 𝒰, π g i = g :=
    (hH g).mono fun i h ↦ by aesop
  refine ⟨⟨⟨fun g ↦ c.hom (π g), fun ι _ A ↦ ?_, fun g h ι _ A ↦ ?_⟩, fun g ↦ c.subspaceRank (π g)⟩, π, hπ,
    fun g ↦ hc (π g)⟩
  · rw [show π 1 = 1 by ext; aesop]
    exact c.one ι A
  obtain ⟨S, rfl⟩ := U.surjective_quotient_projection A
  rw [← c.mul, hc, hc]
  refine U.cls_eq_of_eventually_eq ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e ↦ ?_)
  rw [(Subtype.ext (by simp_all) : π (g * h) i = (π g * π h) i)]

variable {d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {V : M.F} {V' : N.F} (h : RankedSubspaceSystem.IsAsymptoticFiltrationModel d V V')
include h

theorem embedded_shift_slope_measure (x : M.F) : (d.actOnFiltration2 x ⊞₂ V').slopeMeasure = slopeGapLaw x V := by
  have hz (z : N.F) : z.slopeMeasure = slopeGapLaw z 0 := by
    have e := congrArg (Measure.map fun q ↦ 2 * q.1 - q.2) (z.joint_measure_convolution_compat 0)
    rw [box_zero_right, ValuedFiltration.joint_slope_measure_self_eq_diagonal, Measure.map_map, Measure.map_map] at e
    · simpa only [slopeGapLaw, Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
        Measure.map_id'] using e
    all_goals fun_prop
  have e := slope_gap_law_box_of_pairing_additive V' (d.actOnFiltration2 x) (d.actOnFiltration2 V)
    (h.opposite_pairs.symm.pairing_box_eq_add_of_flat_locus (h.pairwise_split x).symm (h.pairwise_split V).symm)
  rw [h.opposite_pairs] at e
  rw [hz, e, slopeGapLaw, slopeGapLaw]
  exact congrArg _ (ValuedFiltration.joint_slope_measure_map_of_pairing_le _ _ _ (h.cone_pairing_eq_joint_moment x).le)

theorem relative_shift_dist_eq (x y : M.F) : dist (d.actOnFiltration2 x ⊞₂ V') (d.actOnFiltration2 y ⊞₂ V') = commonRayDistance V x y := by
  rw [h.opposite_pairs.symm.dist_box_le_sum_dist (h.pairwise_split x).symm (h.pairwise_split y).symm, h.model_dist_eq_iInf_convolution_dist]
  rfl

theorem normalized_embedding_box_shift (u : M.F) : d.actOnFiltration2 (u ⊞₂ V) ⊞₂ V' = d.actOnFiltration2 u := by
  rw [d.filtration_action_convolution (h.cone_pairing_eq_joint_moment u), h.opposite_pairs.box_box_opposite_cancel (h.pairwise_split u)]

end Shukta.DigitFiltrations.RelativeFiltrationLimits
namespace Shukta.DigitFiltrations
namespace DigitFrameOperations
open Filter
open scoped BigOperators
open Finsupp Submodule
section
variable {R : Type} [CommRing R] {g g' : finitaryLinearAutomorphismGroup R} {d : ℕ}
/-- The submodule of finitely supported vectors whose support lies in the specified finite set. -/
abbrev finiteCoordinateSubmodule (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem mem_coordinate_submodule_iff_support {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ finiteCoordinateSubmodule R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem single_mem_coordinate_submodule {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ finiteCoordinateSubmodule R s :=
  single_mem_supported R 1 h
theorem coordinate_submodule_eq_span_single (s : Finset ℕ) : finiteCoordinateSubmodule R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R _
theorem supported_aut_maps_range_into_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {a : ℕ →₀ R} (ha : a ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    g.1 a ∈ finiteCoordinateSubmodule R (Finset.range d) := by
  rw [coordinate_submodule_eq_span_single] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (coordinate_submodule_eq_span_single _).le (mem_coordinate_submodule_iff_support.2 (hg.2 l (by simp_all)))
theorem identity_aut_supported_in_range (d : ℕ) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (1 : finitaryLinearAutomorphismGroup R) d :=
  ⟨fun _ _ ↦ rfl, fun _ hl ↦ support_single_subset.trans (by simp_all)⟩
theorem aut_supported_in_larger_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {d' : ℕ} (h : d ≤ d') : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d' := by
  grind [finitaryLinearAutomorphismGroup.HasFiniteSupportBound]
theorem mul_aut_supported_in_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hg' : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g' d) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (g * g') d :=
  ⟨fun l hl ↦ by simp [hg.1 l hl, hg'.1 l hl], fun l hl ↦ mem_coordinate_submodule_iff_support.1 (supported_aut_maps_range_into_range hg (supported_aut_maps_range_into_range hg' (single_mem_coordinate_submodule (Finset.mem_range.2 hl))))⟩
theorem inv_aut_supported_in_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g⁻¹ d := by
  refine ⟨fun l hl ↦ g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm), fun k hk l hl ↦ Finset.mem_range.2 (by_contra fun h ↦ ?_)⟩
  have this m : g.1 (single m 1) l = single m 1 l := by
    by_cases hm : m < d
    · simp [show m ≠ l by omega, notMem_support_iff.1 fun h' ↦ h (by simpa using hg.2 m hm h')]
    · rw [hg.1 m (not_lt.1 hm)]
  exact mem_support_iff.1 hl ((LinearMap.congr_fun (Finsupp.basisSingleOne.ext (f₁ := (lapply l).comp g.1.toLinearMap) (f₂ := lapply l) this) (g.val.symm (single k 1))).symm.trans (by simp [single_apply]; omega))
theorem supported_aut_maps_range_onto_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    (finiteCoordinateSubmodule R (Finset.range d)).map g.1.toLinearMap = finiteCoordinateSubmodule R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ ↦ h ▸ supported_aut_maps_range_into_range hg ha) fun a ha ↦ ⟨g.val.symm a,
    supported_aut_maps_range_into_range (inv_aut_supported_in_range hg) ha, g.val.apply_symm_apply a⟩
/-- The dilatransvection with invertible multiplier and a functional vanishing on all sufficiently late basis vectors. -/
def finitaryDilatransvection (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : finitaryLinearAutomorphismGroup R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem finitary_dilatransvection_apply {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (finitaryDilatransvection ψ w h hψ).1 x = x + ψ x • w := rfl
theorem dilatransvection_supported_in_range {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    finitaryLinearAutomorphismGroup.HasFiniteSupportBound (finitaryDilatransvection ψ w h hψ) d :=
  ⟨fun l hl ↦ by simp_all [finitary_dilatransvection_apply], fun l hl ↦ mem_coordinate_submodule_iff_support.1 (add_mem (single_mem_coordinate_submodule (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))⟩
theorem eq_sum_single_of_supported_in_range {a : ℕ →₀ R} (ha : a ∈ finiteCoordinateSubmodule R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ a l • single l (1 : R)) d]
  simpa using sum_of_support_subset a (mem_coordinate_submodule_iff_support.1 ha) single (by simp)
theorem is_unit_supported_aut_matrix (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  refine .of_mul_eq_one (.of fun β γ ↦ g.1.symm (single β 1) (π γ)) ?_
  ext α γ
  have key := DFunLike.congr_fun (g.1.symm_apply_apply (single (π α) 1)) (π γ : ℕ)
  rw [eq_sum_single_of_supported_in_range (mem_coordinate_submodule_iff_support.2 (hg.2 _ (π α).2)), map_sum] at key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp [Matrix.mul_apply, key, Matrix.one_apply, single_apply, Fin.val_inj]
end
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_finite_coordinate_submodule (s : Finset ℕ) : Module.finrank F (finiteCoordinateSubmodule F s) = s.card := by
  simp [(supportedEquivFinsupp (M := F) (R := F) _).finrank_eq]
/-- Two submodules of a finite coordinate range admit a common adapted basis obtained by a supported automorphism. -/
theorem exists_common_coordinate_basis {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ finiteCoordinateSubmodule F (Finset.range d))
    (h' : S' ≤ finiteCoordinateSubmodule F (Finset.range d)) : ∃ (g : finitaryLinearAutomorphismGroup F) (s s' : Finset ℕ), finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (finiteCoordinateSubmodule F s).map g.1.toLinearMap ∧
      S' = (finiteCoordinateSubmodule F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, hPositiveOrNonneg, hIntersectionSpanWitness, hIntersectionBasisIndependent⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at hIntersectionSpanWitness
  have hLinearExtensionality U (hU : S ⊓ S' ≤ U) :
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U :=
    let ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_id_extension hIntersectionBasisIndependent
      fun x hx ↦ hU (hPositiveOrNonneg hx)
    ⟨t, h0t, hli, le_antisymm (span_le.2 htU) hUt⟩
  obtain ⟨t1, hWitnessSideConditions, hFirstExtensionIndependent, rfl⟩ := hLinearExtensionality S inf_le_left
  obtain ⟨t2, hSecondBasisContainsIntersection, hSecondExtensionIndependent, rfl⟩ := hLinearExtensionality S' inf_le_right
  obtain ⟨w, hwV, huw, hTruncationCorrespondence, hExtendedBasisIndependent⟩ := exists_linearIndepOn_id_extension (hFirstExtensionIndependent.union (hSecondExtensionIndependent.mono Set.sdiff_subset) $
    disjoint_def.2 fun x hx1 hx2 ↦ by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel hSecondBasisContainsIntersection ▸ hSecondExtensionIndependent)).2.2
      simp at *
      exact disjoint_def.1 this x (hIntersectionSpanWitness ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2) (Set.union_subset
    (fun x hx ↦ h (subset_span hx)) fun x hx ↦ h' (subset_span hx.1))
  have hExtendedBasisSpansRange :=
    le_antisymm (span_le.2 hwV) hTruncationCorrespondence
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [← toENat_rank_span_set ((linearIndependent_single_one F ℕ).linearIndepOn _), ← toENat_rank_span_set hExtendedBasisIndependent, Set.image_id, hExtendedBasisSpansRange, ← supported_eq_span_single])
  let v := fun l ↦ if l < d then b l else single l 1
  have hlo : ∀ l ∈ Finset.range d, v l = b l := by aesop
  have hhi : ∀ l ∈ (Finset.range d : Set ℕ)ᶜ, v l = single l 1 := by aesop
  have hUniformPointwiseBound : span F (v '' (Finset.range d)) = finiteCoordinateSubmodule F (Finset.range d) := by
    rw [Set.image_congr hlo, hb.image_eq, hExtendedBasisSpansRange]
  have hUpperTailCondition : span F (v '' (Finset.range d : Set ℕ)ᶜ) = supported F F (Finset.range d : Set ℕ)ᶜ := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F v := by
    rw [← linearIndepOn_univ_iff, ← Set.union_compl_self (Finset.range d : Set ℕ)]
    refine (((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ hExtendedBasisIndependent)).congr fun l hl ↦ (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl ↦ (hhi l hl).symm) ?_
    exact hUniformPointwiseBound ▸ hUpperTailCondition ▸ disjoint_supported_supported disjoint_compl_right
  let E := (Module.Basis.mk hli (by
    rw [top_le_iff, ← Set.image_univ, ← Set.union_compl_self (Finset.range d : Set ℕ), Set.image_union, span_union, hUniformPointwiseBound, hUpperTailCondition, ← supported_union, Set.union_compl_self, supported_univ])).repr.symm
  have hE l : E (single l 1) = v l := by aesop
  have h1 l : d ≤ l → E (single l 1) = single l 1 := by simp_all
  have key t (ht : t ⊆ b '' Finset.range d) : span F t = (finiteCoordinateSubmodule F ((Finset.range d).filter (b · ∈ t))).map E.toLinearMap := by
    rw [coordinate_submodule_eq_span_single, map_span, ← Set.image_comp]
    congr 1
    ext x
    exact ⟨fun hx ↦ by obtain ⟨l, hl, rfl⟩ := ht hx; aesop, by aesop⟩
  exact ⟨⟨E, eventually_atTop.2 ⟨d, h1⟩⟩, _, _, ⟨h1, fun l hl ↦ hE l ▸ mem_coordinate_submodule_iff_support.1 (hUniformPointwiseBound ▸ subset_span (Set.mem_image_of_mem v (Finset.mem_range.2 hl)))⟩, Finset.filter_subset _ _, Finset.filter_subset _ _,
    key _ (hb.image_eq ▸ Set.subset_union_left.trans huw),
    key _ (hb.image_eq ▸ (by grind : t2 ⊆ t1 ∪ t2 \ t0).trans huw)⟩
end DigitFrameOperations
open scoped NNReal
open MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

/-- Records an opposite frame, a flat target cone, and ray and pairing comparisons for the generators of a filtration relation. -/
structure HasCompatibleSpanGenerators (Ξ oppositeFiltration : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration
  flat : IsFlatSubcone ℬ
  pairwise_split : ∀ y ∈ ℬ, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y
  mem : ∀ x y, S x y → y ∈ ℬ
  tendsto_of_approximation : ∀ x y, S x y → IsReductionCompatible Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → conePairing y y' ≤ conePairing x x'

variable {Ξ oppositeFiltration : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.mem_left_box_cone_of_span {𝒦 : Set M.F} (hCone : IsBoxCone 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 :=
  h.rec (hS _ _ ·) hCone.zero (fun c _ _ _ ↦ hCone.smul c _) fun _ _ ih ih' ↦ hCone.box _ ih _ ih'
namespace HasCompatibleSpanGenerators
variable (G : HasCompatibleSpanGenerators Ξ oppositeFiltration ℬ S)
include G

theorem matrixSupSubspace_mem_lattice (h : Span S x y) : y ∈ ℬ :=
  h.rec (G.mem _ _ ·) G.flat.zero (fun c _ _ _ ↦ G.flat.smul c _) fun _ _ ih ih' ↦ G.flat.box _ ih _ ih'
private theorem span_pairing_le_of_generator_bound {u v} (statusFlagWeight : v ∈ ℬ) (huv : ∀ x y, S x y → conePairing v y ≤ conePairing u x)
    (h : Span S x y) : conePairing v y ≤ conePairing u x := by
  induction h with
  | gen hs => simp_all
  | zero => simp
  | smul c _ ih =>
    simp only [cone_pairing_smul_right]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.matrixSupSubspace_mem_lattice ha) _ (G.matrixSupSubspace_mem_lattice hb) _ statusFlagWeight]
    exact (add_le_add ih ih').trans (pairing_sum_le_pairing_box _ _ _)
theorem span_pairing_right_le_left (h : Span S x y) (h' : Span S x' y') : conePairing y y' ≤ conePairing x x' := by
  refine G.span_pairing_le_of_generator_bound (G.matrixSupSubspace_mem_lattice h) (fun a b hab ↦ ?_) h'
  rw [cone_pairing_comm y, cone_pairing_comm x]
  exact G.span_pairing_le_of_generator_bound (G.mem _ _ hab) (G.ge a b · · hab) h
theorem ray_equiv_of_span (h : Span S x y) : IsReductionCompatible Ξ x y :=
  h.rec (G.tendsto_of_approximation _ _ ·) (.reductionChain_refl _ _) (fun c _ _ _ ih ↦ ih.smul c) fun ha hb ih ih' ↦
    (pairing_le_of_ray_equiv G.opposite_pairs (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice ha)) (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice hb)) ih ih').2
      (G.span_pairing_right_le_left ha hb)
/-- The generated relation preserves cone pairing between any two related pairs. -/
theorem span_preserves_cone_pairing (h : Span S x y) (h' : Span S x' y') : conePairing x x' = conePairing y y' :=
  le_antisymm (pairing_le_of_ray_equiv G.opposite_pairs (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice h)) (G.pairwise_split _ (G.matrixSupSubspace_mem_lattice h'))
    (G.ray_equiv_of_span h) (G.ray_equiv_of_span h')).1 (G.span_pairing_right_le_left h h')
theorem span_left_eq_of_common_right (h : Span S x y) (h' : Span S x' y) : x = x' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, G.span_preserves_cone_pairing h h, G.span_preserves_cone_pairing h' h', G.span_preserves_cone_pairing h h']
  ring
/-- The set of first components in the generated relation is a flat subcone. -/
theorem span_left_projection_flat : IsFlatSubcone {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ ↦ ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ ↦ ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ ↦ by
    rw [G.span_preserves_cone_pairing hz (h.box h'), G.span_preserves_cone_pairing hz h, G.span_preserves_cone_pairing hz h',
      G.flat.add _ (G.matrixSupSubspace_mem_lattice h) _ (G.matrixSupSubspace_mem_lattice h') _ (G.matrixSupSubspace_mem_lattice hz)]
end HasCompatibleSpanGenerators
namespace HasBoundedSlopeRange
open Filter Topology MeasureTheory Set
open scoped ENNReal
open ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} {R R' : ℝ}

theorem step_eq_top_of_le_neg_radius (h : HasBoundedSlopeRange x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := by
  simpa [h.1] using x.anti ha

theorem entropyProfile_nonneg (h : HasBoundedSlopeRange x R) (hm : totalValuation L = 1) : 0 ≤ R := by
  by_contra! hR
  rw [totalValuation, ← h.1, h.2 (-R) (by linarith), NormalizedCompleteValuedLattice.val_bot] at hm
  simp at hm

theorem bounded_slope_range_box_same_radius (hx : HasBoundedSlopeRange x R) (hy : HasBoundedSlopeRange y R) : HasBoundedSlopeRange (x ⊞₂ y) (2 * R) := by
  simp only [filtration_box_eq_join_val]
  refine ⟨eq_top_iff.2 (le_iInf₂ fun c hc ↦ le_iSup_of_le (-R) (by simp [hx.1, hy.step_eq_top_of_le_neg_radius (a := c + R) (by grind)])), fun c hc ↦ eq_bot_iff.2 ?_⟩
  · obtain ⟨c', h1, h2⟩ := exists_between hc
    refine (iInf₂_le c' h2).trans (iSup_le fun a ↦ ?_)
    rcases le_or_gt a R with ha | ha
    · simp [hy.2 (c' - a) (by linarith)]
    · simp [hx.2 a ha]



theorem discretizeLevels (h : HasBoundedSlopeRange x R) {δ : ℝ} (hδ : 0 < δ) : HasBoundedSlopeRange (x.discretizeLevels δ 0 hδ) (R + δ) := by
  simp only [HasBoundedSlopeRange, step_discretize_levels, sub_zero]
  refine ⟨h.step_eq_top_of_le_neg_radius ?_, fun a ha ↦ h.2 _ ?_⟩
  · nlinarith [Int.ceil_lt_add_one (-(R + δ) / δ), mul_div_cancel₀ (-(R + δ)) hδ.ne']
  · linarith [(div_le_iff₀' hδ).1 (Int.le_ceil (a / δ))]

theorem finite_range_discretize_of_bounded (h : HasBoundedSlopeRange x R) {δ : ℝ} (hδ : 0 < δ) :
    (range (x.discretizeLevels δ 0 hδ).step).Finite := by
  refine (((finite_Icc ⌊-R / δ⌋ ⌈R / δ⌉).image fun k : ℤ ↦ x.step (0 + δ * k)).insert ⊤).insert ⊥
    |>.subset ?_
  rintro _ ⟨a, rfl⟩
  by_cases h1 : 0 + δ * ⌈(a - 0) / δ⌉ ≤ -R
  · exact .inr (.inl (h.step_eq_top_of_le_neg_radius h1))
  by_cases h2 : R < 0 + δ * ⌈(a - 0) / δ⌉
  · exact .inl (h.2 _ h2)
  refine .inr (.inr ⟨_, ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩, rfl⟩)
  · rw [div_lt_iff₀ hδ]
    linarith
  · rw [lt_div_iff₀ hδ]
    linarith

end HasBoundedSlopeRange
namespace SlopeRangeEstimates

variable {L : Type*} [NormalizedCompleteValuedLattice L] {x z : ValuedFiltration L} {R ϑ : ℝ} {r : ℕ}

theorem radial_norm_le_of_bounded_slopes (hL : totalValuation L = 1) (hR : 0 ≤ R) (hx : HasBoundedSlopeRange x R) : radialNorm x ≤ R := by
  nlinarith [ValuedFiltration.radial_norm_sq_le_of_bounded_steps hx.1 hx.2]

end SlopeRangeEstimates
end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
open MeasureTheory DigitProbability DigitProbabilityLemmas

variable {Γ Δ Θ : Type}

theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B := measureReal_mono h
theorem eventProb_le_add_of_covered {A B C : DigitSampleSpace → Prop} {b c : ℝ} (hb : uniformEventProb B ≤ b) (hc : uniformEventProb C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : uniformEventProb A ≤ b + c :=
  (DigitProbability.eventProb_le_add_of_covered h).trans (add_le_add hb hc)
theorem event_prob_or_le_add {B C : DigitSampleSpace → Prop} {b c : ℝ} (hb : uniformEventProb B ≤ b) (hc : uniformEventProb C ≤ c) :
    uniformEventProb (fun ω => B ω ∨ C ω) ≤ b + c :=
  eventProb_le_add_of_covered hb hc fun _ hB hC h ↦ h.elim hB hC

theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := by simp [IsDeterminedBy]

theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E)
    (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    IsLocallyUniform (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  simpa only [Equiv.coe_addRight, Function.FactorsThrough.extend_apply hf] using h.shearTransform hE fun z ↦ Equiv.addRight (Function.extend Z f 0 z)
/-- A uniform replacement jointly independent of the second input with the first input can attain the given mismatch bound. -/
theorem exists_uniform_coupling_indep_of_pair [Fintype Γ] {A : DigitSampleSpace → Δ} {B : DigitSampleSpace → Θ} {V E₀ : DigitSampleSpace → Γ} (h : Indep A B)
    (hV : IsDeterminedBy V A) (h₀ : IsLocallyUniform E₀) : ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep (commonRefinement E A) B ∧
      uniformEventProb (fun ω => E ω ≠ V ω) ≤ uniformEventProb fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.commonRefinement h.2.1
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := exists_indep_approx_with_fresh_support (h.1.local_of_determined_by hV) h₀ (indep_const_of_local h₀.1) I
  refine ⟨E, hE, ((indep_of_disjoint_coordinate_support (depends_on_restrict_digit_coordinates U) hI hU.symm).box_assoc_on_compatible_points h).1.mono (fun ω ω' e ↦ by aesop) (determined_by_refl B), hle⟩

end Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
namespace Shukta.DigitFiltrations.ShiftedLatticeFiltration


end Shukta.DigitFiltrations.ShiftedLatticeFiltration

end
end
section
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta.PolynomialFiltrations
namespace FiltrationRankBounds
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Bounds the source rank when its matrix image is contained in the join of two target subspaces. -/
theorem rank_le_of_map_le_sup t {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    subspaceRank A ≤ subspaceRank (M := M) (A ⊓ Z.pullbackTensorValuation t) + subspaceRank B := by
  have hr := ENNReal.toReal_mono (relative_rank_ne_top _ _) (M.rel_le_rel_of_left_le h Z)
  simp only [M.rel_matrix_map_eq_comap, M.rel_sup_right_eq, rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank] at hr
  linarith [subspace_rank_nonneg (B ⊓ Z)]

open HasMatrixSplitGain in
theorem row_filtration_le_of_row_smul {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) e : coordinateProductFamily g A e ≤ coordinateProductFamily g' A e := by
  have hl : rowLinearPolynomial g 0 = C c * rowLinearPolynomial g' 0 := by
    simp [rowLinearPolynomial, h]; ring
  have hm := map_binary_basis_le_of_divisibility g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir ↦ hA hir) fun i hi ↦ ⟨C c ^ i * rowLinearPolynomial g 1 ^ (e - 1 - i), degree_lt_of_natDegree_lt ?_, ?_⟩
  · rwa [polynomial_linear_map_matrix_id, subspace_map_one] at hm
  · rw [← C_pow]
    exact (natDegree_C_mul_le ..).trans_lt ((row_linear_polynomial_pow_degree_le g 1 _).trans_lt (by simp; omega))
  · rw [LinearMap.id_apply, binaryFormBasisPolynomial, hl, mul_pow, id]; ring

variable {k : ℕ} (D : DivisorFiltrationData M k)

/-- Multiplies the specified powers of the first row polynomials in the configuration. -/
def rowPolynomialProduct (i : ℕ) : K[X] := ∏ v, rowLinearPolynomial (D.g v) 0 ^ i

/-- Forms a polynomial multiplication preimage of the common row constraint intersected with a constant subspace product. -/
def rowPolynomialPreimage (S : M.Sub Unit) (i : ℕ) : GradedSubspaceFamily M := fun e ↦
  (D.divisorConstrainedLevel (k * i + e) ⊓ coordinateProduct fun _ ↦ S).pullbackTensorValuation (polynomialMulMatrix (rowPolynomialProduct D i) e (k * i + e))

open HasMatrixSplitGain Finset in
/-- Membership in every shifted row constraint and the constant subspace product implies membership in the polynomial preimage. -/
theorem mem_row_preimage_of_mem_steps {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (coordinateProduct fun _ ↦ S).1)
    (hx : ∀ v, x ∈ (coordinateProductFamily (D.g v) (fun r ↦ (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (rowPolynomialPreimage D S i e).1 :=
  open LinearMap GradedMatrixCalculus GradedSaturation in by
  refine Submodule.mem_inf.2 ⟨(mem_iInf_subspace_iff ..).2 fun v ↦
    map_binary_basis_le_of_divisibility (D.g v) (D.det v) (A' := fun j ↦ (D.z v).step (D.R v - j))
    (mulLeft K (rowPolynomialProduct D i)) (i + ·)
    (fun r j hj ↦ (D.z v).anti (by gcongr))
    (fun r hr ↦ ⟨(∏ w ∈ univ.erase v, rowLinearPolynomial (D.g w) 0 ^ i) * rowLinearPolynomial (D.g v) 1 ^ (e - 1 - r),
      degree_lt_of_natDegree_lt ?_, ?_⟩) ⟨x, hx v, rfl⟩, by
    rw [coordinate_product_const_eq_pow] at hS ⊢
    exact matrix_map_pow_le _ _ ⟨x, hS, rfl⟩⟩
  · refine (natDegree_mul_le.trans (add_le_add ((natDegree_prod_le _ _).trans
      (sum_le_card_nsmul _ _ _ fun w _ ↦ row_linear_polynomial_pow_degree_le ..))
      (row_linear_polynomial_pow_degree_le ..))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [mulLeft_apply, rowPolynomialProduct, ← mul_prod_erase _ _ (mem_univ v), binaryFormBasisPolynomial,
      pow_add]; ring

variable [Infinite K]

open SaturatedGradedFamily Finset in
/-- Bounds the polynomial preimage rank by a sum of ranks associated with the specified nonzero direction. -/
theorem rank_row_preimage_le_sum_steps (S : M.Sub Unit) (i : ℕ) {p} (hp : p ≠ 0) e :
    subspaceRank (rowPolynomialPreimage D S i e) ≤ ∑ r ∈ range e, subspaceRank (M := M) (S ⊓ (D.divisorFiltration.evaluationFiber p).step (D.totalWindowRadius - (k * i + r : ℕ))) :=
  open GradedSaturation PolynomialBundleEstimates GradedMatrixCalculus Filter in by
  have hP : IsLinearFormProduct (rowPolynomialProduct D i) (k * i) := by
    rw [rowPolynomialProduct, prod_pow]
    induction i with
    | zero => simp [IsLinearFormProduct.one]
    | succ i ih =>
      rw [pow_succ', Nat.mul_succ]
      exact (is_linear_form_product_finset _ (substituted_linear_coeffs_ne_zero D)).mul ih
  induction e with
  | zero => simp [rank_fin_zero_subspace]
  | succ e ih =>
    obtain ⟨s, he, hs⟩ := ((hP.eventually_eval_product_comap_le (M := M) (e + 1)).and
      (eventually_all.2 fun v ↦ eventually_linear_form_eval_ne_zero
        (substituted_linear_coeffs_ne_zero D v))).exists
    let q := toRealCoordinates s
    have hq := projective_coordinates_ne_zero s
    rw [rank_eq_evaluation_add_linear_kernel hq, sum_range_succ, add_comm]
    refine add_le_add ((subspace_rank_mono ?_).trans ih) ?_
    · have hoff : D.IsOffDivisor (-q.1, -q.2) :=
        ⟨neg_ne_zero.2 hq, fun v ↦ by simpa only [DivisorFiltrationData.windowLogLinearForm, mul_neg, ← neg_add, neg_ne_zero] using hs v⟩
      unfold rowPolynomialPreimage
      rw [← add_assoc, subspace_pullback_pullback_eq_mul,
        linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul _
          ((Nat.add_le_add_right natDegree_linear_le _).trans_eq (add_comm ..)), mul_comm (rowPolynomialProduct D i),
        ← polynomial_mul_matrix_mul _ (Nat.add_le_add_right hP.linear_form_product_nat_degree_le e),
        ← linear_mul_matrix_eq_polynomial_mul, ← subspace_pullback_pullback_eq_mul, subspace_pullback_inf,
        D.divisor_level_comap_off_divisor hoff,
        GradedSubspaceFamily.const_graded_family_saturated S _ _ _ (rotated_pair_ne_zero hq)]
    · conv_rhs => rw [D.generated_fiber_step_eq, cutoff_index_sub_nat, inf_comm, ← evaluation_fiber_const S p]
      refine le_trans ?_ (asymptotic_inf_rank_le_fiber_rank _ _ hp)
      rw [← rank_evaluation_fiber_eq_asymptotic _ hq]
      rw [add_comm (e + 1)] at he
      exact subspace_rank_mono ((he _).trans (le_iSup_of_le _ (subspace_map_mono _ (inf_le_inf_right _ (D.divisor_level_le_generated_of_le le_rfl)))))

end FiltrationRankBounds
end Shukta.PolynomialFiltrations
end
open scoped BigOperators NNReal
noncomputable section
namespace Shukta.PolynomialFiltrations
namespace FiltrationRankBounds
open SubspaceSystem.Sub RankedSubspaceSystem MetricCone
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (c : IntegralOppositePair M)

/-- Intersects a filtration step at an integer level with the opposite filtration step at its negation. -/
def commonFiltrationSlice (m : ℤ) := c.z.step m ⊓ c.z'.step (-m)

/-- A slice projection fixes the common slice, annihilates the next step, and preserves subspaces compatible with both filtrations. -/
structure IsFiltrationSliceProjection (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ ↦ π w) ∈ (commonFiltrationSlice c m).1
  fix : ∀ w, (fun _ ↦ w) ∈ (commonFiltrationSlice c m).1 → π w = w
  sub : ∀ w, (fun _ ↦ w) ∈ (c.z.step m).1 → (fun _ ↦ w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ ↦ w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, ValuedFiltration.IsSplitElement c.z c.z' S → ∀ w, (fun _ ↦ w) ∈ S.1 → (fun _ ↦ π w) ∈ S.1

open GradedLeadingTerms in
theorem exists_projection_pythagorean m : ∃ π, IsFiltrationSliceProjection c m π := by
  refine ⟨uniformEventProb c m, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [commonFiltrationSlice, ← c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.1 m]
    exact ⟨fun _ ↦ w, trivial, rfl⟩
  · rintro w ⟨h, h'⟩
    refine grade_component_eq_self_of_mem (c := c) (m := m) h ?_
    rwa [integerStep, Int.cast_neg]
  · intro w hw
    have h := sub_component_mem_next_step (c := c) (m := m) hw
    rwa [integerStep, Int.cast_add, Int.cast_one] at h
  · intro w hw
    apply (mem_step_iff_lower_components_zero (c := c) (m := m + 1)).1 _ m (by omega)
    rwa [integerStep, Int.cast_add, Int.cast_one]
  · exact fun S hS w hw ↦ (c.exists_idempotent_of_opposite_steps.choose_spec.2.2.2.2.2.2 S).1 hS m ⟨_, hw, rfl⟩

/-- Bounds the sum of ranks of subspaces lying in distinct common slices and in a fixed ambient subspace. -/
theorem sum_rank_le_of_le_common_slices {T} {Y : ℕ → M.Sub Unit} N (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ commonFiltrationSlice c (c.R - i)) : ∑ i ∈ Finset.range N, subspaceRank (Y i) ≤ subspaceRank T :=
  open Finset in by
  have hsum n : subspaceRank ((range n).sup Y) = ∑ i ∈ range n, subspaceRank (Y i) := by
    induction n with
    | zero => simp [subspace_rank_bot]
    | succ n ih =>
      have hd : (range n).sup Y ⊓ Y n = ⊥ :=
        eq_bot_iff.2 ((inf_le_inf (Finset.sup_le fun i hi ↦ (hY i).trans (inf_le_left.trans (c.z.anti ?_))) ((hY n).trans inf_le_right)).trans_eq
          (c.opposite_pairs.step_inf_filtrations (a := ↑((c.R : ℤ) - n) + 1) (by linarith)))
      · have h := subspace_rank_modular ((range n).sup Y) (Y n)
        rw [hd, subspace_rank_bot] at h
        rw [sum_range_succ, range_add_one, sup_insert, ← ih, sup_comm]; linarith
      exact_mod_cast (by simp at hi; omega : (c.R : ℤ) - n + 1 ≤ c.R - i)
  exact hsum N ▸ subspace_rank_mono (Finset.sup_le fun i hi ↦ hT i (mem_range.1 hi))

/-- The intersection of a common slice and a filtration step lies in the shifted convolution step with the opposite filtration. -/
theorem common_slice_inf_le_conv_step {x : M.F} {R q : ℕ} (hx : IsBoundedIntegralFiltration x R) (hq : q ≠ 0) (m a : ℤ) :
    commonFiltrationSlice c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [IsBoundedIntegralFiltration.filtration_box_step hx (c.second_filtration_is_integral.smul q)]
  refine le_trans ?_ (le_iSup _ a)
  refine le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (le_of_eq ?_)))
  rw [ValuedFiltration.smul_filtration_step (by positivity)]
  congr 1; push_cast; field_simp; ring

/-- A slice projection sends the selected coefficient of a transformed tuple to the corresponding line evaluation under the step conditions. -/
theorem IsFiltrationSliceProjection.project_slice_mem_line_evaluation {𝔟 : SaturatedGradedFamily M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : generated_subspace_action M.W (homogeneousSubstitutionMatrix g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ ↦ κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsFiltrationSliceProjection c (c.R - i) π) : (fun _ ↦ π (κ i)) ∈ (𝔟.gradedJetEvaluation g c).1 := by
  have hm := (mem_unit_inf_iff.1 (hπ.mem (κ i))).2
  by_cases hi : (i : ℕ) ≤ 2 * c.R
  · push_cast [neg_sub] at hm
    refine (le_iSup _ ⟨i, by omega⟩ : _ ≤ 𝔟.gradedJetEvaluation g c) (Submodule.mem_inf.2 ⟨mem_unit_sup_iff_exists_sub.2 ⟨κ i,
      mem_unit_matrix_image_iff.2 ⟨generated_subspace_action _ (trunc K _ e) κ, Submodule.mem_inf.2
        ⟨(le_iSup _ e : _ ≤ 𝔟.jetFiber g _) ⟨κ, hκ, rfl⟩, (mem_coordinate_product_iff _ _).2 fun l ↦ ?_⟩, ?_⟩, ?_⟩, hm⟩)
    · rw [matrix_action_trunc_eq_ite]
      by_cases hl : (l : ℕ) < e <;> simp only [hl, ↓reduceDIte]
      exacts [h ⟨l, hl⟩, zero_mem _]
    · rw [GradedLeadingTerms.matrix_action_pi_component, matrix_action_trunc_eq_ite, dif_pos i.isLt]
    · have hs := hπ.sub (κ i) (by simpa using h i)
      push_cast at hs
      exact neg_sub (κ i) _ ▸ neg_mem hs
  · rw [← Int.cast_neg, OppositeFiltrationGrading.integral_step_eq_bot_of_lt c.second_filtration_is_integral
      (by omega), mem_unit_bot_iff] at hm
    exact (show π (κ i) = 0 from hm) ▸ zero_mem _

open Finset in
private theorem sum_range_descending_eq_triangular k : ∑ i ∈ range k, ((k : ℝ) - i) = k * (k + 1) / 2 := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Nat.cast_sum, sum_range_id,
    ← Nat.choose_two_right, Nat.cast_choose_two]
  ring

variable {x : M.F} {R : ℕ}

open Finset in
/-- Evaluates a weighted sum of filtration step ranks using the first two moments and the ambient rank. -/
private theorem weighted_sum_step_ranks_eq_moments (hx : IsBoundedIntegralFiltration x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ range N, (N - i : ℝ) * subspaceRank (x.step (R - i)) =
      (radialNorm x ^ 2 + (2 * (N - R) + 1) * x.slopeMoment + (N - R) * (N - R + 1) * M.totalValuation) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htop i : subspaceRank (x.step (R - (2 * R + i : ℕ))) = M.totalValuation :=
    congrArg subspaceRank (top_unique (hx.2.1 ▸ x.anti (by push_cast; linarith)))
  have hm := hx.radial_norm_sq_eq_weighted_rank_sum
  simp_rw [mul_sub, sub_right_comm (2 * (R : ℝ)) _ 1, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hm
  simp_rw [sum_range_add, htop, Nat.cast_add, add_sub_add_left_eq_sub, ← sum_mul, sum_range_descending_eq_triangular,
    sub_mul, sum_sub_distrib, ← mul_sum]
  push_cast
  linear_combination -hm / 2 - (R + k + 1 / 2 : ℝ) * hx.degree_realization_endpoint_identity

open Finset DigitFiltrations in
/-- Bounds the triangular sum of filtration step ranks in terms of ambient rank and the first two filtration moments. -/
theorem sum_step_ranks_le_moment_bound (hx : IsBoundedIntegralFiltration x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n} (hn : 2 * R ≤ n) :
    ∑ d ∈ range (n + 1), ∑ i ∈ range (d + 1), subspaceRank (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * totalRankDeficit x a + weightedRankDeficit x a := by
  obtain rfl := eq_sub_of_add_eq ha
  rw [PolynomialBundleEstimates.sum_range_sum_range_succ_eq_weighted]
  have hb := weighted_sum_step_ranks_eq_moments hx (N := s + (n + 1)) (by omega)
  rw [sum_range_add] at hb
  simp_rw [Nat.cast_add, add_sub_add_left_eq_sub, ← sub_sub] at hb
  have hnn : 0 ≤ ∑ i ∈ range s, (((s : ℝ) + ((n : ℝ) + 1)) - i) * subspaceRank (x.step (R - i)) :=
    sum_nonneg fun i hi ↦ mul_nonneg (sub_nonneg.2 (by simp at hi; norm_cast; omega)) (subspace_rank_nonneg _)
  rw [Nat.cast_choose_two, totalRankDeficit, weightedRankDeficit]
  push_cast at hb hnn ⊢
  linear_combination hb + hnn

end FiltrationRankBounds
end Shukta.PolynomialFiltrations
end
noncomputable section
namespace Shukta.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {S : Set (X × X)} {n n' x y z : X}

theorem compatible_of_opposite_nonneg (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ conePairing z n) (h₂ : 0 ≤ conePairing z n') : FlatLocus n n' z :=
  le_antisymm (pairing_sum_nonpos_of_box_eq_zero h z) (add_nonneg h₁ h₂)
theorem pairing_box_nonneg (h₁ : 0 ≤ conePairing z x) (h₂ : 0 ≤ conePairing z y) : 0 ≤ conePairing z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (pairing_sum_le_pairing_box z x y)
def IsParallelCompatible (S : Set (X × X)) z := ∀ q ∈ S, FlatLocus q.1 q.2 z
/-- This set consists of jointly compatible elements with an opposite that together form a pair compatible with every jointly compatible element. -/
def oppositeFamilyFlat (S : Set (X × X)) :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ IsParallelCompatible S x ∧ IsParallelCompatible S x' ∧ ∀ z, IsParallelCompatible S z → FlatLocus x x' z}
structure RelationProjectionData (S : Set (X × X)) : Prop where
  opposite_pairs : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  pairwise_split : ∀ q ∈ S, IsParallelCompatible S q.1 ∧ IsParallelCompatible S q.2

theorem oppositeFamilyFlat.pairCompatibility (hx : x ∈ oppositeFamilyFlat S) : IsParallelCompatible S x :=
  hx.choose_spec.2.1
theorem oppositeFamilyFlat.pairing_sum_le_pairing_box (hx : x ∈ oppositeFamilyFlat S) (hy : IsParallelCompatible S y) (hz : IsParallelCompatible S z) :
    conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [cone_box_comm, FlatLocus.pairing_sum_le_pairing_box h (hp y hy) (hp z hz), add_comm]
theorem oppositeFamilyFlat.box_assoc_on_compatible_points (hx : x ∈ oppositeFamilyFlat S) (hy : IsParallelCompatible S y) (hz : IsParallelCompatible S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [cone_box_comm] using (FlatLocus.box_assoc_on_compatible_points h (hp z hz) (hp y hy)).symm
namespace RelationProjectionData
variable (h : RelationProjectionData S)
include h
theorem stepBoxUnion_mem_sublattice (hn : (n, n') ∈ S) : n ∈ oppositeFamilyFlat S :=
  ⟨n', h.opposite_pairs _ hn, (h.pairwise_split _ hn).1, (h.pairwise_split _ hn).2, fun _ hz ↦ hz _ hn⟩
/-- The common flat generated by a mutually compatible family of opposite pairs is a flat cone. -/
theorem is_flat_cone_of_opposite_family : IsFlatSubcone (oppositeFamilyFlat S) :=
  ⟨⟨0, box_zero_right 0, fun _ _ ↦ zero_mem_flat_locus _ _, fun _ _ ↦ zero_mem_flat_locus _ _, fun _ _ ↦ by simp [FlatLocus]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ ↦ ⟨a • x', smul_box_eq_zero_of_box_eq_zero e a, fun q hq ↦ (hk q hq).smul a,
      fun q hq ↦ (hk' q hq).smul a, fun z hz ↦ (hp z hz).flat_locus_smul_directions a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ ↦
      let ⟨o, p⟩ := box_opposite_pairs_in_common_flat f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, fun q hq ↦ FlatLocus.box (h.opposite_pairs q hq) (hk q hq) (hl q hq), fun q hq ↦ FlatLocus.box (h.opposite_pairs q hq) (hk' q hq) (hl' q hq), fun z hz ↦ p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz ↦ oppositeFamilyFlat.pairing_sum_le_pairing_box hx (oppositeFamilyFlat.pairCompatibility hy) (oppositeFamilyFlat.pairCompatibility hz)⟩
/-- The zero set of pairing with a jointly compatible element is a cone inside the associated flat. -/
theorem is_cone_flat_pairing_eq_zero (hz : IsParallelCompatible S z) : DigitFiltrations.IsBoxCone {x | x ∈ oppositeFamilyFlat S ∧ conePairing z x = 0} :=
  ⟨⟨h.is_flat_cone_of_opposite_family.zero, cone_pairing_zero_right z⟩,
    fun a x ⟨hx, e⟩ ↦ ⟨h.is_flat_cone_of_opposite_family.smul a x hx, by simp [cone_pairing_smul_right, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ ↦ ⟨h.is_flat_cone_of_opposite_family.box x hx y hy, by
      simp [oppositeFamilyFlat.pairing_sum_le_pairing_box hx (oppositeFamilyFlat.pairCompatibility hy) hz, e, f]⟩⟩
end RelationProjectionData

end Shukta.MetricCone
end
open Filter Topology MeasureTheory
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

-- @[keep_shukta_api]
class FilteredSubspaceSystem.IsDense {K : Type} [Field K] (W : FilteredSubspaceSystem K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι = Set.univ
  has_nontrivial_field_element : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace DigitFiltrations
variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type}

theorem action_commutes_with_weight_smul : ∀ (g : DigitRenamingGroup) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.filtration_action_nnreal_smul
instance instSMulCommClassSubtypePermConfigSpaceRichIndexMemSubgroupDigitRenamingGroupNNRealFM : SMulCommClass DigitRenamingGroup ℝ≥0 W.M.F := ⟨action_commutes_with_weight_smul W⟩

/-- This realizes the unit filtration of the kernel partition of a random variable. -/
def kernelPartitionFiltration (Z : DigitSampleSpace → Γ) := W.F (IndexedPartitionFiltration.F (Setoid.ker Z))
/-- This realizes the complement filtration associated with a finite set of digit coordinates. -/
def digitSupportComplement I := W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)
def DigitBlock.top (B : DigitBlock) := W.F (IndexedPartitionFiltration.F B.quadraticEnergyBound)
def DigitBlock.negateInput (B : DigitBlock) := B.g • digitSupportComplement W B.I
/-- This set contains generating subspaces coming from finite supports disjoint from the specified coordinates. -/
def generatorsAwayFrom I :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I'}
/-- The subspace belongs to the closed system generated by subspaces supported away from the specified coordinates. -/
def IsGeneratedAwaySubspace (I : Finset RichIndex) {ι} [Fintype ι] S :=
  S ∈ W.M.generatedSubspaceClosure (generatorsAwayFrom W I) ι
/-- Each step belongs to the closed generated subspace system formed from generators supported away from the specified coordinates. -/
def IsGeneratedAwayFiltration (I : Finset RichIndex) (y : W.M.F) := ∀ t, IsGeneratedAwaySubspace W I (y.step t)
-- @[keep_shukta_api]
def DigitBlock.IsOffDivisor (B : DigitBlock) (y : W.M.F) := IsGeneratedAwayFiltration W B.I (B.g⁻¹ • y)
/-- All even moments are integrable and bounded by the corresponding centered Gaussian moments at the filtration's squared norm. -/
def HasGaussianEvenMomentBounds {L : Type} [NormalizedCompleteValuedLattice L] (x : ValuedFiltration L) :=
  ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ (2 * k)) x.slopeMeasure ∧
  ∫ t, t ^ (2 * k) ∂x.slopeMeasure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm x ^ (2 * k)

end DigitFiltrations
end Shukta
end
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space DigitFiltrations
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ τ : Type}

namespace MetricCone.IsFlatSubcone
variable {𝒦 : Set X} (h : IsFlatSubcone 𝒦)
include h
/-- Two finite convolutions in a flat coincide when their pairing sums agree against every element of that flat. -/
theorem flat_convolution_eq_of_pairing_sums {s} {t} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (statusFlagWeight : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, conePairing z (u i) = ∑ i ∈ t, conePairing z (v i)) :
    finsetBoxFold s u = finsetBoxFold t v :=
  h.ext (h.finset_box_fold_mem_cone hu) (h.finset_box_fold_mem_cone statusFlagWeight) fun z hz ↦ by
    rw [h.pairing_finset_box_fold hz hu, h.pairing_finset_box_fold hz statusFlagWeight, e z hz]
open Finset in
theorem flat_convolution_sums_comm {s} {t} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (finsetBoxFold s fun i ↦ finsetBoxFold t fun k ↦ u i k) = finsetBoxFold t fun k ↦ finsetBoxFold s fun i ↦ u i k := by
  refine h.flat_convolution_eq_of_pairing_sums (fun i hi ↦ h.finset_box_fold_mem_cone (hu i hi))
    (fun k hk ↦ h.finset_box_fold_mem_cone fun i hi ↦ hu i hi k hk) fun z hz ↦ ?_
  rw [sum_congr rfl fun i hi ↦ h.pairing_finset_box_fold hz (hu i hi),
    sum_congr rfl fun k hk ↦ h.pairing_finset_box_fold hz fun i hi ↦ hu i hi k hk, sum_comm]
open Finset in
theorem flat_convolution_disjoint_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : finsetBoxFold (s ∪ t) u = finsetBoxFold s u ⊞₂ finsetBoxFold t u := by
  have hs := h.finset_box_fold_mem_cone fun i hi ↦ hu i (mem_union_left t hi)
  have ht := h.finset_box_fold_mem_cone fun i hi ↦ hu i (mem_union_right s hi)
  refine h.ext (h.finset_box_fold_mem_cone hu) (h.box _ hs _ ht) fun z hz ↦ ?_
  rw [h.add _ hs _ ht z hz, h.pairing_finset_box_fold hz hu, h.pairing_finset_box_fold hz, h.pairing_finset_box_fold hz, sum_union hd]
  all_goals intro i hi; simp_all
theorem finset_box_map_embedding (f : τ ↪ σ) {t} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    finsetBoxFold (t.map f) u = finsetBoxFold t fun i ↦ u (f i) :=
  h.flat_convolution_eq_of_pairing_sums (by simpa using hu) hu fun _ _ ↦ Finset.sum_map t f _
open Finset in
/-- Pairing two finite convolutions in a common flat gives the double sum of the individual pairings. -/
theorem flat_pairing_convolution_sums {s} {t} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (statusFlagWeight : ∀ i ∈ t, v i ∈ 𝒦) : conePairing (finsetBoxFold s u) (finsetBoxFold t v) = ∑ i ∈ s, ∑ k ∈ t, conePairing (u i) (v k) := by
  rw [h.pairing_finset_box_fold (h.finset_box_fold_mem_cone hu) statusFlagWeight, sum_comm]
  exact sum_congr rfl fun k hk ↦ by rw [cone_pairing_comm, h.pairing_finset_box_fold (statusFlagWeight k hk) hu]; simp [cone_pairing_comm]
end MetricCone.IsFlatSubcone

namespace DigitFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
theorem finset_box_const_eq_card_smul (s : Finset σ) (x : M.F) : (finsetBoxFold s fun _ ↦ x) = (s.card : ℝ≥0) • x := by
  rw [finsetBoxFold, ← Finset.length_toList]
  induction s.toList with
  | nil => simp [zero_smul_cone_point]
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, List.length_cons, Nat.cast_succ, ← smul_box_smul_same, one_smul, cone_box_comm]

theorem fin_two_filtration_convolution (u : Fin 2 → M.F) : finsetBoxFold Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    finset_box_fold_insert_of_mem_cone (two_generator_cone_is_additive (u 0) (u 1)) (by decide),
    finset_box_fold_singleton]
  exact Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨1, 0, by simp⟩, fun _ ↦ ⟨0, 1, by simp⟩⟩
end DigitFiltrations

end Shukta
end

namespace Shukta.PrimeLocalFiltrationGeometry

export Shukta.DigitFiltrations (DigitSampleSpace digitProductMeasure Loc uniformEventProb IsLocallyUniform Indep renameDigits)
-- @[keep_shukta_api]
abbrev finiteRenamingGroup := Shukta.finiteRenamingGroup RichIndex

-- @[keep_shukta_api]
structure ShiftScaleData where
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  J : ℕ → ℝ
  shift_scale_tendsto_atTop : Tendsto J atTop atTop
  n : ℕ

-- @[keep_shukta_api]
/-- A sequence of integer-valued variables on the digit probability space. -/
abbrev IntegerRandomSequence := ℕ → DigitSampleSpace → ℤ
-- @[keep_shukta_api]
/-- A sequence of finite coordinate renamings acting pointwise on integer random variable sequences. -/
abbrev RenamingSequence := ℕ → finiteRenamingGroup
-- @[keep_shukta_api]
/-- An integer coefficient at each natural-number index for pointwise operations on random variable sequences. -/
abbrev IntegerCoefficientSequence := ℕ → ℤ

@[simp] theorem coeff_smul_random_sequence_apply (u : IntegerCoefficientSequence) (Z : IntegerRandomSequence) i ω : (u • Z) i ω = u i * Z i ω := rfl
instance instFactPrimeOfNatPrimes (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.2⟩
instance instNeZeroNatPrimesPow (P : Nat.Primes) n : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩

-- @[keep_shukta_api]
inductive LiftedFiltration
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)

/-- A cone with a renaming action and local CAT(0) spaces. -/
structure ModularShiftCone (R : ShiftScaleData) where
  X : Type
  [cone : BoxPairingCone X]
  [act : MulAction RenamingSequence X]
  B : LiftedFiltration → Type
  [localMetricSpace : ∀ 𝔭, MetricSpace (B 𝔭)]
  [localCompleteCAT0Space : ∀ 𝔭, CompleteCAT0Space (B 𝔭)]
  [localRenamingAction : ∀ 𝔭, MulAction RenamingSequence (B 𝔭)]
  [local_renaming_isometric : ∀ 𝔭, IsIsometricSMul RenamingSequence (B 𝔭)]

open ModularShiftCone in
attribute [instance] cone act localMetricSpace localCompleteCAT0Space localRenamingAction local_renaming_isometric

namespace TranslationPairingCone

/-- Finite index types for variables and groups. -/
structure GroupwiseUniformShiftData (R : ShiftScaleData) where
  σ : Type
  [variableIndexFintype : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [groupIndexDecidableEq : DecidableEq ι]

open GroupwiseUniformShiftData in
attribute [instance] variableIndexFintype fι groupIndexDecidableEq

end TranslationPairingCone

end Shukta.PrimeLocalFiltrationGeometry
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
namespace ProjectivePlaneEnergy
/-- Evaluates the support of a shifted projective line in the chosen cell at the designated level. -/
def specializedLineFiltration (X : ProjectiveDigitRealization a) (j : ℕ) c v :=
  (primeFieldFiltrationSupport fun s ↦ X.F (shiftedLineRepresentative v s)).gradedJetEvaluation j (0 : K) c
-- @[keep_shukta_api]
structure HasApproximateProjectivePair (X : ProjectiveDigitRealization a) (j : ℕ) (c : IntegralOppositePair M) (η : ℝ) : Prop where
  inv : ∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z = c.z ∧ a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z' = c.z'
  pairwise_split : ∀ x, X.IsParallelToDigitBasis 0 x → ValuedFiltration.IsSplitAlongFiltration c.z c.z' x
  tendsto_of_approximation : dist (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  opposite_approx_dist_le : dist (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem prime_grid_cell_congr_opposite_pair {n n' m m' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (h' : ValuedFiltration.IsOppositeFiltration m m') (e : n = m)
    (e' : n' = m') (j θ ϱ) : primePowerGridCell p h j θ ϱ = primePowerGridCell p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
/-- Prime-power grid approximation gives an equivariant approximate pair with the stated truncation and rounding error. -/
theorem has_approx_projective_pair_prime_grid (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a) j {θ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (ϱ : ℕ) : HasApproximateProjectivePair X j (primePowerGridCell p X.opposite_pairs j θ ϱ) (dist (X.f 0) ((X.f 0).truncateRange ϱ) + 2 / p ^ j) := by
  have hQ : (IsAdmissibleReindexing.frobeniusAction K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  have hd := dist_rescaled_prime_grid_le (p := p) X.opposite_pairs j θ ϱ hM hθ
  refine ⟨fun g ↦ ?_, fun x ↦ compatible_with_prime_grid_of_pair X.opposite_pairs j θ ϱ, hQ ▸ hd.1, hQ ▸ hd.2⟩
  have h' := (opposite_map_filtration (a.hom (reindexFinitaryAutomorphism p succIndexEmbedding g)) (a.subspaceRank _ Unit)).2 X.opposite_pairs
  have hc := prime_power_grid_cell_hom (p := p) X.opposite_pairs j θ ϱ _ _ h'
  rw [prime_grid_cell_congr_opposite_pair h' X.opposite_pairs (shifted_action_preserves_first_basis X g) (shifted_action_preserves_first_dual X g)] at hc
  exact hc.imp Eq.symm Eq.symm
variable (X : ProjectiveDigitRealization a) (j : ℕ) (c : IntegralOppositePair M)
theorem specialized_line_smul_eq_of_ne_zero {r : ZMod p} (hr : r ≠ 0) v : specializedLineFiltration X j c (r • v) = specializedLineFiltration X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_gl_projective_scaling hr
  unfold specializedLineFiltration
  rw [funext (shifted_line_filtration_smul_eq_gl X hr h₁ h₂ v), ← prime_point_zero (K := K) (p := p),
    specialize_prime_field_support_gl (fun s ↦ X.F (shiftedLineRepresentative v s)), h₂, mul_zero]
theorem norm_specialized_line_eq_vector_line : radialNorm (specializedLineFiltration X j c (e p 0)) = radialNorm X.vectorLineSection := by
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard, norm_specialized_prime_field_support]; rfl
theorem mean_specialized_line_eq_zero : (specializedLineFiltration X j c (e p 0)).slopeMoment = 0 := by
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard, ValuedFiltration.slopeMoment,
    law_specialized_prime_field_support, ← ValuedFiltration.slopeMoment, mean_prime_field_section_eq_sum]
  simp [X.realization_mean_zero_and_norm, projective_vector_ne_zero]
theorem truncation_dist_specialized_line_eq (A : ℝ≥0) : dist (specializedLineFiltration X j c (e p 0)) ((specializedLineFiltration X j c (e p 0)).truncateRange A) =
    dist X.vectorLineSection (X.vectorLineSection.truncateRange A) := by
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard]
  exact SplitFiltrationApproximation.dist_truncate_eq_of_same_rank_profile
    (law_specialized_prime_field_support ..) A
open RankedSubspaceSystem in
theorem grid_specialized_line_hom θ ϱ (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) {n n' : N.F}
    (hn : ValuedFiltration.IsOppositeFiltration n n')
    (hk : ∀ x, ValuedFiltration.IsSplitAlongFiltration n n' (mapFiltration φ hφ x)) : ∑ s, conePairing (mapFiltration φ hφ (X.F (projectiveDigitVector s))) n ≤
      conePairing (mapFiltration φ hφ (specializedLineFiltration X j (primePowerGridCell p X.opposite_pairs j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := cell_retraction_map_compatible (primePowerGridCell p X.opposite_pairs j θ ϱ) φ hφ
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard, specialized_prime_field_support_hom _ j _ _ φ hφ c' hz hz']
  exact sum_inner_le_specialized_support_inner _ j _ (mutual_filtration_parallelism c'.opposite_pairs hn (hz ▸ hk _) (hz' ▸ hk _)).1
namespace HasApproximateProjectivePair
variable {X j c} {η : ℝ} (h : HasApproximateProjectivePair X j c η)
include h
theorem specialized_line_equivariant (g : finitaryDigitAutomorphisms p) {v} (statusFlagWeight : v ≠ 0) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (specializedLineFiltration X j c v) = specializedLineFiltration X j c (g.1 v) := by
  unfold specializedLineFiltration SubspaceSystemAction.actOnFiltration2
  rw [specialized_prime_field_support_hom _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← act_shifted_line_representative]
  exact X.vector_equivariant _ _ (shifted_line_representative_ne_zero statusFlagWeight s)
theorem sum_pairing_le_pairing {Z : M.F} (integerNodeProjectiveConv : X.IsParallelToDigitBasis 0 Z) :
    ∑ s, conePairing (X.F (projectiveDigitVector s)) Z ≤ conePairing (specializedLineFiltration X j c (e p 0)) Z := by
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard]; exact sum_inner_le_specialized_support_inner _ j _ (h.pairwise_split Z integerNodeProjectiveConv)
/-- The specialized line filtration has the stated pairing with the distinguished direction and is compatible with its opposite pair. -/
theorem line_pairing_direction_and_compat : conePairing (specializedLineFiltration X j c (e p 0)) X.V = (p + 1) * radialNorm (X.f 0) ^ 2 ∧
    FlatLocus X.V X.V' (specializedLineFiltration X j c (e p 0)) := by
  have hk := specialized_support_pairing_common j (0 : K) X.plane_filtrations_are_opposite
    (line_vector_direction_compatible X) (h.pairwise_split _ (first_basis_direction_compatible X)) (h.pairwise_split _ (first_basis_opposite_direction_compat X))
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard]
  exact ⟨by simp only [hk.1, line_vector_inner_direction_eq_norm_sq, sum_const_prime_field_projective_line], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
/-- The pairing defect against the first opposite pair is bounded by twice the approximation tolerance times the test norm. -/
theorem pairing_defect_le_of_cell_compatible {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) :
    integratedDegreeDefect (X.f 0) (X.h 0) y ≤ 2 * η * radialNorm y := by
  have bound {u v} (hd : dist u v ≤ η) :=
    (cone_pairing_sub_le_norm_mul_dist y u v).trans (mul_le_mul_of_nonneg_left hd (radial_norm_nonneg y))
  have h1 := bound h.tendsto_of_approximation
  have h2 := bound h.opposite_approx_dist_le
  rw [cone_pairing_smul_right] at h1 h2
  unfold integratedDegreeDefect
  linear_combination h1 + h2 - ↑(((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹) *
    (c.opposite_pairs.is_split_along_iff_pairing_sum_zero y).1 hy
omit [Infinite K] [Algebra (ZMod p) K] in
theorem entropyProfile_nonneg : 0 ≤ η := dist_nonneg.trans h.tendsto_of_approximation
theorem pairCompatibility (i : ℕ) (hi : i ≤ 2) :
    integratedDegreeDefect (X.f i) (X.h i) (specializedLineFiltration X j c (e p 0)) ≤ 2 * η * radialNorm X.vectorLineSection := by
  have hd := h.pairing_defect_le_of_cell_compatible
    (CompletedFamilyFiltration.cell_specialization_compatible (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) j (0 : K) c)
  rw [← norm_specialized_line_eq_vector_line X j c, specializedLineFiltration, shifted_line_first_basis_eq_standard]
  interval_cases i
  · exact hd
  · have hv := h.line_pairing_direction_and_compat.2
    rw [specializedLineFiltration, shifted_line_first_basis_eq_standard] at hv
    unfold integratedDegreeDefect at hd ⊢
    rw [second_basis_eq_first_dual_box_direction X, second_dual_eq_first_box_opp_direction X,
      FlatLocus.pairing_sum_le_pairing_box X.plane_filtrations_are_opposite (first_dual_compatible_direction_pair X) hv,
      FlatLocus.pairing_sum_le_pairing_box X.plane_filtrations_are_opposite.symm (first_vector_compatible_direction_pair X).symm hv.symm]
    unfold FlatLocus at hv
    linarith
  · have hn : ValuedFiltration.IsOppositeFiltration (X.f 2) (X.h 2) := X.reversed_directions_are_opposite (coordinate_covector_is_finite 2) (by simp)
    have hk := specialized_support_pairing_common (z := fun s ↦ X.F (projectiveDigitVector s)) j (0 : K) hn
      (fun s ↦ (hn.is_split_along_iff_pairing_sum_zero _).2 (by rw [line_vector_inner_second_basis_zero, line_vector_inner_second_dual_zero, add_zero]))
      (h.pairwise_split _ (first_basis_vector_compatible X 2)) (h.pairwise_split _ (first_basis_dual_compatible X 2))
    rw [integratedDegreeDefect, hk.2.2, neg_zero]
    exact mul_nonneg (mul_nonneg zero_le_two h.entropyProfile_nonneg) (radial_norm_nonneg _)
/-- The error in the sum of the first two basis pairings is bounded by twice the approximation tolerance times the line section norm. -/
theorem abs_basis_pairing_sum_sub_le :
    |conePairing (specializedLineFiltration X j c (e p 0)) (X.f 0) + conePairing (specializedLineFiltration X j c (e p 0)) (X.f 1) -
      (p + 1) * radialNorm (X.f 0) ^ 2| ≤ 2 * η * radialNorm X.vectorLineSection := by
  rw [second_basis_eq_first_dual_box_direction X,
    FlatLocus.pairing_sum_le_pairing_box X.plane_filtrations_are_opposite (first_dual_compatible_direction_pair X) h.line_pairing_direction_and_compat.2,
    h.line_pairing_direction_and_compat.1, ← add_assoc, add_sub_cancel_right,
    abs_of_nonpos (X.opposite_pairs.pairing_opposite_add_nonpos _)]
  exact h.pairCompatibility 0 zero_le_two
end HasApproximateProjectivePair
open CompletedFamilyFiltration in
variable {X j c} in
/-- Bounds the energy of the comparison object by the reference energy, a first-order pairing term, and the stated quadratic error. -/
theorem HasApproximateProjectivePair.quadraticEnergyBound {η : ℝ} (h : HasApproximateProjectivePair X j c η) {Y : ProjectiveDigitRealization a} (hY : X.IsParallelToDigitBasis 0 (Y.f 0)) :
    Y.thetaSeries ≤ X.thetaSeries + 2 * (p + 1) * conePairing (specializedLineFiltration X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * radialNorm X.vectorLineSection := by
  classical
  have env := ((prime_field_support_is_objective_support fun s ↦ X.F (projectiveDigitVector s)).objective_support_variation_bound
    (prime_field_support_is_objective_support fun s ↦ Y.F (projectiveDigitVector s))).2
  set A := primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)
  have move (Z : ProjectiveDigitRealization a) s :
      asymptoticJetPairing (primePointEmbedding p s) (Z.F (projectiveDigitVector s)) A =
        asymptoticJetPairing (0 : K) (Z.f 0) A ∧
      dist (X.F (projectiveDigitVector s)) (Z.F (projectiveDigitVector s)) = dist (X.f 0) (Z.f 0) := by
    obtain ⟨g, γ, rfl, ht⟩ := exists_renaming_weightedCopies_move (a := a) s
    refine ⟨?_, by rw [← ht, ← ht, standard_line_zero_eq_basis, a.dist_group_act_eq]⟩
    rw [← ht, standard_line_zero_eq_basis, prime_field_point_map_gl_smul, ← (gl_action_filtration_invariants _ A ..).2.2, ← prime_field_support_gl]
    simp only [← ht, SubspaceSystemAction.actOnFiltration2, prime_field_support_hom, slope_pairing_map_eq, prime_point_zero]
    rfl
  have hd := FlatLocus.dist_box_le_sum_dist X.opposite_pairs.symm
    (X.opposite_pairs.symm.is_split_along_iff_flat_locus.1 hY.symm)
    (mem_flat_locus_of_box_eq_zero X.opposite_pairs).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.opposite_pairs, dist_comm (Y.f 0), ← radialNorm] at hd
  simp only [divisorDegree, sum_prime_field_image_eq, extend_prime_field_tests_apply, move, ← hd, sum_const_prime_field_projective_line, norm_prime_field_support_eq_section] at env
  have g₁ := pairing_sub_le_cell_specialization A j (0 : K) c (Y.f 0)
  rw [cell_retract_compatible_eq_self c (h.pairwise_split _ hY), cone_pairing_comm] at g₁
  have g₂ := (slope_pairing_sub_le_dist_mul_norm A (0 : K) _ _).trans (mul_le_mul_of_nonneg_right h.tendsto_of_approximation (radial_norm_nonneg _))
  have g₃ := (cone_pairing_sub_le_norm_mul_dist (specializedLineFiltration X j c (e p 0))
    _ (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((dist_box_le_sum_dist (Y.f 0) ..).trans (by simpa using h.opposite_approx_dist_le))
      (radial_norm_nonneg _))
  rw [norm_specialized_line_eq_vector_line, norm_prime_field_support_eq_section, specializedLineFiltration, shifted_line_first_basis_eq_standard] at *
  unfold thetaSeries vectorLineSection primeFieldSectionNorm at *
  linear_combination env + 2 * (p + 1) * (g₁ + g₂ + g₃)
end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
end
end
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
namespace TernaryPolynomial
open PolynomialFiltrations MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem ternary_exponent_sum_eq_degree (m : TernaryDegreeIndices n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : TernaryDegreeIndices n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ ↦ Finset.mem_univ _⟩⟩

/-- Expresses the homogeneous exponent tuple as a finitely supported function. -/
def exponentFinsupp (m : TernaryDegreeIndices n) := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem exponent_finsupp_apply (m : TernaryDegreeIndices n) i : exponentFinsupp m i = m.1 i := rfl

theorem exponent_finsupp_injective : Function.Injective (exponentFinsupp : TernaryDegreeIndices n → _) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

theorem sum_permuted_exponents_eq_degree (σ : Equiv.Perm (Fin 3)) (m : TernaryDegreeIndices n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (ternary_exponent_sum_eq_degree m)

theorem homogeneous_eq_sum_coordinate_monomials {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : TernaryDegreeIndices n, monomial (exponentFinsupp m) (f.coeff (exponentFinsupp m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · rw [← show exponentFinsupp (mk d (by simpa [Finsupp.degree_eq_sum] using hd)) = d by ext; rfl]
    simp [exponent_finsupp_injective.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ ↦ if_neg fun hm ↦ hd (by rw [← hm]; simp [Finsupp.degree_eq_sum, ternary_exponent_sum_eq_degree])).symm

def windowLogLinearForm (l : Fin 3 → K) := ∑ i, C (l i) * X i
def localFiltrationBoxDefect (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :=
  ∏ r, windowLogLinearForm (g r) ^ a r

theorem linear_form_isHomogeneous_one (l : Fin 3 → K) : (windowLogLinearForm l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _

theorem prod_row_forms_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : TernaryDegreeIndices n) :
    (localFiltrationBoxDefect g m.1).IsHomogeneous n := by
  simpa [ternary_exponent_sum_eq_degree, localFiltrationBoxDefect] using IsHomogeneous.prod Finset.univ (fun r ↦ windowLogLinearForm (g r) ^ m.1 r) _
    fun r _ ↦ (linear_form_isHomogeneous_one (g r)).pow (m.1 r)

private theorem monomial_eq_C_mul_prod_X_pow (k : TernaryDegreeIndices n) c :
    monomial (exponentFinsupp k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

theorem ternary_sym_power_one : ternarySymPowerMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [ternarySymPowerMatrix, Matrix.one_apply, coeff_prod_X_pow, Finsupp.ext_iff,
    Finsupp.indicator_apply, Subtype.ext_iff, funext_iff]

open Finset in
theorem aeval_row_form_eq_mul_row_form (g γ : Matrix (Fin 3) (Fin 3) K) r :
    aeval (fun i ↦ windowLogLinearForm (γ i)) (windowLogLinearForm (g r)) = windowLogLinearForm ((g * γ) r) := by
  simp [windowLogLinearForm, Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem ternary_sym_power_mul (g γ : Matrix (Fin 3) (Fin 3) K) :
    ternarySymPowerMatrix (g * γ) n = ternarySymPowerMatrix γ n * ternarySymPowerMatrix g n := by
  ext m m'
  have hc : localFiltrationBoxDefect (g * γ) m'.1 = ∑ k : TernaryDegreeIndices n, C ((localFiltrationBoxDefect g m'.1).coeff (exponentFinsupp k)) * localFiltrationBoxDefect γ k.1 := by
    simpa only [map_sum, monomial_eq_C_mul_prod_X_pow, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_row_form_eq_mul_row_form, localFiltrationBoxDefect] using congrArg (aeval fun i ↦ windowLogLinearForm (γ i)) (homogeneous_eq_sum_coordinate_monomials (prod_row_forms_is_homogeneous g m'))
  change (localFiltrationBoxDefect (g * γ) m'.1).coeff (exponentFinsupp m) = _
  rw [hc, coeff_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (coeff_C_mul ..).trans (mul_comm ..)

def up (i : Fin 3) (m : TernaryDegreeIndices n) : TernaryDegreeIndices (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, ternary_exponent_sum_eq_degree])

theorem up_exponent_apply i (m : TernaryDegreeIndices n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem exists_up_eq_of_exponent_ne_zero {i} {m : TernaryDegreeIndices (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k ↦ by
    by_cases k = i <;> simp_all [Pi.single_apply, Nat.one_le_iff_ne_zero]
  exact ⟨mk _ (by simp [Finset.sum_tsub_distrib _ fun k _ ↦ hle k, ternary_exponent_sum_eq_degree]), Subtype.ext (funext fun k ↦ Nat.sub_add_cancel (hle k))⟩

variable {W : Type} [AddCommGroup W] [Module K W]

/-- Restricts the matrix action to a lower degree via exponent increment when the corresponding zero exponent inputs vanish. -/
theorem action_comp_up_of_row_singleton {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : TernaryDegreeIndices (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    generated_subspace_action W (ternarySymPowerMatrix g (n + 1)) y ∘ up i = generated_subspace_action W (ternarySymPowerMatrix g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, generated_subspace_action_apply]
  refine (Fintype.sum_of_injective (up r) (fun _ _ e ↦ Subtype.ext (add_right_cancel (congrArg Subtype.val e))) _ _ (fun x hx ↦ ?_) fun x ↦ ?_).symm
  · simp [hy x (of_not_not fun h0 ↦ hx (exists_up_eq_of_exponent_ne_zero h0))]
  · have hcol : localFiltrationBoxDefect g (up r x).1 = localFiltrationBoxDefect g x.1 * X i := by
      simp only [localFiltrationBoxDefect, up_exponent_apply, pow_add, Finset.prod_mul_distrib]
      simp [windowLogLinearForm, h, Pi.single_apply, pow_ite]
    change _ = (localFiltrationBoxDefect g (up r x).1).coeff (exponentFinsupp (up i m)) • _
    rw [hcol, show exponentFinsupp (up i m) = exponentFinsupp m + Finsupp.single i 1 by ext; simp [up_exponent_apply, Finsupp.single_apply, eq_comm], coeff_mul_X]
    rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : TernaryDegreeIndices n :=
  mk (fun i ↦ ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_exponent_first : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_exponent_third : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem exponent_eq_of_first_third_eq (σ : Equiv.Perm (Fin 3)) {m m' : TernaryDegreeIndices n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  ext k
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> simp <;> linarith [sum_permuted_exponents_eq_degree σ m, sum_permuted_exponents_eq_degree σ m']

theorem exists_measure_of_slice_difference (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : TernaryDegreeIndices n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have := sum_permuted_exponents_eq_degree σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, exponent_eq_of_first_third_eq σ (slice_exponent_first ..) (by rw [slice_exponent_third, h])⟩

open Polynomial in
/-- Sets the middle variable to one in the chosen coordinate order and sends the other two variables to the nested polynomial generators. -/
def dehomogenizeToBivariate (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  aeval fun i ↦ ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem dehomogenize_exponent_monomial (τ : Equiv.Perm (Fin 3)) (k : TernaryDegreeIndices n) (c : K) :
    dehomogenizeToBivariate K τ (monomial (exponentFinsupp k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [monomial_eq_C_mul_prod_X_pow, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [dehomogenizeToBivariate, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

/-- Recovers a homogeneous polynomial coefficient by extracting the corresponding two coefficients after dehomogenization. -/
theorem dehomogenize_coeff_coeff_eq (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : TernaryDegreeIndices n) : ((dehomogenizeToBivariate K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (exponentFinsupp m) := by
  nth_rw 1 [homogeneous_eq_sum_coordinate_monomials hf]
  simp only [map_sum, dehomogenize_exponent_monomial, Polynomial.finsetSum_coeff]
  rw [Fintype.sum_eq_single m]
  · simp
  · intro k hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 ↦ absurd (exponent_eq_of_first_third_eq τ h0 h2) hk

/-- States that permuting rows and columns puts a three by three matrix in block form with the given two by two block and final entry one. -/
def IsPermutedBlockMatrix (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

/-- Dehomogenizes the row form product for a permuted block matrix to a monomial with a two variable row polynomial coefficient. -/
theorem IsPermutedBlockMatrix.dehomogenize_prod_row_forms (hg : IsPermutedBlockMatrix g σ τ h) (a : Fin 3 → ℕ) : dehomogenizeToBivariate K τ (localFiltrationBoxDefect g a) =
    Polynomial.monomial (a (σ 2)) (rowLinearPolynomial h 0 ^ a (σ 0) * rowLinearPolynomial h 1 ^ a (σ 1)) := by
  have e (j k) : g (σ j) (τ k) = _ := congrFun (congrFun hg j) k
  have hl (j) : dehomogenizeToBivariate K τ (windowLogLinearForm (g (σ j))) =
      ![Polynomial.C (rowLinearPolynomial h 0), Polynomial.C (rowLinearPolynomial h 1), Polynomial.X] j := by
    rw [windowLogLinearForm, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, dehomogenizeToBivariate, rowLinearPolynomial, Polynomial.algebraMap_apply]
  rw [localFiltrationBoxDefect, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [hl, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- For a permuted block matrix, restricting the three variable action to a slice gives the two variable action of its block. -/
theorem IsPermutedBlockMatrix.sym_power_action_comp_slice (hg : IsPermutedBlockMatrix g σ τ h) {d : ℕ} (hd : d ≤ n) (y : TernaryDegreeIndices n → W) :
    generated_subspace_action W (ternarySymPowerMatrix g n) y ∘ slice τ hd = generated_subspace_action W (homogeneousSubstitutionMatrix h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have hT (m' : TernaryDegreeIndices n) : ternarySymPowerMatrix g n (slice τ hd r) m' =
      ((dehomogenizeToBivariate K τ (localFiltrationBoxDefect g m'.1)).coeff (n - d)).coeff r := by
    simpa only [slice_exponent_third, slice_exponent_first] using!
      (dehomogenize_coeff_coeff_eq τ (prod_row_forms_is_homogeneous g m') (slice τ hd r)).symm
  simp only [Function.comp_apply, generated_subspace_action_apply, hT, hg.dehomogenize_prod_row_forms, Polynomial.coeff_monomial]
  refine (Fintype.sum_of_injective (slice σ hd) (fun i j e ↦ Fin.ext (by rw [← slice_exponent_first σ hd i, e, slice_exponent_first])) _ _
    (fun x hx ↦ ?_) fun x ↦ ?_).symm
  · simp [if_neg fun h2 ↦ hx (exists_measure_of_slice_difference σ hd h2)]
  · simp [slice_exponent_first, slice_exponent_third, homogeneousSubstitutionMatrix, slice, mk]

end TernaryPolynomial
open Polynomial
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open Finset in
/-- The triangular sum of step deficits is the cutoff length times the total rank deficit minus its first moment. -/
theorem sum_step_deficit_triangle_eq {x : M.F} {c} (h : IsBoundedIntegralFiltration x c) {q} (hq : 2 * c ≤ q) :
    ∑ d ∈ range q, ∑ j ∈ range (d + 1), (M.totalValuation - subspaceRank (x.step (c - j))) =
      q * totalRankDeficit x c - weightedRankDeficit x c := by
  simp_rw [PolynomialBundleEstimates.sum_range_sum_range_succ_eq_weighted, mul_sub, sum_sub_distrib, ← sum_mul, FiltrationRankBounds.sum_range_descending_eq_triangular,
    FiltrationRankBounds.weighted_sum_step_ranks_eq_moments h hq, totalRankDeficit, weightedRankDeficit]
  ring

variable {n : ℕ}

/-- Multivariate polynomials over the field in three indexed variables. -/
abbrev TernaryPolynomial K [Field K] : Type := MvPolynomial (Fin 3) K
/-- Collects the coefficients at the selected total degree of an indexed family of ternary polynomials. -/
def homogeneousCoefficientMatrix {ι : Type} (f : ι → TernaryPolynomial K) n : Matrix (TernaryDegreeIndices n) ι K := fun m j ↦
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem ternary_exponent_sum_eq_degree (m : TernaryDegreeIndices n) : m.1 0 + m.1 1 + m.1 2 = n := TernaryPolynomial.sum_permuted_exponents_eq_degree 1 m

open Finset in
theorem sum_ternary_indices_eq_triangle (f : ℕ → ℝ) n :
    ∑ m : TernaryDegreeIndices n, f (m.1 0) = ∑ d ∈ range (n + 1), ∑ j ∈ range (d + 1), f j := by
  rw [sum_sigma']
  refine sum_bij' (fun m _ ↦ ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx ↦ ⟨![x.2, x.1 - x.2, n - x.1], by simp [Fin.sum_univ_three] at hx ⊢; omega⟩)
    (fun m _ ↦ ?_) (by simp) (fun m _ ↦ ?_) (fun x hx ↦ ?_) fun _ _ ↦ rfl
  · have := ternary_exponent_sum_eq_degree m
    simp
    omega
  · have := ternary_exponent_sum_eq_degree m
    ext k
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

open Finset in
/-- The codimension of the ternary filtered subspace is its total rank deficit times the degree plus one, minus the weighted deficit. -/
theorem codim_ternary_filtered_subspace {g} (hg : g.det ≠ 0) {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R)
    (hn : 2 * R ≤ n + 1) :
    subspaceRank (⊤ : M.Sub (TernaryDegreeIndices n)) - subspaceRank (ternaryFilteredSubspace g z R n) = (n + 1) * totalRankDeficit z R - weightedRankDeficit z R := by
  rw [ternaryFilteredSubspace, GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (GradedMatrixCalculus.pullback_bot_of_det_ne (Matrix.det_ne_zero_of_left_inverse (by rw [← TernaryPolynomial.ternary_sym_power_mul, g.mul_nonsing_inv hg.isUnit, TernaryPolynomial.ternary_sym_power_one]))), rank_coordinate_product_eq_sum, rank_top_eq_card_mul_system_rank, ← card_univ,
    ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib,
    sum_ternary_indices_eq_triangle (fun j ↦ M.totalValuation - subspaceRank (z.step (R - j))) n]
  exact_mod_cast sum_step_deficit_triangle_eq hz hn

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- Subtracts the rank of a subspace from the rank of the full indexed space. -/
def subspaceCodimension (A : M.Sub ι) := subspaceRank (⊤ : M.Sub ι) - subspaceRank A

theorem codim_comap_eq_map_top_defect (t : Matrix κ ι K) B :
    subspaceCodimension (M := M) (B.pullbackTensorValuation t) = subspaceCodimension B - subspaceCodimension (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  simp [rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank] at h
  unfold subspaceCodimension
  linarith

/-- A surjective block projection with the stated image inclusions bounds the target codimension defect by the source defect. -/
theorem codim_defect_le_of_projection {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (exists_output_row_eq_input : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    subspaceCodimension B' - subspaceCodimension (M := M) (B'.pullbackTensorValuation t') ≤ subspaceCodimension B - subspaceCodimension (M := M) (B.pullbackTensorValuation t) := by
  have h := M.rel_image_le_of_val_control J ⊤ (map t ⊤ ⊔ B)
  rw [exists_output_row_eq_input, subspace_map_sup] at h
  simp only [codim_comap_eq_map_top_defect, sub_sub_cancel]
  simpa [rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, subspaceCodimension, lattice_val_eq_subspace_rank] using ENNReal.toReal_mono (relative_rank_ne_top _ _) ((M.rel_le_rel_of_right_ge ⊤ (sup_le_sup ht hB)).trans h)

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

open Finset in
theorem codim_iInf_le_sum (A : J → M.Sub ι) : subspaceCodimension (M := M) (indexedSubspaceProduct A) = ∑ j, subspaceCodimension (A j) := by
  simp [subspaceCodimension, subspace_rank_product_eq_sum, rank_top_eq_card_mul_system_rank]
  ring
end Blocks

open Matrix Finset in
/-- The sum of projected intersection defects is bounded by the total defect when the projections admit mutually orthogonal sections. -/
theorem sum_block_defects_le_total_defect {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, subspaceCodimension (B x v) - subspaceCodimension (⨅ v, B x v)) ≤ ∑ l, subspaceCodimension (E l) - subspaceCodimension (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    of fun q p ↦ if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  have ht : map J' (map (reindexMatrix K Prod.fst) (⊤ : M.Sub ι)) ≤ map (reindexMatrix K fun q : (τ × V) × X ↦ (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    exact ⟨fun p ↦ generated_subspace_action M.W (J p.2) w p.1, trivial, by ext; simp [generated_subspace_action_apply, J', Fintype.sum_prod_type]⟩
  have hB' : (indexedSubspaceProduct E).map J' ≤ indexedSubspaceProduct fun x ↦ indexedSubspaceProduct (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_indexed_subspace_product.2 fun x ↦ mem_indexed_subspace_product.2 fun v ↦ by
      convert hB x v ⟨_, mem_indexed_subspace_product.1 hz _, rfl⟩ using 2
      simp [generated_subspace_action_apply, J', Fintype.sum_prod_type]
  have key := codim_defect_le_of_projection (by simpa using matrix_map_pow_of_right_inverse (show J' * of (fun p q ↦ if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0) = 1 by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp [J', mul_apply, Fintype.sum_prod_type]
    rw [← mul_apply, hS, one_apply]
    split_ifs <;> simp_all [one_apply, (hℓ _).eq_iff]) ⊤) ht hB'
  simp only [codim_iInf_le_sum] at key
  rw [sum_sub_distrib, ← codim_iInf_le_sum fun x ↦ ⨅ v, B x v]
  convert key using 3 <;> ext <;>
    simp [mem_indexed_subspace_product, GradedMatrixCalculus.mem_iInf_subspace_iff]


def jetFiber (H : Matrix (Fin 3) (Fin 3) K) : TernaryPolynomial K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r ↦ C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

open Matrix in
theorem jet_substitution_linear_form (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : jetFiber H (TernaryPolynomial.windowLogLinearForm l) =
    C (C (vecMul l H 2)) + X * C (C (vecMul l H 0) * X + C (vecMul l H 1)) := by
  simp [jetFiber, TernaryPolynomial.windowLogLinearForm, vecMul, dotProduct, Fin.sum_univ_three]
  ring

theorem jet_coeff_natDegree_le (H : Matrix (Fin 3) (Fin 3) K) (F : TernaryPolynomial K) (d : ℕ) :
    ((jetFiber H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  · simp [jetFiber, coeff_C, apply_ite]
  next p q hp hq => simpa using natDegree_add_le_of_degree_le (hp d) (hq d)
  next p i hp =>
    rw [map_mul, coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ natDegree_mul_le.trans ((add_le_add (hp _) ?_).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
    obtain ⟨_, _ | _ | e⟩ := x <;> simp [jetFiber, (natDegree_C_mul_le _ _).trans natDegree_X_le]

/-- Indexes coefficients by an outer degree below the cutoff and an inner exponent at most that degree. -/
abbrev TriangularJetIndices q := Σ d : Fin q, Fin (d + 1)
/-- Extracts triangular jet coefficients from each polynomial after substitution by the specified coordinate chart. -/
def triangularJetCoeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) q (f : ι → TernaryPolynomial K) : Matrix (TriangularJetIndices q) ι K := fun a j ↦
  ((jetFiber H (f j)).coeff a.1).coeff a.2
/-- The triangular jet coefficient matrix of the monomial basis of a fixed homogeneous degree. -/
def homogeneousJetMatrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (TriangularJetIndices q) (TernaryDegreeIndices n) K := triangularJetCoeffMatrix H q fun m ↦ ∏ r, MvPolynomial.X r ^ m.1 r

/-- Multiplying the homogeneous coefficient matrix by the jet matrix gives the jet coefficients of the polynomial family. -/
theorem homogeneous_jet_mul_coeff_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → TernaryPolynomial K}
    (hf : ∀ j, (f j).IsHomogeneous n) : homogeneousJetMatrix H q n * homogeneousCoefficientMatrix f n = triangularJetCoeffMatrix H q f := by
  ext a j
  rw [triangularJetCoeffMatrix, TernaryPolynomial.homogeneous_eq_sum_coordinate_monomials (hf j)]
  simp only [Matrix.mul_apply, homogeneousJetMatrix, triangularJetCoeffMatrix, homogeneousCoefficientMatrix, TernaryPolynomial.monomial_eq_C_mul_prod_X_pow, ← MvPolynomial.smul_eq_C_mul, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

def gradedChainComparison q (A : ∀ e, M.Sub (Fin e)) : M.Sub (TriangularJetIndices q) :=
  GradedMatrixCalculus.jetBlockProduct (fun d : Fin q ↦ d + 1) fun d ↦ A (d + 1)

open HasMatrixSplitGain in
/-- The jet image of the ternary filtered subspace lies in the product of binary filtered blocks under the stated row relation. -/
theorem map_filtered_subspace_le_jet_blocks {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (ternaryFilteredSubspace g z R n).map (homogeneousJetMatrix H q n) ≤ gradedChainComparison q (coordinateProductFamily g' fun j ↦ z.step (R - j)) := by
  rw [ternaryFilteredSubspace, subspace_map_map_eq_mul]
  let F := fun m : TernaryDegreeIndices n ↦ TernaryPolynomial.localFiltrationBoxDefect g m.1
  erw [homogeneous_jet_mul_coeff_matrix H q (f := F) (TernaryPolynomial.prod_row_forms_is_homogeneous g)]
  rintro _ ⟨x, hx, rfl⟩
  rw [show generated_subspace_action M.W (triangularJetCoeffMatrix H q F) x =
      ∑ m, fun a ↦ triangularJetCoeffMatrix H q F a m • x m by ext; simp [generated_subspace_action_apply]]
  refine Submodule.sum_mem _ fun m _ ↦ (GradedMatrixCalculus.mem_block_subspace_product_iff _).2 fun d ↦ ?_
  obtain ⟨f, hf, he⟩ : ∃ f : K[X], f.degree < (d + 1 - m.1 0 : ℕ) ∧
      (jetFiber H (F m)).coeff d = rowLinearPolynomial g' 0 ^ m.1 0 * f := by
    have h0 : jetFiber H (TernaryPolynomial.windowLogLinearForm (g 0)) = X * C (C c * rowLinearPolynomial g' 0) := by
      simp [jet_substitution_linear_form, hl, rowLinearPolynomial]; ring
    simp only [F, TernaryPolynomial.localFiltrationBoxDefect, Fin.prod_univ_three, mul_assoc]
    rw [map_mul, _root_.map_pow, h0, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
    split_ifs
    · rw [mul_assoc, mul_left_comm]
      exact ⟨_, degree_lt_of_natDegree_lt ((natDegree_C_mul_le ..).trans_lt ((jet_coeff_natDegree_le ..).trans_lt (by omega))), rfl⟩
    · exact ⟨0, by simp, by simp⟩
  simp only [Function.comp_def, triangularJetCoeffMatrix, he]
  exact row_pow_mul_coeff_vector_mem hg' _ (fun r hr ↦ z.anti (by gcongr) ((mem_coordinate_product_iff _ x).1 hx m)) hf


open Matrix in
/-- For an invertible chart, its inverse rows substitute to the two coordinate monomials and the constant one. -/
theorem jet_substitution_inverse_rows {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    jetFiber H (TernaryPolynomial.windowLogLinearForm (H⁻¹ 0)) = X * C X ∧ jetFiber H (TernaryPolynomial.windowLogLinearForm (H⁻¹ 1)) = X ∧ jetFiber H (TernaryPolynomial.windowLogLinearForm (H⁻¹ 2)) = 1 := by
  simp [jet_substitution_linear_form, ← mul_apply_eq_vecMul, hH]

section
variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (pairwise_distinct_directions : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH pairwise_distinct_directions

open Finset in
/-- There exists a homogeneous polynomial whose truncated jet equals one at the selected chart and zero at the other charts. -/
theorem exists_homogeneous_jet_separator (q : ℕ) (x : P) : ∃ u : TernaryPolynomial K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ jetFiber (H y) u - if y = x then 1 else 0 := by
  choose! l hl hl' using fun y hy ↦ pairwise_distinct_directions x y (Ne.symm hy)
  let m := TernaryPolynomial.windowLogLinearForm ((H x)⁻¹ 2)
  let w y := m ^ q - (m - TernaryPolynomial.windowLogLinearForm (l y)) ^ q
  refine ⟨∏ y ∈ univ.erase x, w y ^ q, ?_, fun z ↦ ?_⟩
  · have hm : m.IsHomogeneous 1 := TernaryPolynomial.linear_form_isHomogeneous_one _
    simpa [card_erase_of_mem] using
      MvPolynomial.IsHomogeneous.prod (univ.erase x) _ _ fun y _ ↦
        ((hm.pow q).sub ((hm.sub (TernaryPolynomial.linear_form_isHomogeneous_one (l y))).pow q)).pow q
  rw [map_prod]
  split_ifs with hz
  · subst z
    refine prod_induction _ (fun a ↦ X ^ q ∣ a - 1)
      (fun a _ ha hb ↦ by convert dvd_add (hb.mul_left a) ha using 1; ring) (by simp) fun y hy ↦ ?_
    rw [_root_.map_pow]
    refine dvd_trans ?_ (by simpa using sub_dvd_pow_sub_pow (jetFiber (H x) (w y)) 1 q)
    simp [w, m, jet_substitution_inverse_rows (hH x), jet_substitution_linear_form, hl y (ne_of_mem_erase hy)]
    apply pow_dvd_pow_of_dvd
    simp
  · rw [sub_zero, ← mul_prod_erase _ _ (mem_erase.2 ⟨hz, mem_univ z⟩), _root_.map_pow]
    refine dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_trans ?_
      (map_dvd (jetFiber (H z)) (sub_dvd_pow_sub_pow m _ q))) q) _
    simp [jet_substitution_linear_form, hl' z hz]

/-- At sufficiently high homogeneous degree, the chart jet maps admit right inverses that vanish under all other chart jet maps. -/
theorem exists_orthogonal_jet_sections (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (TernaryDegreeIndices n) (TriangularJetIndices q) K, ∀ x y, homogeneousJetMatrix (H x) q n * S y = if x = y then 1 else 0 := by
  choose u hu hSeparatorCondition using exists_homogeneous_jet_separator hH pairwise_distinct_directions q
  generalize (Fintype.card P - 1) * (q * q) = D at hn hu
  let m (a : TriangularJetIndices q) : TernaryDegreeIndices (n - D) :=
    TernaryPolynomial.mk ![(a.2 : ℕ), (a.1 : ℕ) - a.2, n - D - a.1] (by simp [Fin.sum_univ_three]; omega)
  let G y a := TernaryPolynomial.localFiltrationBoxDefect (H y)⁻¹ (m a).1
  let F y a := u y * G y a
  have hf y a : (F y a).IsHomogeneous n := by
    convert (hu y).mul (TernaryPolynomial.prod_row_forms_is_homogeneous (H y)⁻¹ (m a)) using 1
    omega
  refine ⟨fun y ↦ homogeneousCoefficientMatrix (F y) n, fun x y ↦ ?_⟩
  rw [homogeneous_jet_mul_coeff_matrix _ _ (hf y)]
  ext ⟨d, i⟩ ⟨e, j⟩
  have he := X_pow_dvd_iff.1 ((hSeparatorCondition y x).mul_right (jetFiber (H x) (G y ⟨e, j⟩))) _ d.isLt
  rw [sub_mul, coeff_sub, sub_eq_zero] at he
  simp only [triangularJetCoeffMatrix, F, map_mul, he]
  split_ifs with h
  · subst y
    simp only [one_mul, G, TernaryPolynomial.localFiltrationBoxDefect, Fin.prod_univ_three,
      m, TernaryPolynomial.mk, Matrix.cons_val, map_mul, _root_.map_pow, jet_substitution_inverse_rows (hH x), one_pow, mul_one]
    rw [mul_pow, mul_comm (X ^ j.1), mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega),
      ← C_pow, coeff_C_mul_X_pow, Matrix.one_apply]
    rcases eq_or_ne d e with rfl | hd
    · simp [coeff_X_pow, Fin.ext_iff]
    · simp [hd, Fin.val_inj]
  · simp

end

/-- The triangular block product of the binary subspaces obtained from the filtration steps in the chosen coordinates. -/
abbrev binaryFilteredJetBlocks (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (TriangularJetIndices q) :=
  gradedChainComparison q (HasMatrixSplitGain.coordinateProductFamily g fun j ↦ z.step (R - j))

open Finset in
theorem codim_binary_jet_blocks_eq {z : M.F} {R q} (hz : IsBoundedIntegralFiltration z R) (hq : 2 * R ≤ q)
    {A : ∀ e, M.Sub (Fin e)} (ha : ∀ e, subspaceRank (A e) = ∑ j ∈ range e, subspaceRank (z.step (R - j))) :
    subspaceCodimension (gradedChainComparison q A) = q * totalRankDeficit z R - weightedRankDeficit z R := by
  rw [← sum_step_deficit_triangle_eq hz hq, subspaceCodimension, gradedChainComparison,
    GradedMatrixCalculus.rank_jet_block_product, sum_range]
  simp [rank_top_eq_card_mul_system_rank, sum_mul, ha]
section
variable [Infinite K]

open Finset in
/-- The intersection deficit of the binary jet blocks equals the weighted deficit of the assembled evaluation minus the sum of the input weighted deficits. -/
theorem jet_intersection_defect_eq_weighted {k : ℕ} (D : DivisorFiltrationData M k) {s} (hs : s ≠ 0) {q} (hq : 2 * D.totalWindowRadius ≤ q) :
    ∑ v, subspaceCodimension (binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) - subspaceCodimension (⨅ v, binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) =
      weightedRankDeficit (D.divisorFiltration.evaluationFiber s) D.totalWindowRadius - ∑ v, weightedRankDeficit (D.z v) (D.R v) := by
  have hv v : subspaceCodimension (binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) =
      q * totalRankDeficit (D.z v) (D.R v) - weightedRankDeficit (D.z v) (D.R v) :=
    codim_binary_jet_blocks_eq (D.int v) ((Nat.mul_le_mul_left 2 (single_le_sum (by simp) (mem_univ v))).trans hq) fun e ↦ by
      rw [HasMatrixSplitGain.coordinateProductFamily, GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel
        (GradedMatrixCalculus.pullback_bot_of_det_ne (homogeneous_substitution_det_ne_zero (D.det v) _)),
        rank_coordinate_product_eq_sum, sum_range]
  have hi : (⨅ v, binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) = gradedChainComparison q D.divisorConstrainedLevel := by
    simp only [gradedChainComparison, GradedMatrixCalculus.jetBlockProduct,
      GradedMatrixCalculus.blockSubspaceProduct, DivisorFiltrationData.divisorConstrainedLevel, matrix_comap_iInf]
    exact iInf_comm
  simp [hv, hi, codim_binary_jet_blocks_eq (D.convolution_fiber_has_integral_cutoff hs) hq (D.generated_rank_eq_sum_fiber_step_ranks hs), totalRankDeficit, D.generated_fiber_mean_eq_sum hs, DivisorFiltrationData.totalWindowRadius, sum_mul, mul_sub, mul_sum]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

open Finset in
/-- The prime-field jet intersection deficit equals the weighted deficit of the section at infinity minus the sum of the input weighted deficits. -/
theorem prime_field_jet_defect_eq_weighted {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) {q}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, subspaceCodimension (binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (y t) R q) - subspaceCodimension (⨅ t, binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (y t) R q) =
      weightedRankDeficit (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, weightedRankDeficit (y t) R := by
  let T := primeFieldProjectivePoints p K
  let σ : OnePoint (ZMod p) ≃ T :=
    (Equiv.subtypeUnivEquiv mem_univ).symm.trans (equivMap (primePointEmbedding p) univ)
  let e := σ.trans T.equivFin
  have he t : (T.equivFin.symm (e t)).1 = primePointEmbedding p t :=
    congrArg Subtype.val (T.equivFin.symm_apply_apply (σ t))
  let D := nodeDivisorData T (extendPrimeFieldTests p y) R
  have hR : D.totalWindowRadius = (p + 1) * R := by
    change ∑ _ : Fin T.card, R = _
    simp [show T.card = p + 1 from map_univ_prime_field_points]
  have := jet_intersection_defect_eq_weighted D (projective_coordinates_ne_zero (.infty : OnePoint K)) (hR.symm ▸ hq)
  rw [← e.sum_comp, ← e.iInf_comp, hR, ← e.sum_comp (fun v ↦ weightedRankDeficit (D.z v) (D.R v))] at this
  simp only [D, nodeDivisorData, he, ProjectivePlaneEnergy.extend_prime_field_tests_apply, fun t ↦ (hy t).truncateToIntegralFiltration] at this
  exact_mod_cast this

end
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

/-- Indexes projective plane points by a distinguished point and pairs of a direction and a finite coordinate. -/
abbrev PlanePointIndex := Option (OnePoint (ZMod p) × ZMod p)
/-- Indexes projective plane lines by pencil directions and pairs of secant parameters. -/
abbrev PlaneLineIndex := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def shiftedLineRepresentative : PlaneLineIndex p → OnePoint (ZMod p) → PlanePointIndex p
  | .inl j, t => t.elim none fun a ↦ some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s ↦ some (s, x.1 + s * x.2)

open Fintype in
/-- Summing over all line parameters counts each projective point exactly p plus one times. -/
theorem sum_incidence_eq_mul_point_sum (f : PlanePointIndex p → ℝ) : ∑ x, ∑ t, f (shiftedLineRepresentative x t) = (p + 1) * ∑ l, f l := by
  have off := PlaneNormEstimates.sum_const_except_eq_card_sub_one_mul (fun j a ↦ f (some (j, a)))
  simp [sum_sum_type, sum_prod_type, sum_option, PlaneNormEstimates.sum_onePoint_eq_infty_add_sum,
    shiftedLineRepresentative, Finset.sum_add_distrib, standard_triple_card] at off ⊢
  linear_combination off

variable (K) in
/-- Assigns a coordinate matrix to each projective point, with the identity at the distinguished point. -/
def pointCoordinateMatrix (l : PlanePointIndex p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x ↦ planeIncidenceMatrix p x.1 x.2

theorem det_point_coordinate_matrix_ne_zero (l : PlanePointIndex p) : (pointCoordinateMatrix K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [pointCoordinateMatrix]
  · induction j using OnePoint.rec <;> simp [pointCoordinateMatrix, planeIncidenceMatrix, Matrix.det_fin_three]

variable (K) in
/-- Assigns each projective line index a matrix that takes the line to the coordinate plane. -/
def lineCoordinateMatrix : PlaneLineIndex p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s ↦ !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

open Matrix in
/-- Expresses the transformed row of an incident point as a scalar multiple of its projective line parameter row with last coordinate zero. -/
theorem point_row_mul_line_matrix (x : PlaneLineIndex p) (t : OnePoint (ZMod p)) : ∃ c : K, vecMul (pointCoordinateMatrix K (shiftedLineRepresentative x t) 0) (lineCoordinateMatrix K x) =
    ![c * projectiveChartMatrix (primePointEmbedding p t) 0 0, c * projectiveChartMatrix (primePointEmbedding p t) 0 1, 0] := by
  induction t using OnePoint.rec <;> [use -1; use 1] <;> rcases x with j | x <;>
    try induction j using OnePoint.rec
  all_goals ext i; fin_cases i <;>
    simp [shiftedLineRepresentative, pointCoordinateMatrix, planeIncidenceMatrix, lineCoordinateMatrix, projectiveChartMatrix, primePointEmbedding, vecMul, dotProduct, Fin.sum_univ_three]

end TernaryFiltrationEstimates
open Filter MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

open Fintype Finset in
theorem ProjectivePlaneFiltrationData.eventually_le_rank_bound (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * (totalRankDeficit P.c.z P.c.R + ∑ j, ∑ a, totalRankDeficit (P.z j a) P.c.R) -
      p * (weightedRankDeficit P.c.z P.c.R + ∑ j, ∑ a, weightedRankDeficit (P.z j a) P.c.R) +
      (∑ j, weightedRankDeficit (P.directionSectionAtInfinity j) ((p + 1) * P.c.R) + ∑ a, ∑ b, weightedRankDeficit (P.affineIncidenceSection a b) ((p + 1) * P.c.R)) ≤
    RankedSubspaceSystem.subspaceRank (P.E n) := open TernaryFiltrationEstimates RankedSubspaceSystem ProjectivePlaneFiltrationData in by
  let z (l : PlanePointIndex p) := l.elim P.c.z fun x ↦ P.z x.1 x.2
  let R := P.c.R
  have hz l : IsBoundedIntegralFiltration (z l) R := l.rec P.c.int fun _ ↦ P.int _ _
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [eventually_ge_atTop ((card (PlaneLineIndex p) - 1) * (q * q) + q),
    eventually_ge_atTop (2 * R)] with n hn hn2
  have loc := sum_block_defects_le_total_defect (fun l ↦ ternaryFilteredSubspace (pointCoordinateMatrix K l) (z l) R n) TernaryFiltrationEstimates.shiftedLineRepresentative (fun x t t' h ↦ by rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;> simp_all [TernaryFiltrationEstimates.shiftedLineRepresentative]) _ _
    (exists_orthogonal_jet_sections (fun x ↦ by rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [lineCoordinateMatrix, Matrix.det_fin_three]) (fun x y h ↦ by
    let H := lineCoordinateMatrix K x
    let G := lineCoordinateMatrix K y
    suffices ∃ i j, H i 2 * G j 2 ≠ H j 2 * G i 2 by
      obtain ⟨i, j, hij⟩ := this
      refine ⟨(H i 2 * G j 2 - H j 2 * G i 2)⁻¹ • (Pi.single i (G j 2) - Pi.single j (G i 2)), ?_, ?_⟩ <;>
        simp [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_vecMul, H, G, mul_comm, sub_ne_zero.2 hij]
    unfold H G
    rcases x with j | ⟨a, b⟩ <;> rcases y with k | ⟨c, d⟩ <;>
      try induction j using OnePoint.rec
    all_goals try induction k using OnePoint.rec
    all_goals simp_all [Fin.exists_fin_succ, lineCoordinateMatrix, (algebraMap (ZMod p) K).injective.eq_iff, eq_comm] <;> grind) q hn).choose_spec _
    fun x t ↦ map_filtered_subspace_le_jet_blocks (by simp [projective_chart_det_eq_one]) (point_row_mul_line_matrix x t).choose_spec ..
  rw [Finset.sum_congr rfl fun x _ ↦ prime_field_jet_defect_eq_weighted (fun _ ↦ hz _) le_rfl,
    sum_sub_distrib, sum_incidence_eq_mul_point_sum fun l ↦ weightedRankDeficit (z l) R] at loc
  unfold subspaceCodimension at loc
  rw [sum_congr rfl fun l _ ↦ codim_ternary_filtered_subspace (n := n) (det_point_coordinate_matrix_ne_zero l) (hz l)
    (by omega), sum_sub_distrib, ← mul_sum, rank_top_eq_card_mul_system_rank, show (card (TernaryDegreeIndices n) : ℝ) = ((n + 2).choose 2 : ℕ) by
    simpa [← Nat.sum_range_add_choose] using sum_ternary_indices_eq_triangle 1 n] at loc
  have elim a f (t : OnePoint (ZMod p)) : z (t.elim a f) = t.elim (z a) fun i ↦ z (f i) := by cases t <;> rfl
  simp only [sum_option, sum_prod_type, sum_sum_type, iInf_option, iInf_prod, TernaryFiltrationEstimates.shiftedLineRepresentative, elim] at loc
  unfold E directionSectionAtInfinity affineIncidenceSection directionLineTests affineIncidenceTests
  simp only [z, pointCoordinateMatrix, Option.elim, R] at loc
  linarith
end Shukta.DigitFiltrations
end
end
end
end

/-! Restored: total variation distance, uniform degree comparison laws and joint shift approximations. -/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory

open scoped NNReal BigOperators

namespace Shukta.DigitFiltrations.DigitProbabilityLemmas

-- @[keep_shukta_api]
theorem measurable_restrict_digit_coordinates (I : Finset RichIndex) : Measurable (restrictDigitCoordinates I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

end Shukta.DigitFiltrations.DigitProbabilityLemmas

namespace Shukta.PrimeLocalFiltrationGeometry

-- @[keep_shukta_api]
/-- The total variation distance of two measures. -/
def measureTotalVariation {α : Type*} [MeasurableSpace α] (p q : Measure α) : ℝ := ⨆ A : Set α, |p.real A - q.real A|

-- @[keep_shukta_api]
/-- The uniform law on the integers of absolute value at most `⌊exp z⌋`. -/
def degreeComparison (z : ℝ) : Measure ℤ := uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)

-- @[keep_shukta_api]
theorem floor_exp_nonneg (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le

instance instIsProbabilityMeasureDegreeComparison (z : ℝ) : IsProbabilityMeasure (degreeComparison z) :=
  isProbabilityMeasure_uniformOn (Set.finite_Icc _ _) ⟨0, by simp [floor_exp_nonneg z]⟩

-- @[keep_shukta_api]
def ShiftScaleData.squaredLogShiftScale (R : ShiftScaleData) (i : ℕ) : ℝ := Real.log (R.J i) ^ 2

namespace ShiftScaleData

variable (R : ShiftScaleData)

-- @[keep_shukta_api]
def IsInverseScaleError (δ : ℕ → ℝ) : Prop := δ =O[(R.U : Filter ℕ)] fun i => 1 / R.J i

-- @[keep_shukta_api]
def IsAdmissibleLogRadius (z : ℕ → ℝ) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), R.squaredLogShiftScale i ≤ z i) ∧ ∃ c < 2, ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i

-- @[keep_shukta_api]
def HasJointShiftApproximation {σ : Type} [Fintype σ] (Z : σ → IntegerRandomSequence) (z : σ → ℕ → ℝ) : Prop :=
  (∀ α i, Loc (Z α i)) ∧ (∀ α, R.IsAdmissibleLogRadius (z α)) ∧
    R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map fun ω α => Z α i ω)
      (Measure.pi fun α => degreeComparison (z α i))

-- @[keep_shukta_api]
def modularShiftConstruction (Z : IntegerRandomSequence) (z : ℕ → ℝ) : Prop :=
  R.HasJointShiftApproximation (fun _ : Unit => Z) fun _ => z

-- @[keep_shukta_api]
def BoundedLevel (Y : IntegerRandomSequence) (N : ℕ → ℝ) : Prop :=
  R.IsInverseScaleError fun i => digitProductMeasure.real {ω | N i < |(Y i ω : ℝ)|}

-- @[keep_shukta_api]
/-- The joint law of a variable and a family is close to the product of their laws. -/
def IsAsymptoticallyIndependent {τ : Type} [Fintype τ] (Z : IntegerRandomSequence) (V : τ → IntegerRandomSequence) :
    Prop :=
  R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map fun ω => (Z i ω, fun β => V β i ω))
    ((digitProductMeasure.map (Z i)).prod (digitProductMeasure.map fun ω β => V β i ω))

/-- Two families of variables whose joint laws differ by an inverse-scale error. -/
def HasSameLaw {σ : Type} (Z Z' : σ → IntegerRandomSequence) : Prop :=
  R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map fun ω α => Z α i ω)
    (digitProductMeasure.map fun ω α => Z' α i ω)

end ShiftScaleData

section TotalVariation

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

-- @[keep_shukta_api]
theorem total_variation_comm (p q : Measure α) : measureTotalVariation p q = measureTotalVariation q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)

-- @[keep_shukta_api]
theorem total_variation_nonneg (p q : Measure α) : 0 ≤ measureTotalVariation p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem total_variation_self (p : Measure α) : measureTotalVariation p p = 0 := by
  simp [measureTotalVariation]

variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]

-- @[keep_shukta_api]
theorem abs_measure_real_sub_le_total_variation (A : Set α) : |p.real A - q.real A| ≤ measureTotalVariation p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A

-- @[keep_shukta_api]
theorem total_variation_triangle :
    measureTotalVariation p r ≤ measureTotalVariation p q + measureTotalVariation q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_measure_real_sub_le_total_variation p q A)
    (abs_measure_real_sub_le_total_variation q r A))

-- @[keep_shukta_api]
theorem measure_le_add_total_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (measureTotalVariation p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q),
    ← ENNReal.ofReal_add measureReal_nonneg (total_variation_nonneg p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (abs_measure_real_sub_le_total_variation p q A)])

-- @[keep_shukta_api]
theorem prod_measure_real_le_add_total_variation (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) :
    (p.prod p').real A ≤ (q.prod q').real A + (measureTotalVariation p q + measureTotalVariation p' q') := by
  have n := total_variation_nonneg p q
  have n' := total_variation_nonneg p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (measureTotalVariation p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_total_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (measureTotalVariation p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_total_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ofReal_measureReal, add_comm (ENNReal.ofReal (measureTotalVariation p q)), ← add_assoc]
  exact s1.trans (by gcongr)

variable [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

-- @[keep_shukta_api]
theorem total_variation_map_le (f : α → β) : measureTotalVariation (p.map f) (q.map f) ≤ measureTotalVariation p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete, map_measureReal_apply .of_discrete .of_discrete]
    exact abs_measure_real_sub_le_total_variation p q _

-- @[keep_shukta_api]
theorem total_variation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    measureTotalVariation (p.prod p') (q.prod q') ≤ measureTotalVariation p q + measureTotalVariation p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := prod_measure_real_le_add_total_variation p q p' q' hA
  have h2 := prod_measure_real_le_add_total_variation q p q' p' hA
  rw [total_variation_comm q, total_variation_comm q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end TotalVariation

section UniformMeasures

variable {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β]

-- @[keep_shukta_api]
theorem uniform_on_real_eq_ncard_div {A : Set α} (hA : A.Finite) (S : Set α) :
    (uniformOn A).real S = ((A ∩ S).ncard : ℝ) / A.ncard := by
  have hS : (A ∩ S).Finite := hA.inter_of_left S
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply_finite _ hA,
    Measure.count_apply_finite _ hS, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

-- @[keep_shukta_api]
omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem ncard_le_ncard_add_ncard_sdiff {X Y : Set α} (hX : X.Finite) (hY : Y.Finite) :
    (X.ncard : ℝ) ≤ Y.ncard + (X \ Y).ncard := by
  have : X.ncard ≤ Y.ncard + (X \ Y).ncard :=
    (Set.ncard_le_ncard (fun x hx => by by_cases x ∈ Y <;> simp_all) (hY.union hX.sdiff)).trans
      (Set.ncard_union_le _ _)
  exact_mod_cast this

-- @[keep_shukta_api]
theorem total_variation_le_of_forall_le {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {ε : ℝ}
    (h : ∀ A, p.real A ≤ q.real A + ε) : measureTotalVariation p q ≤ ε := by
  refine ciSup_le fun A => ?_
  have h2 := h Aᶜ
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h2
  exact abs_le.2 ⟨by linarith [h A], by linarith [h A]⟩

-- @[keep_shukta_api]
theorem total_variation_uniform_on_le {A B : Set α} (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty)
    (hB' : B.Nonempty) {d : ℝ} (h₁ : ((A \ B).ncard : ℝ) ≤ d) (h₂ : ((B \ A).ncard : ℝ) ≤ d) :
    measureTotalVariation (uniformOn A) (uniformOn B) ≤ 2 * d / A.ncard := by
  have := isProbabilityMeasure_uniformOn hA hA'
  have := isProbabilityMeasure_uniformOn hB hB'
  have ha : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).2 hA'
  have hb : (0 : ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos hB).2 hB'
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans h₁
  refine total_variation_le_of_forall_le fun S => ?_
  rw [uniform_on_real_eq_ncard_div hA, uniform_on_real_eq_ncard_div hB]
  have e₁ : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + d := by
    have h' : (((A ∩ S) \ (B ∩ S)).ncard : ℝ) ≤ (A \ B).ncard := by
      exact_mod_cast Set.ncard_le_ncard (fun x (hx : x ∈ (A ∩ S) \ (B ∩ S)) =>
        (⟨hx.1.1, fun hxB => hx.2 ⟨hxB, hx.1.2⟩⟩ : x ∈ A \ B)) hA.sdiff
    linarith [ncard_le_ncard_add_ncard_sdiff (hA.inter_of_left S) (hB.inter_of_left S)]
  have e₂ : (B.ncard : ℝ) ≤ A.ncard + d := by linarith [ncard_le_ncard_add_ncard_sdiff (X := B) hB hA]
  have e₃ : ((B ∩ S).ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hB
  rw [← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ ha hb]
  nlinarith [mul_le_mul_of_nonneg_right e₁ hb.le, mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg ((B ∩ S).ncard)),
    mul_le_mul_of_nonneg_left e₃ hd]

-- @[keep_shukta_api]
theorem uniform_on_map_of_injective {A : Set α} (hA : A.Finite) {f : α → β} (hf : Function.Injective f) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  change ((uniformOn A).map f).real S = (uniformOn (f '' A)).real S
  rw [map_measureReal_apply Measurable.of_discrete hS, uniform_on_real_eq_ncard_div hA,
    uniform_on_real_eq_ncard_div (hA.image f), Set.ncard_image_of_injective A hf, ← Set.image_inter_preimage,
    Set.ncard_image_of_injective _ hf]

-- @[keep_shukta_api]
theorem total_variation_map_skew_prod_le [Countable α] [Countable β] (p p' : Measure α) (q : Measure β)
    [IsProbabilityMeasure p] [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : β → α → α) (S : Set β) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ v ∉ S, measureTotalVariation (p.map (f v)) p' ≤ ε) :
    measureTotalVariation ((p.prod q).map fun c => (f c.2 c.1, c.2)) (p'.prod q) ≤ ε + q.real S := by
  refine total_variation_le_of_forall_le fun A => ?_
  have sec : ∀ v, p ((fun x => (x, v)) ⁻¹' ((fun c : α × β => (f c.2 c.1, c.2)) ⁻¹' A)) ≤
      p' ((fun x => (x, v)) ⁻¹' A) + (ENNReal.ofReal ε + S.indicator 1 v) := fun v => by
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      exact prob_le_one.trans (le_add_left le_add_self)
    · rw [Set.indicator_of_notMem hv, add_zero]
      have h1 := (abs_le.1 ((abs_measure_real_sub_le_total_variation (p.map (f v)) p'
        ((fun x => (x, v)) ⁻¹' A)).trans (h v hv))).2
      rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at h1
      calc p ((fun x => (x, v)) ⁻¹' ((fun c : α × β => (f c.2 c.1, c.2)) ⁻¹' A))
          = ENNReal.ofReal (p.real (f v ⁻¹' ((fun x => (x, v)) ⁻¹' A))) := by
            rw [ofReal_measureReal]; rfl
        _ ≤ ENNReal.ofReal (p'.real ((fun x => (x, v)) ⁻¹' A) + ε) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = p' ((fun x => (x, v)) ⁻¹' A) + ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_add measureReal_nonneg hε, ofReal_measureReal]
  have key : ((p.prod q).map fun c => (f c.2 c.1, c.2)) A ≤ (p'.prod q) A + (ENNReal.ofReal ε + q S) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete, Measure.prod_apply_symm MeasurableSet.of_discrete]
    refine (lintegral_mono sec).trans_eq ?_
    rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left measurable_const,
      lintegral_indicator_one MeasurableSet.of_discrete, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (add_nonneg hε measureReal_nonneg)),
    ENNReal.ofReal_add measureReal_nonneg (add_nonneg hε measureReal_nonneg),
    ENNReal.ofReal_add hε measureReal_nonneg, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal]
  exact key

end UniformMeasures

-- @[keep_shukta_api]
theorem exp_le_ncard_Icc_floor_exp (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := floor_exp_nonneg z
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have h1 : (((⌊Real.exp z⌋ + 1 - -⌊Real.exp z⌋).toNat : ℕ) : ℝ) = 2 * (⌊Real.exp z⌋ : ℝ) + 1 := by
    have : (((⌊Real.exp z⌋ + 1 - -⌊Real.exp z⌋).toNat : ℕ) : ℤ) = 2 * ⌊Real.exp z⌋ + 1 := by omega
    exact_mod_cast this
  rw [h1]
  linarith [Int.lt_floor_add_one (Real.exp z), (by exact_mod_cast h0 : (0 : ℝ) ≤ ⌊Real.exp z⌋)]

-- @[keep_shukta_api]
theorem total_variation_degree_comparison_uniform_on_le {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty)
    {d : ℝ} (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    measureTotalVariation (degreeComparison z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans h₁
  refine (total_variation_uniform_on_le (Set.finite_Icc _ _) hB ⟨0, by simp [floor_exp_nonneg z]⟩ hB' h₁ h₂).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (Real.exp_pos z) (exp_le_ncard_Icc_floor_exp z)

-- @[keep_shukta_api]
theorem ncard_le_of_subset_Ico {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico] at h1
  have : ((S.ncard : ℕ) : ℤ) ≤ d := by omega
  exact_mod_cast this

-- @[keep_shukta_api]
theorem ncard_Icc_sdiff_Icc_add_le (a b m : ℤ) :
    ((Set.Icc a b \ Set.Icc (a + m) (b + m)).ncard : ℝ) ≤ |(m : ℝ)| := by
  rw [← Int.cast_abs]
  rcases le_total 0 m with hm | hm
  · refine ncard_le_of_subset_Ico (a := a) (abs_nonneg m) fun x hx => ?_
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
    omega
  · refine ncard_le_of_subset_Ico (a := b + m + 1) (abs_nonneg m) fun x hx => ?_
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
    omega

-- @[keep_shukta_api]
theorem total_variation_degree_comparison_shift_le (z : ℝ) (m : ℤ) :
    measureTotalVariation ((degreeComparison z).map (· + m)) (degreeComparison z) ≤ 2 * |(m : ℝ)| / Real.exp z := by
  have h0 := floor_exp_nonneg z
  have h₂ := ncard_Icc_sdiff_Icc_add_le (-⌊Real.exp z⌋ + m) (⌊Real.exp z⌋ + m) (-m)
  simp only [add_neg_cancel_right, Int.cast_neg, abs_neg] at h₂
  rw [total_variation_comm, degreeComparison, uniform_on_map_of_injective (Set.finite_Icc _ _) (add_left_injective m),
    Set.image_add_const_Icc]
  exact total_variation_degree_comparison_uniform_on_le (Set.finite_Icc _ _) ⟨m, by simp only [Set.mem_Icc]; omega⟩
    (ncard_Icc_sdiff_Icc_add_le _ _ m) h₂

-- @[keep_shukta_api]
theorem measurable_of_loc {α : Type} [MeasurableSpace α] {f : DigitSampleSpace → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, DigitFiltrations.DigitProbabilityLemmas.apply_fill_restrict_of_depends_on hI] using
    (measurable_of_countable fun x => f (extendFromDenseImage I x)).comp
      (DigitFiltrations.DigitProbabilityLemmas.measurable_restrict_digit_coordinates I)

-- @[keep_shukta_api]
theorem measurable_pi_of_loc {σ : Type} {Z : σ → DigitSampleSpace → ℤ} (h : ∀ α, Loc (Z α)) :
    Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurable_of_loc (h α)

namespace PiMeasureLemmas

variable {α σ τ : Type} [MeasurableSpace α] [Fintype σ] (μ : σ → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

-- @[keep_shukta_api]
theorem pi_map_coord_rest_eq_prod (a : σ) (e : τ → σ) (he : ∀ b, e b ≠ a) :
    (Measure.pi μ).map (fun x => (x a, fun b => x (e b))) =
      ((Measure.pi μ).map fun x => x a).prod ((Measure.pi μ).map fun x b => x (e b)) := by
  classical
  have hΦ := measurePreserving_piEquivPiSubtypeProd μ (· = a)
  set Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : σ => α) (· = a)
  set P₁ := @Measure.pi {i // i = a} (fun _ => α) (Subtype.fintype _) _ fun i => μ i
  set P₂ := @Measure.pi {i // ¬ i = a} (fun _ => α) (Subtype.fintype _) _ fun i => μ i
  set F₁ := fun y : {i // i = a} → α => y ⟨a, rfl⟩
  set F₂ := fun (z : {i // ¬ i = a} → α) b => z ⟨e b, he b⟩
  have m₁ : Measurable F₁ := measurable_pi_apply _
  have m₂ : Measurable F₂ := Measurable.of_eval fun b => measurable_pi_apply _
  have h₁ : (Measure.pi μ).map (fun x => x a) = P₁.map F₁ := by
    rw [show (fun x : σ → α => x a) = (F₁ ∘ Prod.fst) ∘ Φ from rfl,
      ← Measure.map_map (m₁.comp measurable_fst) Φ.measurable, hΦ.map_eq,
      ← Measure.map_map m₁ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h₂ : (Measure.pi μ).map (fun x b => x (e b)) = P₂.map F₂ := by
    rw [show (fun (x : σ → α) b => x (e b)) = (F₂ ∘ Prod.snd) ∘ Φ from rfl,
      ← Measure.map_map (m₂.comp measurable_snd) Φ.measurable, hΦ.map_eq,
      ← Measure.map_map m₂ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [show (fun x : σ → α => (x a, fun b => x (e b))) = Prod.map F₁ F₂ ∘ Φ from rfl,
    ← Measure.map_map (m₁.prodMap m₂) Φ.measurable, hΦ.map_eq, h₁, h₂, Measure.map_prod_map _ _ m₁ m₂]

theorem pi_map_comp_embedding [Fintype τ] (e : τ ↪ σ) :
    (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs),
    show (fun (x : σ → α) b => x (e b)) ⁻¹' Set.univ.pi s = Set.univ.pi (Function.extend e s fun _ => Set.univ) by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      refine ⟨fun h a => ?_, fun h b => by simpa [e.injective.extend_apply] using h (e b)⟩
      by_cases ha : ∃ b, e b = a
      · obtain ⟨b, rfl⟩ := ha
        rw [e.injective.extend_apply]
        exact h b
      · rw [Function.extend_apply' _ _ _ ha]
        trivial, Measure.pi_pi]
  exact (Fintype.prod_of_injective e e.injective _ _ (fun a ha => by
    rw [Function.extend_apply' _ _ _ ha, measure_univ]) fun b => by rw [e.injective.extend_apply]).symm

end PiMeasureLemmas

namespace ShiftApproximationLemmas

-- @[keep_shukta_api]
theorem isBigO_of_nonneg_of_eventually_le {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

end ShiftApproximationLemmas

namespace ShiftScaleData

variable {R : ShiftScaleData}

-- @[keep_shukta_api]
theorem tendsto_shift_scale_ultrafilter : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.shift_scale_tendsto_atTop.mono_left R.hU

theorem IsInverseScaleError.add {f g : ℕ → ℝ} (hf : R.IsInverseScaleError f) (hg : R.IsInverseScaleError g) :
    R.IsInverseScaleError fun i => f i + g i :=
  IsBigO.add hf hg

theorem IsInverseScaleError.mono {f g : ℕ → ℝ} (hf : R.IsInverseScaleError f) (h0 : ∀ i, 0 ≤ g i)
    (h : ∀ i, g i ≤ f i) : R.IsInverseScaleError g :=
  ShiftApproximationLemmas.isBigO_of_nonneg_of_eventually_le hf h0 (Eventually.of_forall h)

end ShiftScaleData

namespace ShiftApproximationLemmas

open ShiftScaleData

variable {R : ShiftScaleData} {σ τ : Type} [Fintype σ] [Fintype τ]

-- @[keep_shukta_api]
theorem inverse_scale_error_const_div (C : ℝ) : R.IsInverseScaleError fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, IsInverseScaleError] using this

-- @[keep_shukta_api]
theorem eventually_shift_scale_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  tendsto_shift_scale_ultrafilter.eventually_gt_atTop 0

-- @[keep_shukta_api]
theorem map_map_of_loc {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    {Z : DigitSampleSpace → α} (l : Loc Z) (f : α → β) :
    (digitProductMeasure.map Z).map f = digitProductMeasure.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurable_of_loc l)]
  rfl

-- @[keep_shukta_api]
theorem total_variation_map_comp_le_of_loc {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] {Z : DigitSampleSpace → α} (l : Loc Z) (f : α → β)
    (p : Measure α) [IsProbabilityMeasure p] :
    measureTotalVariation (digitProductMeasure.map fun ω => f (Z ω)) (p.map f) ≤
      measureTotalVariation (digitProductMeasure.map Z) p := by
  have := total_variation_map_le (digitProductMeasure.map Z) p f
  rwa [map_map_of_loc l] at this

-- @[keep_shukta_api]
theorem total_variation_unit_pi {Z : DigitSampleSpace → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    measureTotalVariation (digitProductMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) =
      measureTotalVariation (digitProductMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := total_variation_map_comp_le_of_loc l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := total_variation_map_comp_le_of_loc (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ)
      (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

-- @[keep_shukta_api]
theorem modular_shift_construction_iff {Z : IntegerRandomSequence} {z} : R.modularShiftConstruction Z z ↔
    (∀ i, Loc (Z i)) ∧ R.IsAdmissibleLogRadius z ∧
      R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map (Z i)) (degreeComparison (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [total_variation_unit_pi (l () _)] using h
  · simpa only [total_variation_unit_pi (l _)] using h

-- @[keep_shukta_api]
def GridEdge (R : ShiftScaleData) (Z : IntegerRandomSequence) (z : ℕ → ℝ) (V : τ → IntegerRandomSequence) : Prop :=
  R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map fun ω => (Z i ω, fun β => V β i ω))
    ((degreeComparison (z i)).prod (digitProductMeasure.map fun ω β => V β i ω))

-- @[keep_shukta_api]
theorem grid_edge_of_independent {Z : IntegerRandomSequence} {z} {V : τ → IntegerRandomSequence}
    (h : R.modularShiftConstruction Z z) (hi : R.IsAsymptoticallyIndependent Z V) : GridEdge R Z z V := by
  have hs := (modular_shift_construction_iff.1 h).2.2
  apply isBigO_of_nonneg_of_eventually_le (hi.add hs) (fun _ => total_variation_nonneg _ _)
    (Eventually.of_forall fun i => ?_)
  set W := digitProductMeasure.map fun ω β => V β i ω
  have step := total_variation_triangle (digitProductMeasure.map fun ω => (Z i ω, fun β => V β i ω))
    ((digitProductMeasure.map (Z i)).prod W) ((degreeComparison (z i)).prod W)
  have hP : measureTotalVariation ((digitProductMeasure.map (Z i)).prod W) ((degreeComparison (z i)).prod W) ≤
      measureTotalVariation (digitProductMeasure.map (Z i)) (degreeComparison (z i)) := by
    simpa [total_variation_self] using
      total_variation_prod_le (digitProductMeasure.map (Z i)) (degreeComparison (z i)) W W
  exact step.trans (add_le_add le_rfl hP)

-- @[keep_shukta_api]
theorem GridEdge.modular_shift_and_independent {Z : IntegerRandomSequence} {z} {V : τ → IntegerRandomSequence}
    (h : GridEdge R Z z V) (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (hz : R.IsAdmissibleLogRadius z) :
    R.modularShiftConstruction Z z ∧ R.IsAsymptoticallyIndependent Z V := by
  have hZ : R.IsInverseScaleError fun i =>
      measureTotalVariation (digitProductMeasure.map (Z i)) (degreeComparison (z i)) := by
    apply isBigO_of_nonneg_of_eventually_le h (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have hf := total_variation_map_comp_le_of_loc
      ((l i).commonRefinement (DigitFiltrations.Loc.indexedSubspaceProduct fun β => l' β i)) Prod.fst
      ((degreeComparison (z i)).prod (digitProductMeasure.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨modular_shift_construction_iff.2 ⟨l, hz, hZ⟩, ?_⟩
  apply isBigO_of_nonneg_of_eventually_le (h.add hZ) (fun _ => total_variation_nonneg _ _)
    (Eventually.of_forall fun i => ?_)
  set W := digitProductMeasure.map fun ω β => V β i ω
  have step := total_variation_triangle (digitProductMeasure.map fun ω => (Z i ω, fun β => V β i ω))
    ((degreeComparison (z i)).prod W) ((digitProductMeasure.map (Z i)).prod W)
  have hP : measureTotalVariation ((degreeComparison (z i)).prod W) ((digitProductMeasure.map (Z i)).prod W) ≤
      measureTotalVariation (digitProductMeasure.map (Z i)) (degreeComparison (z i)) := by
    rw [total_variation_comm (digitProductMeasure.map (Z i))]
    simpa [total_variation_self] using
      total_variation_prod_le (degreeComparison (z i)) (digitProductMeasure.map (Z i)) W W
  exact step.trans (add_le_add le_rfl hP)

section Index

variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

-- @[keep_shukta_api]
theorem total_variation_add_shift_le {Z : DigitSampleSpace → ℤ} {V : DigitSampleSpace → β} (l : Loc Z) (l' : Loc V)
    (z : ℝ) (f : β → ℤ) (N : ℝ) :
    measureTotalVariation (digitProductMeasure.map fun ω => (Z ω + f (V ω), V ω))
        ((degreeComparison z).prod (digitProductMeasure.map V)) ≤
      measureTotalVariation (digitProductMeasure.map fun ω => (Z ω, V ω))
          ((degreeComparison z).prod (digitProductMeasure.map V)) +
        (2 * |N| / Real.exp z + digitProductMeasure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have h1 := total_variation_map_comp_le_of_loc (l.commonRefinement l') g
    ((degreeComparison z).prod (digitProductMeasure.map V))
  have h2 : measureTotalVariation (((degreeComparison z).prod (digitProductMeasure.map V)).map g)
      ((degreeComparison z).prod (digitProductMeasure.map V)) ≤
        2 * |N| / Real.exp z + digitProductMeasure.real {ω | N < |(f (V ω) : ℝ)|} := by
    have hc : ∀ v ∉ {v | N < |(f v : ℝ)|},
        measureTotalVariation ((degreeComparison z).map fun x => x + f v) (degreeComparison z) ≤ 2 * |N| / Real.exp z := by
      intro v hv
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 hv) (le_abs_self N)
      calc _ ≤ _ := total_variation_degree_comparison_shift_le z (f v)
        _ ≤ _ := by gcongr
    refine (total_variation_map_skew_prod_le (degreeComparison z) (degreeComparison z) (digitProductMeasure.map V)
      (fun v x => x + f v) {v | N < |(f v : ℝ)|} (ε := 2 * |N| / Real.exp z) (by positivity) hc).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_of_loc l') MeasurableSet.of_discrete]
    rfl
  exact (total_variation_triangle _ _ _).trans (add_le_add h1 h2)

end Index

end ShiftApproximationLemmas

namespace ShiftScaleData

open ShiftApproximationLemmas

variable {R : ShiftScaleData} {σ τ : Type} [Fintype σ] [Fintype τ]

-- @[keep_shukta_api]
theorem HasJointShiftApproximation.inverse_scale_error_map {Z : σ → IntegerRandomSequence} {z}
    (h : R.HasJointShiftApproximation Z z) {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (F : ℕ → (σ → ℤ) → β) :
    R.IsInverseScaleError fun i => measureTotalVariation (digitProductMeasure.map fun ω => F i fun α => Z α i ω)
      ((Measure.pi fun α => degreeComparison (z α i)).map (F i)) :=
  h.2.2.mono (fun i => total_variation_nonneg _ _) fun i => by
    have e : digitProductMeasure.map (fun ω => F i fun α => Z α i ω) =
        (digitProductMeasure.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_pi_of_loc (h.1 · i))).symm
    rw [e]
    exact total_variation_map_le _ _ _

theorem HasJointShiftApproximation.comp {Z : σ → IntegerRandomSequence} {z : σ → ℕ → ℝ}
    (h : R.HasJointShiftApproximation Z z) (e : τ ↪ σ) : R.HasJointShiftApproximation (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [PiMeasureLemmas.pi_map_comp_embedding, Function.comp_apply] using
      h.inverse_scale_error_map fun _ x b => x (e b)⟩

-- @[keep_shukta_api]
theorem HasJointShiftApproximation.modular_shift_coord {Z : σ → IntegerRandomSequence} {z}
    (h : R.HasJointShiftApproximation Z z) (α : σ) : R.modularShiftConstruction (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩

-- @[keep_shukta_api]
theorem HasJointShiftApproximation.has_same_law {Z Z' : σ → IntegerRandomSequence} {z}
    (h : R.HasJointShiftApproximation Z z) (h' : R.HasJointShiftApproximation Z' z) : R.HasSameLaw Z Z' :=
  (IsInverseScaleError.add h.2.2 h'.2.2).mono (fun i => total_variation_nonneg _ _) fun i =>
    (total_variation_triangle _ (Measure.pi fun α => degreeComparison (z α i)) _).trans
      (by rw [total_variation_comm (Measure.pi _)])

-- @[keep_shukta_api]
theorem HasJointShiftApproximation.coord_independent {Z : σ → IntegerRandomSequence} {z}
    (h : R.HasJointShiftApproximation Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.IsAsymptoticallyIndependent (Z α) (Z ∘ e) :=
  (((h.inverse_scale_error_map fun _ x => (x α, fun b => x (e b))).add (h.inverse_scale_error_map fun _ x => x α)).add
    (h.inverse_scale_error_map fun _ x b => x (e b))).mono (fun i => total_variation_nonneg _ _) fun i => by
    simp only [PiMeasureLemmas.pi_map_coord_rest_eq_prod _ α e he]
    exact (total_variation_triangle _ (((Measure.pi fun α => degreeComparison (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => degreeComparison (z α i)).map fun x b => x (e b))) _).trans ((add_le_add le_rfl
      ((total_variation_prod_le _ _ _ _).trans_eq (congrArg₂ (· + ·) (total_variation_comm _ _)
        (total_variation_comm _ _)))).trans_eq (add_assoc _ _ _).symm)

/-- Adjoining an asymptotically independent single shift approximation to a joint one. -/
theorem HasJointShiftApproximation.option {V : τ → IntegerRandomSequence} {v : τ → ℕ → ℝ} {Y : IntegerRandomSequence}
    {y : ℕ → ℝ} (h : R.HasJointShiftApproximation V v) (hs : R.modularShiftConstruction Y y)
    (hn : R.IsAsymptoticallyIndependent Y V) :
    R.HasJointShiftApproximation (fun o : Option τ => o.elim Y V) (fun o => o.elim y v) := by
  obtain ⟨l, hy, hY⟩ := modular_shift_construction_iff.1 hs
  refine ⟨fun o i => ?_, fun o => ?_, ((hn.add hY).add h.2.2).mono (fun i => total_variation_nonneg _ _) fun i => ?_⟩
  · cases o; exacts [l i, h.1 _ i]
  · cases o; exacts [hy, h.2.1 _]
  let g : ℤ × (τ → ℤ) → Option τ → ℤ := fun c o => o.elim c.1 c.2
  have e1 : (digitProductMeasure.map fun ω o => (o.elim Y V) i ω) =
      (digitProductMeasure.map fun ω => (Y i ω, fun β => V β i ω)).map g := by
    rw [Measure.map_map .of_discrete ((measurable_of_loc (l i)).prodMk (measurable_pi_of_loc (h.1 · i)))]
    congr 1; funext ω o; cases o <;> rfl
  have e2 : (Measure.pi fun o => degreeComparison ((o.elim y v) i)) =
      ((degreeComparison (y i)).prod (Measure.pi fun β => degreeComparison (v β i))).map g := by
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.map_apply .of_discrete .of_discrete, show g ⁻¹' Set.univ.pi s = s none ×ˢ Set.univ.pi fun b => s (some b)
      by ext ⟨a, f⟩; simp [g, Option.forall], Measure.prod_prod, Measure.pi_pi]
    simp [Fintype.prod_option]
  simp only [e1, e2]
  refine (total_variation_map_le _ _ g).trans ((total_variation_triangle _
    ((digitProductMeasure.map (Y i)).prod (digitProductMeasure.map fun ω β => V β i ω)) _).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (total_variation_prod_le _ _ _ _)

-- @[keep_shukta_api]
theorem modular_shift_add_bounded {Z : IntegerRandomSequence} {z} {V : τ → IntegerRandomSequence}
    (h : R.modularShiftConstruction Z z) (l : ∀ β i, Loc (V β i)) (hi : R.IsAsymptoticallyIndependent Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BoundedLevel (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.modularShiftConstruction (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.IsAsymptoticallyIndependent (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := modular_shift_construction_iff.1 h
  have lV : ∀ i, Loc fun ω β => V β i ω := fun i => DigitFiltrations.Loc.indexedSubspaceProduct fun β => l β i
  refine GridEdge.modular_shift_and_independent (isBigO_of_nonneg_of_eventually_le (IsInverseScaleError.add
    (grid_edge_of_independent h hi) (IsInverseScaleError.add (inverse_scale_error_const_div (2 * |C|)) hC))
    (fun _ => total_variation_nonneg _ _) ?_)
    (fun i => ((l₀ i).commonRefinement (lV i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [eventually_shift_scale_pos] with i hJ
  refine (total_variation_add_shift_le (l₀ i) (lV i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hJ]
  congr 2
  field_simp

-- @[keep_shukta_api]
theorem joint_approximation_update_add_bounded [DecidableEq σ] {Z : σ → IntegerRandomSequence} {z : σ → ℕ → ℝ}
    (h : R.HasJointShiftApproximation Z z) (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.BoundedLevel (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.HasJointShiftApproximation (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.HasSameLaw Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := modular_shift_add_bounded (V := Z ∘ e) (h.modular_shift_coord α) (fun β => h.1 (e β))
    (h.coord_independent α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.HasJointShiftApproximation (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.has_same_law hc⟩

end ShiftScaleData

end Shukta.PrimeLocalFiltrationGeometry

end

end


@[expose] public section

open Filter Topology Asymptotics Finset
open scoped BigOperators

noncomputable section


namespace Shukta.PrimeLocalFiltrationGeometry.ShiftScaleData

variable (R : ShiftScaleData)

-- @[keep_shukta_api]
def truncateAtLevel (i : ℕ) : Finset ℕ :=
  (Finset.Icc ⌈R.J i ^ 10⌉₊ ⌊2 * R.J i ^ 10⌋₊).filter Nat.Prime

-- @[keep_shukta_api]
def roundedScaleBound (A : Set (ℕ × ℕ)) (i : ℕ) : ℝ :=
  (({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} : Set ℕ).ncard : ℝ) / (R.truncateAtLevel i).card

-- @[keep_shukta_api]
open Classical in
def primeExceptionsAtLevel (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.truncateAtLevel i).filter fun P => (i, P) ∉ A

-- @[keep_shukta_api]
theorem mem_prime_exceptions_at_level {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.primeExceptionsAtLevel A i ↔ P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A := by
  classical
  simp [primeExceptionsAtLevel]

-- @[keep_shukta_api]
theorem rounded_scale_bound_eq_card_div (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.roundedScaleBound A i = ((R.primeExceptionsAtLevel A i).card : ℝ) / (R.truncateAtLevel i).card := by
  have e : ({P | P ∈ R.truncateAtLevel i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.primeExceptionsAtLevel A i) := by
    ext P
    simp [mem_prime_exceptions_at_level]
  rw [roundedScaleBound, e, Set.ncard_coe_finset]

-- @[keep_shukta_api]
theorem rounded_scale_bound_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.roundedScaleBound A i := by
  unfold roundedScaleBound
  positivity

-- @[keep_shukta_api]
theorem prime_exception_density_univ_tendsto :
    Tendsto (R.roundedScaleBound Set.univ) (R.U : Filter ℕ) (𝓝 0) := by
  convert (tendsto_const_nhds (x := (0 : ℝ)) (f := (R.U : Filter ℕ))) using 1
  funext i
  simp [roundedScaleBound]

-- @[keep_shukta_api]
theorem prime_exception_density_tendsto_of_subset {A B : Set (ℕ × ℕ)}
    (h : Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0)) (hAB : A ⊆ B) :
    Tendsto (R.roundedScaleBound B) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (R.rounded_scale_bound_nonneg B) (fun i => ?_) h
  simp only [rounded_scale_bound_eq_card_div]
  gcongr
  intro P hP
  obtain ⟨hP, hB⟩ := R.mem_prime_exceptions_at_level.1 hP
  exact R.mem_prime_exceptions_at_level.2 ⟨hP, fun hA => hB (hAB hA)⟩

-- @[keep_shukta_api]
theorem prime_exception_density_inter_tendsto {A B : Set (ℕ × ℕ)}
    (h : Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0))
    (h' : Tendsto (R.roundedScaleBound B) (R.U : Filter ℕ) (𝓝 0)) :
    Tendsto (R.roundedScaleBound (A ∩ B)) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero (R.rounded_scale_bound_nonneg _) (fun i => ?_) (by simpa using h.add h')
  have hsub : R.primeExceptionsAtLevel (A ∩ B) i ⊆
      R.primeExceptionsAtLevel A i ∪ R.primeExceptionsAtLevel B i := by
    intro P hP
    simp only [Finset.mem_union, mem_prime_exceptions_at_level, Set.mem_inter_iff] at *
    tauto
  simp only [rounded_scale_bound_eq_card_div, ← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    (Nat.cast_nonneg _)

-- @[keep_shukta_api]
def primeDensityFilter : Filter (ℕ × ℕ) where
  sets := {A | Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0)}
  univ_sets := R.prime_exception_density_univ_tendsto
  sets_of_superset := R.prime_exception_density_tendsto_of_subset
  inter_sets := R.prime_exception_density_inter_tendsto

-- @[keep_shukta_api]
def primeSubtypeDensityFilter : Filter (ℕ × Nat.Primes) := R.primeDensityFilter.comap fun p => (p.1, p.2.1)

-- @[keep_shukta_api]
def coordinateRenaming {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerRandomSequence)
    (E : ∀ p : ℕ × Nat.Primes, σ → DigitSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) : Prop :=
  (∀ᶠ p in R.primeSubtypeDensityFilter, IsLocallyUniform fun ω α => E p α ω) ∧
    (fun p : ℕ × Nat.Primes => uniformEventProb fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod ((p.2 : ℕ) ^ R.n))) =O[R.primeSubtypeDensityFilter]
      fun p => 1 / R.J p.1

end Shukta.PrimeLocalFiltrationGeometry.ShiftScaleData

namespace Shukta.DigitFiltrations.DigitApproximationScales

-- @[keep_shukta_api]
def primesInDyadicInterval (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

-- @[keep_shukta_api]
theorem small_prime_factor_product_le {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  set f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  set P := (range (2 * n / 3 + 1)).filter Nat.Prime
  have hP : ∏ p ∈ P, f p = ∏ p ∈ range (2 * n / 3 + 1), f p :=
    prod_filter_of_ne fun p _ h => by
      by_contra hp; exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hp])
  rw [← hP, ← prod_filter_mul_prod_filter_not P (· ≤ Nat.sqrt (2 * n))]
  gcongr
  · calc ∏ p ∈ P with p ≤ Nat.sqrt (2 * n), f p
          ≤ (2 * n) ^ (P.filter (· ≤ Nat.sqrt (2 * n))).card :=
          prod_le_pow_card _ _ _ fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          calc _ ≤ (Icc 1 (Nat.sqrt (2 * n))).card := card_le_card fun p hp => by
                  simp only [P, mem_filter, mem_range] at hp
                  exact mem_Icc.2 ⟨hp.1.2.one_lt.le, hp.2⟩
            _ = _ := by simp
  · calc ∏ p ∈ P with ¬p ≤ Nat.sqrt (2 * n), f p ≤ ∏ p ∈ P, p := by
          refine (Finset.prod_le_prod (g := fun p => p) fun p hp => ?_).trans
            (prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ => ?_)
          · simp only [P, mem_filter] at hp
            calc f p ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos
                    (Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 (not_le.1 hp.2)))
              _ = p := pow_one p
          · exact (mem_filter.1 hp).2.one_lt.le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow _

-- @[keep_shukta_api]
theorem central_binom_le_of_dyadic_prime_count {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
      * (2 * n) ^ (primesInDyadicInterval n).card := by
  set f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  have hsub : range (2 * n / 3 + 1) ⊆ range (2 * n + 1) :=
    range_subset_range.2 (by omega)
  have hprod : ∏ p ∈ range (2 * n + 1) \ range (2 * n / 3 + 1), f p
      = ∏ p ∈ primesInDyadicInterval n, f p := by
    refine (prod_subset (fun p hp => ?_) fun p hp hq => ?_).symm
    · simp only [primesInDyadicInterval, mem_filter, mem_Ioc] at hp
      simp only [Finset.mem_sdiff, mem_range]; omega
    · simp only [Finset.mem_sdiff, mem_range, primesInDyadicInterval, mem_filter, mem_Ioc, not_and] at hp hq
      by_cases hp' : p.Prime
      · have : p ≤ n := by by_contra h; exact hq ⟨by omega, by omega⟩ hp'
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn this (by omega)]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hp']
  rw [← Nat.prod_pow_factorization_centralBinom, ← prod_sdiff hsub, hprod, mul_comm]
  gcongr
  · exact small_prime_factor_product_le (by omega)
  · exact prod_le_pow_card _ _ _ fun p _ => Nat.pow_factorization_choose_le (by omega)

-- @[keep_shukta_api]
theorem div_three_le_log_mul_dyadic_prime_count {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / 3 ≤
      (Nat.sqrt (2 * n) + (primesInDyadicInterval n).card + 1 : ℝ) * Real.log (2 * n) := by
  set k := Nat.sqrt (2 * n) + (primesInDyadicInterval n).card + 1 with hk
  set m := n - 2 * n / 3 with hm
  have key : 4 ^ m < (2 * n) ^ k := by
    refine Nat.lt_of_mul_lt_mul_left (a := 4 ^ (2 * n / 3)) ?_
    rw [← pow_add, show 2 * n / 3 + m = n by omega]
    calc 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
      _ ≤ (2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
            * (2 * n) ^ (primesInDyadicInterval n).card) := by
          gcongr; · omega
          exact central_binom_le_of_dyadic_prime_count (by omega)
      _ = 4 ^ (2 * n / 3) * (2 * n) ^ k := by rw [hk]; ring
  have hpow : (4 : ℝ) ^ m < (2 * n : ℝ) ^ k := by exact_mod_cast key
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, hk] at hlog
  push_cast at hlog
  have h3 : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_gt_d9; norm_num at *
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) m)
  linarith

-- @[keep_shukta_api]
theorem pow_nine_le_card_primes_in_dyadic_interval {n : ℕ} {y : ℝ} (hy : 361 ^ 2 ≤ y) (hn : y ^ 10 ≤ 2 * n) :
    y ^ 9 ≤ (primesInDyadicInterval n).card := by
  set N : ℝ := 2 * n
  set u : ℝ := N ^ ((20 : ℕ)⁻¹ : ℝ)
  have hN : 0 ≤ N := by positivity
  have hu : u ^ 20 = N := Real.rpow_inv_natCast_pow hN (by norm_num)
  have hu0 : 0 ≤ u := by positivity
  have hyu : y ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : 10 ≠ 0)).1
    (by rw [← pow_mul]; norm_num; linarith)
  have hu361 : 361 ≤ u :=
    (pow_le_pow_iff_left₀ (by norm_num) hu0 (by norm_num : 2 ≠ 0)).1 (by linarith)
  have hn4 : 4 ≤ n := by
    have : y ≤ y ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    by_contra h; have : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
    linarith
  by_contra hc
  rw [not_le] at hc
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ u ^ 10 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    rw [← pow_mul, hu]; simp only [N]; exact_mod_cast Nat.sqrt_le' (2 * n)
  have hs18 : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : (1 : ℝ) ≤ u ^ 18 := one_le_pow₀ (by linarith)
  have hc' : ((primesInDyadicInterval n).card : ℝ) ≤ u ^ 18 :=
    hc.le.trans (by rw [show 18 = 2 * 9 by rfl, pow_mul]; gcongr)
  have hL : Real.log N ≤ 20 * u := by
    rw [← hu, Real.log_pow]; push_cast; linarith [Real.log_le_self hu0]
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by rw [← hu]; exact one_le_pow₀ (by linarith))
  have := div_three_le_log_mul_dyadic_prime_count hn4
  have hbound : u ^ 20 / 6 ≤ 3 * u ^ 18 * (20 * u) := by
    rw [hu]; calc N / 6 = (n : ℝ) / 3 := by simp only [N]; ring
      _ ≤ _ := this
      _ ≤ _ := mul_le_mul (by linarith) hL hL0 (by positivity)
  have hu19 : 0 < u ^ 19 := by positivity
  nlinarith [show u ^ 20 = u * u ^ 19 by ring, show 3 * u ^ 18 * (20 * u) = 60 * u ^ 19 by ring,
    mul_le_mul_of_nonneg_right hu361 hu19.le]

end Shukta.DigitFiltrations.DigitApproximationScales

namespace Shukta.PrimeLocalFiltrationGeometry.HasSmallLogWeightExceptions

-- @[keep_shukta_api]
theorem half_le_log_of_prime {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP.two_le
  linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]

-- @[keep_shukta_api]
theorem card_log_weight_exceptions_le (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  set F := S.filter fun P => ε < f P
  have hpoint : ∀ P ∈ F, ε / 2 ≤ f P * Real.log P := fun P hP => by
    rw [mem_filter] at hP
    have hl := half_le_log_of_prime (hS P hP.1)
    nlinarith [h0 P hP.1]
  have lower : (F.card : ℝ) * (ε / 2) ≤ ∑ P ∈ F, f P * Real.log P := by
    simpa [nsmul_eq_mul] using card_nsmul_le_sum F _ _ hpoint
  have upper : ∑ P ∈ F, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ S)
    intro P hP _
    exact mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  nlinarith

end Shukta.PrimeLocalFiltrationGeometry.HasSmallLogWeightExceptions

namespace Shukta.PrimeLocalFiltrationGeometry.ShiftScaleData

variable (R : ShiftScaleData)

-- @[keep_shukta_api]
theorem eventually_pow_nine_div_hundred_le_card_truncate_at_level : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.truncateAtLevel i).card := by
  filter_upwards [R.shift_scale_tendsto_atTop.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ : 1 ≤ R.J i := by linarith
  set n := ⌊R.J i ^ 10⌋₊
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by positivity)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff _).2 (one_le_pow₀ hJ)
  have hsub : DigitFiltrations.DigitApproximationScales.primesInDyadicInterval n ⊆ R.truncateAtLevel i := by
    intro P hP
    simp only [DigitFiltrations.DigitApproximationScales.primesInDyadicInterval, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have hy := DigitFiltrations.DigitApproximationScales.pow_nine_le_card_primes_in_dyadic_interval (n := n) hi (by linarith)
  have hc : ((DigitFiltrations.DigitApproximationScales.primesInDyadicInterval n).card : ℝ) ≤ (R.truncateAtLevel i).card := by
    exact_mod_cast Finset.card_le_card hsub
  linarith [pow_nonneg (zero_le_one.trans hJ) 9]

-- @[keep_shukta_api]
theorem eventually_one_le_scale_and_card_lower_bound :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.truncateAtLevel i).card :=
  Filter.Eventually.and (R.hU (R.shift_scale_tendsto_atTop.eventually_ge_atTop 1)) (R.hU R.eventually_pow_nine_div_hundred_le_card_truncate_at_level)

-- @[keep_shukta_api]
theorem eventually_card_truncate_at_level_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.truncateAtLevel i).card :=
  R.eventually_one_le_scale_and_card_lower_bound.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

-- @[keep_shukta_api]
theorem prime_of_mem_truncate_at_level {i P : ℕ} (h : P ∈ R.truncateAtLevel i) : P.Prime :=
  (Finset.mem_filter.1 h).2

-- @[keep_shukta_api]
theorem mem_prime_density_filter_iff {A : Set (ℕ × ℕ)} :
    A ∈ R.primeDensityFilter ↔ Tendsto (R.roundedScaleBound A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

-- @[keep_shukta_api]
theorem mem_prime_density_filter_of_eventually_forall {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.truncateAtLevel i, (i, P) ∈ A) : A ∈ R.primeDensityFilter := by
  refine R.mem_prime_density_filter_iff.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [rounded_scale_bound_eq_card_div, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.mem_prime_exceptions_at_level.1 hP).2 (hi P (R.mem_prime_exceptions_at_level.1 hP).1))]
  simp

-- @[keep_shukta_api]
theorem tendsto_fst_prime_density_filter : Tendsto Prod.fst R.primeDensityFilter (R.U : Filter ℕ) :=
  fun _ hS => R.mem_prime_density_filter_of_eventually_forall (Eventually.mono hS fun _ hi _ _ => hi)

-- @[keep_shukta_api]
theorem tendsto_fst_prime_subtype_density_filter : Tendsto Prod.fst R.primeSubtypeDensityFilter (R.U : Filter ℕ) :=
  R.tendsto_fst_prime_density_filter.comp tendsto_comap

-- @[keep_shukta_api]
theorem eventually_mem_truncate_at_level : ∀ᶠ p in R.primeDensityFilter, p.2 ∈ R.truncateAtLevel p.1 :=
  R.mem_prime_density_filter_of_eventually_forall (Eventually.of_forall fun _ _ hP => hP)

-- @[keep_shukta_api]
theorem eventually_prime_subtype_density_iff {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.primeSubtypeDensityFilter, q p) ↔ ∀ᶠ p in R.primeDensityFilter, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

-- @[keep_shukta_api]
theorem eventually_not_mem_of_card_le_vanishing_fraction (bad : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((bad i).card : ℝ) ≤ δ i * (R.truncateAtLevel i).card) :
    ∀ᶠ p in R.primeDensityFilter, p.2 ∉ bad p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.rounded_scale_bound_nonneg _)) ?_ hδ
  filter_upwards [h, R.eventually_card_truncate_at_level_pos] with i hi hpos
  rw [rounded_scale_bound_eq_card_div, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_prime_exceptions_at_level.1 hP).2

-- @[keep_shukta_api]
theorem eventually_not_mem_of_card_le_scale_pow_eight (bad : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((bad i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.primeDensityFilter, p.2 ∉ bad p.1 := by
  refine R.eventually_not_mem_of_card_le_vanishing_fraction bad (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.shift_scale_tendsto_atTop.mono_left R.hU)) ?_
  filter_upwards [h, R.eventually_one_le_scale_and_card_lower_bound] with i hi ⟨hJ, hc⟩
  have hJpos : 0 < R.J i := by linarith
  calc ((bad i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

-- @[keep_shukta_api]
theorem eventually_le_inv_scale_sq_of_log_weight_sum (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.truncateAtLevel i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeDensityFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let bad : ℕ → Finset ℕ := fun i => (R.truncateAtLevel i).filter fun P => 1 / R.J i ^ 2 < f i P
  have hbad := R.eventually_not_mem_of_card_le_scale_pow_eight bad (C := 2) (by norm_num) ?_
  · filter_upwards [hbad, R.eventually_mem_truncate_at_level] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.eventually_one_le_scale_and_card_lower_bound] with i hi ⟨hJ, _⟩
  have hJpos : 0 < R.J i := by linarith
  have hc := HasSmallLogWeightExceptions.card_log_weight_exceptions_le (R.truncateAtLevel i) (fun P hP => R.prime_of_mem_truncate_at_level hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ hJ (by norm_num : 6 ≤ 8)]

-- @[keep_shukta_api]
theorem eventually_prime_subtype_le_inv_scale_sq_of_log_weight_sum (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeSubtypeDensityFilter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.eventually_le_inv_scale_sq_of_log_weight_sum g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.eventually_prime_subtype_density_iff.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i hi0 hi
  refine le_of_eq_of_le ?_ (hi ((R.truncateAtLevel i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.prime_of_mem_truncate_at_level hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (hi0 _)

end Shukta.PrimeLocalFiltrationGeometry.ShiftScaleData

end
end


@[expose] public section

open Filter
open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

namespace DigitProbability

variable {Γ Δ : Type}

-- @[keep_shukta_api]
theorem abs_eventProb_sub_le_disagreement (Z Z' : DigitSampleSpace → Γ) (P : Γ → Prop) :
    |uniformEventProb (fun ω => P (Z ω)) - uniformEventProb (fun ω => P (Z' ω))| ≤
      uniformEventProb fun ω => Z ω ≠ Z' ω := by
  have h₁ := eventProb_le_add_disagreement Z Z' P
  have h₂ := eventProb_le_add_disagreement Z' Z P
  rw [fin_prob_congr (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

-- @[keep_shukta_api]
theorem expect_zmod_val_add_eq_interval_expect (q : ℕ) [NeZero q] (c : ℤ) (f : ℤ → ℝ) :
    (𝔼 x : ZMod q, f (x.val + c)) = 𝔼 a ∈ Finset.Ico c (c + q), f a := by
  refine Finset.expect_nbij' (fun x => x.val + c) (fun a => ((a - c : ℤ) : ZMod q))
    (fun x _ => Finset.mem_Ico.2 ⟨by omega, by have := ZMod.val_lt x; omega⟩)
    (by simp) (fun x _ => by simp) (fun a ha => ?_) fun _ _ => rfl
  simp only [Finset.mem_Ico] at ha
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]; ring

-- @[keep_shukta_api]
variable {q : ℕ} [NeZero q] in
theorem modular_approximation_bound {X : DigitSampleSpace → ZMod q} {Z : DigitSampleSpace → Δ} (hX : IsLocallyUniform X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : uniformEventProb (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), uniformEventProb fun ω => P (Z ω) a :=
  (eventProb_eq_uniform_slice_average hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (expect_zmod_val_add_eq_interval_expect q c fun a => uniformEventProb fun ω => P (Z ω) a)

end DigitProbability

/-- The base and intermediate scales for the digit filtration estimates. -/
structure Sc where
  J : ℝ
  lam : ℝ

-- @[keep_shukta_api]
/-- The scale parameter `lam⁻¹ ^ c` of a digit-window scale pair. -/
def Sc.scaleParameter (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c

/-- The logarithmic scale associated to the base scale. -/
def Sc.t (s : Sc) : ℝ := Real.log s.J

-- @[keep_shukta_api]
def Sc.baseTower (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊

-- @[keep_shukta_api]
/-- The logarithm of the integer base tower, used as the shift radius threshold. -/
def Sc.logBaseTower (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.baseTower n C₀)

-- @[keep_shukta_api]
def Sc.IsNonnegSquareIntegrable (C : ℕ) (s : Sc) : Prop :=
  (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J

-- @[keep_shukta_api]
def PrimeScaleWindow (C₀ : ℕ) (J : ℝ) : Type :=
  {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}

-- @[keep_shukta_api]
def ShiftData (s : Sc) (n C₀ : ℕ) (V : DigitSampleSpace → ℤ) : Prop :=
  Loc V ∧ ∀ p : PrimeScaleWindow C₀ s.J,
    ∃ E : DigitSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsLocallyUniform E ∧
      uniformEventProb (fun ω => E ω ≠ reduceIntVariable _ V ω) ≤ 2 * s.J⁻¹ ^ 5

-- @[keep_shukta_api]
open Classical in
def modularShiftConstruction (J z : ℝ) (L : DigitSampleSpace → ℤ) : Prop :=
  ∃ I, ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker L) I ∧ ∀ A : Set ℤ, |cylProb I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5

-- @[keep_shukta_api]
def centeredModularDigit (z : ℝ) (l : ℕ) : DigitSampleSpace → ℤ :=
  fun ω => liftModularBasisVector (tensorFunctional (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊

-- @[keep_shukta_api]
/-- The filter where the log scale grows, and the intermediate and base scales dominate preceding powers. -/
def separatedScaleFilter : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IsNonnegSquareIntegrable C}

-- @[keep_shukta_api]
theorem mul_pow_le_of_pow_succ_le {c x y : ℝ} {a : ℕ} (hc : c ≤ x) (hx : 0 ≤ x) (h : x ^ (a + 1) ≤ y) :
    c * x ^ a ≤ y :=
  ((mul_le_mul_of_nonneg_right hc (pow_nonneg hx a)).trans_eq (pow_succ' x a).symm).trans h

private theorem separated_scales_mono {C C' : ℕ} {s : Sc}
    (h : s.IsNonnegSquareIntegrable C) (hC : C' ≤ C) : s.IsNonnegSquareIntegrable C' := by
  rcases h with ⟨ht, htl, hlJ⟩
  have ht' : (C' : ℝ) ≤ s.t := (Nat.cast_le.2 hC).trans ht
  have hl : 1 ≤ s.lam := by
    rcases C.eq_zero_or_pos with rfl | hpos
    · simpa using htl
    · exact (one_le_pow₀ ((by exact_mod_cast hpos : (1 : ℝ) ≤ C).trans ht)).trans htl
  refine ⟨ht', ?_, (pow_le_pow_right₀ hl hC).trans hlJ⟩
  rcases C'.eq_zero_or_pos with rfl | hpos
  · simpa using hl
  · exact (pow_le_pow_right₀ ((by exact_mod_cast hpos : (1 : ℝ) ≤ C').trans ht') hC).trans htl

-- @[keep_shukta_api]
theorem separated_scale_filter_has_basis :
    separatedScaleFilter.HasBasis (fun _ => True) fun C => {s : Sc | s.IsNonnegSquareIntegrable C} :=
  hasBasis_iInf_principal fun a b =>
    ⟨max a b, fun _ h => separated_scales_mono h (le_max_left _ _), fun _ h => separated_scales_mono h (le_max_right _ _)⟩

-- @[keep_shukta_api]
theorem eventually_separated_scale_iff {p : Sc → Prop} :
    (∀ᶠ s in separatedScaleFilter, p s) ↔ ∃ C, ∀ s : Sc, s.IsNonnegSquareIntegrable C → p s := by
  simp [separated_scale_filter_has_basis.eventually_iff]

-- @[keep_shukta_api]
theorem eventually_le_log_scale (c : ℝ) : ∀ᶠ s : Sc in separatedScaleFilter, c ≤ s.t :=
  eventually_separated_scale_iff.2 ⟨⌈c⌉₊, fun _ h => (Nat.le_ceil c).trans h.1⟩

-- @[keep_shukta_api]
theorem eventually_scales_separated (C : ℕ) :
    ∀ᶠ s : Sc in separatedScaleFilter, s.IsNonnegSquareIntegrable C :=
  eventually_separated_scale_iff.2 ⟨C, fun _ h => h⟩

-- @[keep_shukta_api]
theorem eventually_mul_log_scale_pow_le_intermediate_scale (c : ℝ) (a : ℕ) :
    ∀ᶠ s : Sc in separatedScaleFilter, c * s.t ^ a ≤ s.lam := by
  filter_upwards [eventually_le_log_scale c, eventually_scales_separated (a + 1)] with s h1 h2
  exact mul_pow_le_of_pow_succ_le h1 (le_trans (by positivity) h2.1) h2.2.1

-- @[keep_shukta_api]
theorem eventually_le_intermediate_scale (c : ℝ) : ∀ᶠ s : Sc in separatedScaleFilter, c ≤ s.lam :=
  (eventually_mul_log_scale_pow_le_intermediate_scale c 0).mono fun s h => by simpa using h

-- @[keep_shukta_api]
theorem eventually_mul_intermediate_scale_pow_le_base_scale (c : ℝ) (a : ℕ) :
    ∀ᶠ s : Sc in separatedScaleFilter, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_intermediate_scale c, eventually_scales_separated (a + 1)] with s h1 h2
  exact mul_pow_le_of_pow_succ_le h1 ((pow_nonneg (le_trans (by positivity) h2.1) _).trans h2.2.1) h2.2.2

-- @[keep_shukta_api]
theorem eventually_le_base_scale (c : ℝ) : ∀ᶠ s : Sc in separatedScaleFilter, c ≤ s.J :=
  (eventually_mul_intermediate_scale_pow_le_base_scale c 0).mono fun s h => by simpa using h

-- @[keep_shukta_api]
theorem prime_scale_window_estimate : ∀ᶠ s : Sc in separatedScaleFilter, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eventually_scales_separated 2] with s ⟨h1, h2, h3⟩
  have ht : (2 : ℝ) ≤ s.t := by simpa using h1
  exact ⟨ht, by nlinarith, by nlinarith [show (1 : ℝ) ≤ s.lam by nlinarith]⟩

-- @[keep_shukta_api]
theorem eventually_base_tower_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) :
    ∀ᶠ s : Sc in separatedScaleFilter, 20 * s.t ≤ s.logBaseTower n C₀ ∧
      s.logBaseTower n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧
      (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.baseTower n C₀ := by
  filter_upwards [prime_scale_window_estimate, eventually_le_base_scale (2 ^ (n + 3))] with s h1 h2
  have hJ : 2 ≤ s.J := by linarith [h1.1, h1.2.1, h1.2.2]
  have hK : 0 < s.J ^ ((n + 4) * C₀ + 20) := pow_pos (by linarith) _
  have hb : s.J ^ ((n + 4) * C₀ + 20) ≤ s.baseTower n C₀ := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · calc 20 * s.t ≤ (((n + 4) * C₀ + 20 : ℕ) : ℝ) * s.t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (by linarith [h1.1])
      _ = Real.log (s.J ^ ((n + 4) * C₀ + 20)) := by rw [Real.log_pow]; rfl
      _ ≤ s.logBaseTower n C₀ := Real.log_le_log hK hb
  · calc s.logBaseTower n C₀ ≤ Real.log (s.J ^ ((n + 4) * C₀ + 20 + 1)) := by
          refine Real.log_le_log (hK.trans_le hb) ?_
          have : (s.baseTower n C₀ : ℝ) < s.J ^ ((n + 4) * C₀ + 20) + 1 := Nat.ceil_lt_add_one hK.le
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left hJ hK.le, one_le_pow₀ (show 1 ≤ s.J by linarith)
            (n := (n + 4) * C₀ + 20)]
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow]; push_cast; ring_nf; rfl
  · calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * s.J ^ (C₀ * (n + 3) + 20) := by ring
      _ ≤ s.J ^ C₀ * s.J ^ (C₀ * (n + 3) + 20) := by
          gcongr
          exact h2.trans (le_self_pow₀ (by linarith) (by omega))
      _ = s.J ^ ((n + 4) * C₀ + 20) := by ring
      _ ≤ s.baseTower n C₀ := hb

-- @[keep_shukta_api]
theorem eventually_prime_power_mul_le_base_tower (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) :
    ∀ᶠ s : Sc in separatedScaleFilter, s.J ^ 20 ≤ s.baseTower n C₀ ∧
      ∀ p : PrimeScaleWindow C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.baseTower n C₀ := by
  filter_upwards [eventually_base_tower_bounds n h, eventually_le_base_scale 1] with s hs hJ
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) hJ]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))

-- @[keep_shukta_api]
theorem le_and_scaled_div_le_inv_pow_of_mul_pow_le {J a q : ℝ} (hJ : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hpow : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hJ 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left hpow ha]

-- @[keep_shukta_api]
theorem eventually_exists_uniform_prime_power_coupling (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) :
    ∀ᶠ s : Sc in separatedScaleFilter, ∀ (q : ℕ) [NeZero q] (X : DigitSampleSpace → ZMod q) (c : ℤ),
      s.baseTower n C₀ ≤ q → IsLocallyUniform X → ∀ p : PrimeScaleWindow C₀ s.J,
      ∃ E : DigitSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsLocallyUniform E ∧
        uniformEventProb (fun ω => E ω ≠ reduceIntVariable _ (fun ω => liftModularBasisVector X ω - c) ω) ≤
          s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_prime_power_mul_le_base_tower n h, eventually_le_base_scale 2] with s hb hJ q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := le_and_scaled_div_le_inv_pow_of_mul_pow_le hJ m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := DigitProbability.exists_interval_subspace_order_map (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (DigitProbability.indep_const_of_local hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (equal_fiber_sizes_of_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (DigitProbability.fin_prob_congr fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [reduceIntVariable, liftModularBasisVector, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]

-- @[keep_shukta_api]
theorem two_le_centered_digit_modulus {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega

-- @[keep_shukta_api]
open Classical in
theorem centered_modular_digit_event_prob {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : uniformEventProb (fun ω => centeredModularDigit z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := DigitProbability.coordinate_digit_uniform (two_le_centered_digit_modulus hz) l
  simp only [centeredModularDigit, liftModularBasisVector, sub_eq_add_neg]
  rw [DigitProbability.modular_approximation_bound hX (DigitProbability.indep_const_of_local hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [uniformEventProb, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega

-- @[keep_shukta_api]
open Classical in
theorem modular_shift_construction_iff_uniform_interval_approximation {J z : ℝ} {L : DigitSampleSpace → ℤ} : modularShiftConstruction J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |uniformEventProb (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, depends_on_iff_kernel_support.2 hI⟩, fun A => ?_⟩
    rw [← e, event_prob_eq_finite_coordinate_prob fun _ _ e' => congrArg (· ∈ A) (depends_on_iff_kernel_support.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, depends_on_iff_kernel_support.1 hI, fun A => ?_⟩
    rw [e, ← event_prob_eq_finite_coordinate_prob fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A

-- @[keep_shukta_api]
/-- A local variable that approximates the uniform integer interval couples to each prime power in the window. -/
theorem modularShiftConstruction.shift_action_condition (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) :
    ∀ᶠ s : Sc in separatedScaleFilter, ∀ (z : ℝ) (L : DigitSampleSpace → ℤ),
      s.logBaseTower n C₀ ≤ z → modularShiftConstruction s.J z L → ShiftData s n C₀ L := by
  filter_upwards [eventually_exists_uniform_prime_power_coupling n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := modular_shift_construction_iff_uniform_interval_approximation.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.baseTower n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (tensorFunctional _ 0) ⌊Real.exp z⌋₊ hq (DigitProbability.coordinate_digit_uniform (two_le_centered_digit_modulus z0) 0) p
  exact (DigitProbability.exists_fresh_conditional_sampler (DigitProbability.local_const_variable ()) (V := reduceIntVariable ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := DigitProbability.abs_eventProb_sub_le_disagreement E (reduceIntVariable _ (centeredModularDigit z 0)) fun c => ((), c) ∈ A
      rw [← centered_modular_digit_event_prob z0 0] at a
      rw [DigitProbability.eventProb_eq_uniform_slice_average hE (DigitProbability.indep_const_of_local hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [reduceIntVariable, centeredModularDigit, Set.mem_ofPred_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩

namespace EntropyProjection

-- @[keep_shukta_api]
structure ContractionCapacityBounds (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  two_le_second_modulus : 2 ≤ q'
  shift_action_condition : ∀ X : DigitSampleSpace → ZMod q, IsLocallyUniform X → ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧
    uniformEventProb (fun ω => E ω ≠ reduceIntVariable m (liftModularBasisVector X) ω) ≤ 2 * s.J⁻¹ ^ 5
  second_modulus_uniform_coupling : ∀ Y : DigitSampleSpace → ZMod q', IsLocallyUniform Y → ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧
    uniformEventProb (fun ω => E ω ≠ reduceIntVariable m (liftModularBasisVector Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

end EntropyProjection

end Shukta.DigitFiltrations
end
end


@[expose] public section
noncomputable section

open scoped BigOperators NNReal
open Polynomial

namespace Shukta.PolynomialFiltrations

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

namespace GradedMatrixCalculus

-- @[keep_shukta_api]
theorem HasPolynomialPullback.linearForm2 {a : GradedSubspaceFamily M} (h : a.IsSaturated)
    {α β : K} (h₀ : (α, β) ≠ 0) : HasPolynomialPullback a (C α * X + C β) 1 :=
  HasPolynomialPullback.windowLogLinearForm h h₀

end GradedMatrixCalculus

-- @[keep_shukta_api]
def DivisorFiltrationData.linearForm2 {k : ℕ} (D : DivisorFiltrationData M k)
    (v : Fin k) (p : K × K) : K := D.windowLogLinearForm v p

-- @[keep_shukta_api]
def FiniteGradedFamilyFiltration.linearForm2 (c : FiniteGradedFamilyFiltration M)
    (χ : SaturatedGradedFamily M → ℝ) : ℝ := c.windowLogLinearForm χ

end Shukta.PolynomialFiltrations

namespace Shukta.PrimeLocalFiltrationGeometry

/-- The total weight of the terms at or above level `l`. -/
def realizeFiltration {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0

-- @[keep_shukta_api]
def HasInterlacedTailWeights {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, realizeFiltration a' l ≤ realizeFiltration a l ∧
    realizeFiltration a l ≤ realizeFiltration a' l + 1 ∧
    realizeFiltration a (l + 1) ≤ realizeFiltration a' l

end Shukta.PrimeLocalFiltrationGeometry

namespace Shukta.DigitFiltrations

variable {K : Type} [Field K]

-- @[keep_shukta_api]
def TernaryFiltrationEstimates.linearForm2 (l : Fin 3 → K) :
    TernaryFiltrationEstimates.TernaryPolynomial K := TernaryPolynomial.windowLogLinearForm l

-- @[keep_shukta_api]
def TernaryPolynomial.linearForm2 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    MvPolynomial (Fin 3) K := windowLogLinearForm (g r)

-- @[keep_shukta_api]
def floorExpHalf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊

-- @[keep_shukta_api]
theorem DigitWindowLifts.floor_exp_half_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ floorExpHalf z ∧ z / 2 - 1 ≤ Real.log (floorExpHalf z) ∧
      Real.log (floorExpHalf z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ floorExpHalf z := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < floorExpHalf z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

namespace StabilizerProjection2

-- @[keep_shukta_api]
theorem lift_modular_basis_vector_cast {q : ℕ} [NeZero q] (X : DigitSampleSpace → ZMod q)
    (ω : DigitSampleSpace) : ((liftModularBasisVector X ω : ℤ) : ZMod q) = X ω := by
  simp [liftModularBasisVector]

-- @[keep_shukta_api]
theorem lift_modular_basis_vector_nonneg {q : ℕ} (X : DigitSampleSpace → ZMod q)
    (ω : DigitSampleSpace) : (0 : ℝ) ≤ (liftModularBasisVector X ω : ℝ) := by
  unfold liftModularBasisVector
  positivity

-- @[keep_shukta_api]
theorem lift_modular_basis_vector_le_modulus {q : ℕ} [NeZero q] (X : DigitSampleSpace → ZMod q)
    (ω : DigitSampleSpace) : (liftModularBasisVector X ω : ℝ) ≤ q := by
  unfold liftModularBasisVector
  exact_mod_cast (ZMod.val_lt (X ω)).le

-- @[keep_shukta_api]
theorem abs_lift_modular_basis_vector_le_modulus {q : ℕ} [NeZero q] (X : DigitSampleSpace → ZMod q)
    (ω : DigitSampleSpace) : |(liftModularBasisVector X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (lift_modular_basis_vector_nonneg X ω)).trans_le
    (lift_modular_basis_vector_le_modulus X ω)

end StabilizerProjection2


-- @[keep_shukta_api]
def coordinateRenaming (s : Sc) {m : ℕ} [NeZero m] (E : DigitSampleSpace → ZMod m)
    (V : DigitSampleSpace → ℤ) : Prop :=
  IsLocallyUniform E ∧ uniformEventProb (fun ω => E ω ≠ reduceIntVariable m V ω) ≤ s.J⁻¹ ^ 4

end Shukta.DigitFiltrations

end
end
