module

public import DigitFiltration.Projective.RealizationOperations
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Projective.IndexedConvolution
public import PolynomialFiltration.CellSpecialization
import Ultraproduct.EquivariantExtensions
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Equivariance.RankedActions
public import PolynomialFiltration.GradedSaturation
public import Filtration.Valued.StepComparisons
public import PolynomialFiltration.FamilyCompletion

/-! Bounds prime-field section norms and reconstructs sharp projective families from three points using midpoint comparisons. -/

section
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone Finset OnePoint Function RankedSubspaceSystem.RankPreservingSubspaceMorphism
open Nat (succ_le_succ le_of_succ_le)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open Classical in
/-- Evaluates the section built from filtrations indexed by all projective points over the prime field. -/
def primeFieldSection (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  projectiveConv p (Finset.univ.map (primePointEmbedding p)) (fun v ↦ z (Function.invFun (primePointEmbedding p) v)) t
/-- The norm of the prime-field section evaluated at infinity. -/
def primeFieldSectionNorm (z : OnePoint (ZMod p) → M.F) : ℝ := radialNorm (primeFieldSection z OnePoint.infty)
namespace ProjectiveDigitRealization
def star (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t : OnePoint K) : M.F := primeFieldSection (fun s ↦ l • X.projectivePointFiltration s) t
def S (X : ProjectiveDigitRealization a) : ℝ := radialNorm (X.star 1 OnePoint.infty)
/-- The star norm attains the bound given by the prime minus one times the midpoint norm. -/
def IsSharpStar (X : ProjectiveDigitRealization a) : Prop :=
  radialNorm (X.star 1 OnePoint.infty) = (p - 1) * radialNorm (X.projectivePointFiltration OnePoint.infty)
/-- The section at infinity built from the vector-indexed filtrations on the standard projective line. -/
def vectorLineSection (X : ProjectiveDigitRealization a) : M.F := primeFieldSection (fun s ↦ X.F (projectiveDigitVector s)) OnePoint.infty
def thetaSeries (X : ProjectiveDigitRealization a) : ℝ := radialNorm X.vectorLineSection ^ 2
/-- Measures the distance between projective midpoint filtrations scaled by the point count and by two. -/
def scaledMidpointDistance (X L : ProjectiveDigitRealization a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.projectivePointFiltration OnePoint.infty) ((2 : ℝ≥0) • L.projectivePointFiltration OnePoint.infty)
/-- A compatible sharp family realizes the original star norm as the distance between their scaled midpoints. -/
structure HasSharpStarComparison (X P : ProjectiveDigitRealization a) : Prop where
  compat : AreCompatibleRealizations X P
  conv_triple_eq_self : P.IsSharpStar
  eq : X.S = scaledMidpointDistance X P
end ProjectiveDigitRealization

section NodeProfiles
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_prime_field_point_apply (s : OnePoint (ZMod p)) : Function.invFun (primePointEmbedding (K := K) p) (primePointEmbedding p s) = s := leftInverse_invFun (primePointEmbedding p).injective s

theorem map_univ_prime_field_points : (Finset.univ.map (primePointEmbedding (K := K) p)).card = p + 1 := by simp [standard_triple_card]

theorem sum_map_prime_field_univ {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (primePointEmbedding (K := K) p), f (Function.invFun (primePointEmbedding p) v) = ∑ s, f s := by simp [invFun_prime_field_point_apply]

private theorem three_le_card_prime_field_image : 3 ≤ (Finset.univ.map (primePointEmbedding (K := K) p)).card := by
  rw [map_univ_prime_field_points]
  exact succ_le_succ (Nat.Prime.two_le Fact.out)

private theorem ProjectiveDigitRealization.midpoints_equal_norm_opposite (X : ProjectiveDigitRealization a) : IsEqualNormOppositeFamily (Finset.univ.map (primePointEmbedding p))
    (fun v ↦ X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)) (radialNorm (X.projectivePointFiltration OnePoint.infty)) :=
  ⟨by simpa [invFun_prime_field_point_apply] using fun _ _ ↦ X.projective_point_filtrations_opposite,
    by simpa [invFun_prime_field_point_apply] using fun s ↦ X.norm_midpoint_eq_of_points s infty⟩

end NodeProfiles
theorem projective_norm_eq_support_norm (z : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z = radialNorm (complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) fun v ↦ z (Function.invFun (primePointEmbedding p) v)) := (norm_projective_support_eq_section_norm
        p _ _ infty).symm

theorem projective_line_norm_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) =
    RankedSubspaceSystem.subspaceRank A)
    (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ RankedSubspaceSystem.mapFiltration φ h (z s)) = primeFieldSectionNorm z := by simp [primeFieldSectionNorm, primeFieldSection, projective_conv_map_hom, rank_hom_filtration_norm]

theorem projective_line_norm_gl (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ z (γ • s)) =
    primeFieldSectionNorm z := by
  classical
  let A := γ.map (algebraMap (ZMod p) K)
  let f := primePointEmbedding (K := K) p
  have hf s : A • f s = f (γ • s) := (OnePoint.map_smul _ γ s).symm
  unfold primeFieldSectionNorm primeFieldSection
  rw [← projective_conv_gl_action p _ _ _ A, norm_projective_conv_eq p _ _ _ infty, map_eq_image, image_comm hf,
    image_univ_of_surjective (MulAction.surjective γ), ← map_eq_image]
  apply congrArg radialNorm
  apply projective_conv_congr_nodes
  intro v hv
  obtain ⟨s, -, rfl⟩ := mem_map.1 hv
  rw [show A⁻¹ • f s = f (γ⁻¹ • s) by rw [inv_smul_eq_iff, hf, smul_inv_smul]]
  simp [f, invFun_prime_field_point_apply]

theorem projective_line_norm_prime_smul (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ (p : ℝ≥0) • z s) = p * primeFieldSectionNorm z := by
  unfold primeFieldSectionNorm primeFieldSection
  rw [norm_projective_conv_eq p _ _ _ (inverseIterate p 1 infty), ← pow_one (p : ℝ≥0), projective_conv_prime_nodes_smul]
  simp [radial_norm_smul]

theorem ProjectiveDigitRealization.star_norm_eq_projective_line_norm (X : ProjectiveDigitRealization a) : X.S = primeFieldSectionNorm X.projectivePointFiltration := by simp [S, star, primeFieldSectionNorm]

theorem ProjectiveDigitRealization.is_sharp_star_iff_star_norm_eq (X : ProjectiveDigitRealization a) : X.IsSharpStar ↔ X.S = (p - 1) * radialNorm (X.projectivePointFiltration
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem projective_line_norm_le_reduction (hM : M.totalValuation = 1) (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (z : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z ≤ primeFieldSectionNorm fun s ↦ d.actOnFiltration2 (z s) := norm_conv_le_norm_conv_map p _ _ _ d _

theorem projective_norm_le_add_sum_dist (hM : M.totalValuation = 1) (z z' : OnePoint (ZMod p) → M.F) :
    primeFieldSectionNorm z ≤ primeFieldSectionNorm z' + ∑ s, dist (z s) (z' s) := by
  unfold primeFieldSectionNorm radialNorm
  refine (dist_triangle _ (primeFieldSection z' infty) _).trans ?_
  rw [add_comm, ← sum_map_prime_field_univ (K := K)]
  gcongr
  apply dist_projective_conv_le

/-- Equal squared norms and common off-diagonal pairings bound the square of the prime-field section norm. -/
theorem projective_norm_sq_le_constant_gram (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, radialNorm
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → conePairing (z s) (z s') = t) : primeFieldSectionNorm z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine section_norm_sq_le_of_constant_gram map_univ_prime_field_points (Nat.Prime.pos Fact.out) ?_ ?_ _
  all_goals simpa [invFun_prime_field_point_apply]

/-- Convolving all tests with a common compatible orthogonal direction increases the squared norm by its squared norm times the squared point count. -/
theorem projective_norm_sq_box_common_shift (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration
    n n')
    (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s)) (h0 : ∑ s, conePairing (z s) n = 0) :
    primeFieldSectionNorm (fun s ↦ z s ⊞₂ n) ^ 2 = primeFieldSectionNorm z ^ 2 + (p + 1) ^ 2 * radialNorm n ^ 2 := by
  simpa [primeFieldSectionNorm, primeFieldSection, standard_triple_card,
    invFun_prime_field_point_apply, h0] using
    section_norm_sq_box_opposite_smul h
      (N := univ.map (primePointEmbedding p)) (fun v _ ↦ hk (invFun (primePointEmbedding p) v))
      (fun _ ↦ 1) (fun _ ↦ 0) infty

/-- An equal-norm opposite family attaining the prime-field section bound vanishes in section norm under the stated rescaling. -/
theorem projective_norm_rescale_eq_zero (hM : M.totalValuation = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → ValuedFiltration.IsOppositeFiltration (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, radialNorm (z s) = n) (h : (p - 1) * n ≤ primeFieldSectionNorm z) : primeFieldSectionNorm (fun s ↦ (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [projective_norm_eq_support_norm]
  refine IsEqualNormOppositeFamily.rescale_support_norm_eq_zero_of_sharp (n := n) ?_ three_le_card_prime_field_image ?_ ?_
  · constructor <;> simpa [invFun_prime_field_point_apply]
  · norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm]; exact h
  · rw [map_univ_prime_field_points]; push_cast; field_simp

namespace ProjectiveDigitRealization
variable {X Y Z L : ProjectiveDigitRealization a} (hM : M.totalValuation = 1)
include hM
theorem star_smul_input_eq (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp [star, projective_point_filtration_smul]

theorem norm_star_eq_star_norm_smul (X : ProjectiveDigitRealization a) (l : ℝ≥0) (t) : radialNorm (X.star l t) = (l • X).S := by
  rw [star_smul_input_eq hM]
  apply norm_projective_conv_eq

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp [ProjectiveDigitRealization.star, h.projectivePointFiltration]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg radialNorm (h.star hM 1 _)

theorem star_embedding_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) (l t) : (X.mapAlongEmbedding i).star l t = i.actOnFiltration2 (X.star l t)
    := by
  simp only [star, primeFieldSection, map_embedding_projective_point, EquivariantRankEmbedding.actOnFiltration2, ← map_filtration_smul, projective_conv_map_hom]

theorem star_norm_embedding_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).S = X.S := by simp [S, star_embedding_eq hM, EquivariantRankEmbedding.actOnFiltration2, rank_hom_filtration_norm]

theorem star_norm_dual_eq (X : ProjectiveDigitRealization a) : X.dual_isDominated.S = X.S := by
  obtain ⟨γ, h⟩ := exists_gl_dual_projective_point (K := K) (p := p)
  simp [star_norm_eq_projective_line_norm, funext (h X), projective_line_norm_gl]

theorem star_norm_reindex_eq (X : ProjectiveDigitRealization a) (ι) : (X.transportData ι).S = X.S := by
  obtain ⟨g, h⟩ := exists_act_eq_reindex_midpoint (a := a) ι
  simp [star_norm_eq_projective_line_norm, funext (h X)]
  exact projective_line_norm_hom _ _ _

theorem star_norm_le_of_reduction {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : d.RelatesRealizations X X') : X.S ≤ X'.S := by
  simp [star_norm_eq_projective_line_norm, funext h.projectivePointFiltration]
  exact projective_line_norm_le_reduction hM d.toRankPreservingSubspaceMorphism _

/-- The squared norm of the vector-line section splits into the stated basis norm term and the squared star norm. -/
theorem vector_line_norm_sq_eq_star_add (X : ProjectiveDigitRealization a) : X.thetaSeries = (p + 1) ^ 2 * radialNorm (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  unfold thetaSeries vectorLineSection
  rw [funext fun s ↦ (X.point_box_half_plane_eq_components s).1.symm]
  change primeFieldSectionNorm _ ^ 2 = _
  push_cast [projective_norm_sq_box_common_shift hM _ (X.plane_filtrations_are_opposite.smul _)
    (fun s ↦ X.plane_filtrations_are_opposite.is_split_along_scale_pair
      ((realizations_compatible_self X).plane_parallel_set_contains_point_data s).1 _)
    (sum_eq_zero fun s _ ↦ X.midpoint_inner_half_direction_eq_zero s),
    ← star_norm_eq_projective_line_norm, radial_norm_smul, mul_pow, direction_norm_sq_eq_two_mul]
  ring

theorem star_norm_le_prime_sub_one_mul (X : ProjectiveDigitRealization a) : X.S ≤ (p - 1) * radialNorm (X.projectivePointFiltration OnePoint.infty) := by
  rw [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm]
  convert X.midpoints_equal_norm_opposite.support_norm_le_card_sub_two_mul
    (le_of_succ_le three_le_card_prime_field_image) using 1
  norm_num [standard_triple_card, ← sub_sub_eq_add_sub]

/-- The star norm increases by at most the projective point count times the distance between the midpoint filtrations. -/
theorem star_norm_le_add_midpoint_dist (X Y : ProjectiveDigitRealization a) : X.S ≤ Y.S + (p + 1) * dist (X.projectivePointFiltration OnePoint.infty) (Y.projectivePointFiltration
    OnePoint.infty) := by
  simpa [star_norm_eq_projective_line_norm, dist_midpoint_eq_of_points X Y _ infty,
    sum_const, standard_triple_card, nsmul_eq_mul] using
    projective_norm_le_add_sum_dist hM X.projectivePointFiltration Y.projectivePointFiltration

theorem star_norm_prime_smul (X : ProjectiveDigitRealization a) : ((p : ℝ≥0) • X).S = p * X.S := by simp [star_norm_eq_projective_line_norm, funext (projective_point_filtration_smul _ X), projective_line_norm_prime_smul]

omit [IsAlgClosed K] hM in
/-- For compatible families the squared distance between the scaled midpoints is given by their norms and pairing. -/
theorem scaled_midpoint_dist_sq_eq (h : AreCompatibleRealizations X L) : scaledMidpointDistance X L ^ 2 =
    ((p + 1) ^ 2 * radialNorm (X.f 0) ^ 2 - 4 * (p + 1) * basisVectorPairing X L + 4 * radialNorm (L.f 0) ^ 2) / 2 := by
  push_cast [scaledMidpointDistance, dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_smul,
    mul_pow, midpoint_norm_sq, h.inner_midpoint_eq_half_of_compatible]
  ring

theorem IsSharpStar.rescaled_sharp_star_norm_zero (h : L.IsSharpStar) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [star_norm_eq_projective_line_norm, funext (projective_point_filtration_smul _ L)]
  refine projective_norm_rescale_eq_zero hM _ (fun _ _ ↦ L.projective_point_filtrations_opposite)
    (L.norm_midpoint_eq_of_points · infty)
    ?_
  rw [← star_norm_eq_projective_line_norm]
  exact h.ge

/-- The star norm is bounded by the distance to the suitably scaled midpoint of a sharp family. -/
theorem star_norm_le_scaled_midpoint_dist (X : ProjectiveDigitRealization a) (h : L.IsSharpStar) : X.S ≤ scaledMidpointDistance X L := by
  refine (star_norm_le_add_midpoint_dist hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.rescaled_sharp_star_norm_zero hM, zero_add, projective_point_filtration_smul, scaledMidpointDistance,
    ← NNReal.coe_natCast, ← NNReal.coe_one, ← NNReal.coe_add, ← dist_scale_cone_points, _root_.smul_smul]
  field_simp

theorem is_sharp_star_of_le (h : (p - 1) * radialNorm (X.projectivePointFiltration OnePoint.infty) ≤ X.S) : X.IsSharpStar :=
    le_antisymm (star_norm_le_prime_sub_one_mul hM X) h

theorem is_sharp_star_of_sq_le (h : (p - 1) ^ 2 * radialNorm (X.projectivePointFiltration OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.IsSharpStar := by
  apply is_sharp_star_of_le hM
  apply le_of_pow_le_pow_left₀ two_ne_zero (dist_nonneg)
  rwa [mul_pow]

open Classical in
/-- Recovers the filtration from its restriction to three projective points under the stated compatibility conditions. -/
theorem IsSharpStar.recoverAtThreePoints (h : X.IsSharpStar) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    projectiveConv p (T.map (primePointEmbedding p)) (fun v ↦ X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s) = X.projectivePointFiltration s := by
  obtain ⟨w, hw⟩ := X.midpoints_equal_norm_opposite.exists_extremizer_of_support_bound three_le_card_prime_field_image
    (by norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm, ← star_norm_eq_projective_line_norm]; exact h.ge)
  have hs := map_subset_map (f := primePointEmbedding (K := K) p) |>.2 (subset_univ T)
  rw [← eval_projective_support_eq_section, (hw.mono hs).projective_support_eq_smul_extremizer
    (X.midpoints_equal_norm_opposite.mono hs) (by simp [hT])]
  norm_num [hT]
  rw [hw.evaluationFiber, invFun_prime_field_point_apply]
  · simp
  · exact X.norm_midpoint_eq_of_points _ _

theorem IsSharpStar.congr (h : X.IsSharpStar) (e : Eqv X Y) : Y.IsSharpStar := by
  unfold IsSharpStar at *
  rwa [← Eqv.star hM e, ← e.projectivePointFiltration]

theorem is_sharp_star_prime_smul_iff : ((p : ℝ≥0) • X).IsSharpStar ↔ X.IsSharpStar := by
  simp [is_sharp_star_iff_star_norm_eq, star_norm_prime_smul hM, projective_point_filtration_smul, radial_norm_smul,
    mul_left_comm ((p : ℝ) - 1) p, (Fact.out : p.Prime).ne_zero]

theorem IsSharpStar.is_sharp_star_prime_zpow_smul (h : X.IsSharpStar) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsSharpStar := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out)
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, digit_realization_one_smul]
  | succ n ih =>
    rwa [zpow_add_one₀ hp, mul_comm, ← digit_realization_smul_smul, is_sharp_star_prime_smul_iff hM]
  | pred n ih =>
    apply (is_sharp_star_prime_smul_iff hM).1
    rwa [digit_realization_smul_smul, mul_comm, ← zpow_add_one₀ hp, sub_add_cancel]

theorem is_sharp_star_zero_smul (X : ProjectiveDigitRealization a) : ((0 : ℝ≥0) • X).IsSharpStar := by simp [IsSharpStar, star, primeFieldSection, projective_point_filtration_smul, projective_conv_zero, radial_norm_zero]

theorem IsSharpStar.realization_le_of_tendsto {X : ℕ → ProjectiveDigitRealization a} (h : ∀ n, (X n).IsSharpStar)
    (hf : Tendsto (fun n ↦ (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n ↦ (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.IsSharpStar := by
  have hd := squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_midpoint_le_half_add_dist (X n) Y infty)
    (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2)
  refine is_sharp_star_of_le hM (le_of_tendsto_of_tendsto' (((tendsto_iff_dist_tendsto_zero.2 hd).dist tendsto_const_nhds).const_mul _)
    (by simpa using (hd.const_mul ((p : ℝ) + 1)).const_add Y.S) fun n ↦ (h n).ge.trans (star_norm_le_add_midpoint_dist hM _ _))

theorem IsSharpStar.preserves_extremality {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : X.IsSharpStar) (hd : d.RelatesRealizations X X') :
    X'.IsSharpStar := by
  refine is_sharp_star_of_le (d.toRankPreservingSubspaceMorphism.totalValuation.trans hM) ?_
  rw [hd.projectivePointFiltration, EquivariantRankMorphism.actOnFiltration2, morphism_filtration_norm]
  exact h.ge.trans (star_norm_le_of_reduction hM hd)

theorem is_sharp_star_embedding_iff (i : EquivariantRankEmbedding a b) : (X.mapAlongEmbedding i).IsSharpStar ↔ X.IsSharpStar := by simp [is_sharp_star_iff_star_norm_eq, star_norm_embedding_eq hM, map_embedding_projective_point,
    EquivariantRankEmbedding.actOnFiltration2, rank_hom_filtration_norm]

theorem IsSharpStar.dual_isDominated (h : X.IsSharpStar) : X.dual_isDominated.IsSharpStar := by
  obtain ⟨γ, g⟩ := exists_gl_dual_projective_point (K := K) (p := p)
  rwa [is_sharp_star_iff_star_norm_eq, star_norm_dual_eq hM, g, X.norm_midpoint_eq_of_points _ infty]

theorem IsSharpStar.transportData (h : X.IsSharpStar) (ι) : (X.transportData ι).IsSharpStar := by
  obtain ⟨g, hg⟩ := exists_act_eq_reindex_midpoint (a := a) ι
  rwa [is_sharp_star_iff_star_norm_eq, star_norm_reindex_eq hM, hg, SubspaceSystemAction.actOnFiltration2,
    rank_hom_filtration_norm]

theorem IsSharpStar.joinVal (h : IsRealizationBox X Y Z) (h0 : basisVectorPairing X Y = 0) (hX : X.IsSharpStar) (hY : Y.IsSharpStar) :
    Z.IsSharpStar := by
  have ex (W : ProjectiveDigitRealization a) (hw : W.IsSharpStar) :=
    W.midpoints_equal_norm_opposite.exists_extremizer_of_support_bound three_le_card_prime_field_image
      (by norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← projective_norm_eq_support_norm, ← star_norm_eq_projective_line_norm]; exact hw.ge)
  obtain ⟨_, hx⟩ := ex X hX
  obtain ⟨_, hy⟩ := ex Y hY
  apply is_sharp_star_of_sq_le hM
  convert (hx.support_box_norm_sq_ge_of_orthogonal hy X.midpoints_equal_norm_opposite Y.midpoints_equal_norm_opposite three_le_card_prime_field_image fun _ _ _ _ ↦ h.1.cross_pairing_eq_zero_of_orthogonal h0 _ _) using 1
  all_goals norm_num [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm, standard_triple_card, ← sub_sub_eq_add_sub, h.projectivePointFiltration, radial_norm_sq_box, h.1.cross_pairing_eq_zero_of_orthogonal h0]

theorem IsSharpStar.selectedGradedLayers (h : IsRealizationBox X Y Z) (h0 : basisVectorPairing X Y = 0) (integerNodeProjectiveConv : Z.IsSharpStar) : X.IsSharpStar := by
  have key : primeFieldSectionNorm (fun s ↦ X.projectivePointFiltration s ⊞₂ Y.projectivePointFiltration s) ^ 2 ≤
      primeFieldSectionNorm X.projectivePointFiltration ^ 2 + _ := section_box_norm_sq_le_of_orthogonal hM
    Y.midpoints_equal_norm_opposite (le_of_succ_le three_le_card_prime_field_image)
    (fun _ _ _ _ ↦ h.1.cross_pairing_eq_zero_of_orthogonal h0 _ _) infty
  norm_num [standard_triple_card, ← sub_sub_eq_add_sub, ← funext h.projectivePointFiltration, ← star_norm_eq_projective_line_norm, (is_sharp_star_iff_star_norm_eq Z).1 integerNodeProjectiveConv,
    mul_pow, h.projectivePointFiltration, radial_norm_sq_box, h.1.cross_pairing_eq_zero_of_orthogonal h0] at key
  exact is_sharp_star_of_sq_le hM (by linarith)

/-- A lower bound on the projective line squared norm implies that the star norm attains its upper bound. -/
theorem is_sharp_star_of_line_norm_sq_ge (h : (p ^ 2 + 1) * radialNorm (X.f 0) ^ 2 ≤ X.thetaSeries) : X.IsSharpStar := by
  apply is_sharp_star_of_sq_le hM
  rw [midpoint_norm_sq]
  nlinarith [vector_line_norm_sq_eq_star_add hM X]

theorem HasSharpStarComparison.preserves_extremality {d : EquivariantRankMorphism a b} {P : ProjectiveDigitRealization a} {X' P' : ProjectiveDigitRealization b} (h : HasSharpStarComparison X P) (hX :
    d.RelatesRealizations X X')
    (hP : d.RelatesRealizations P P') : HasSharpStarComparison X' P' := by
  have hP' := h.conv_triple_eq_self.preserves_extremality hM hP
  refine ⟨(hX.compat_of_isDominated hP h.compat).1, hP', le_antisymm
    (star_norm_le_scaled_midpoint_dist (d.toRankPreservingSubspaceMorphism.totalValuation.trans hM) X' hP') ?_⟩
  refine le_trans ?_ (h.eq.symm.trans_le (star_norm_le_of_reduction hM hX))
  simp only [scaledMidpointDistance, hX.projectivePointFiltration, hP.projectivePointFiltration,
    EquivariantRankMorphism.actOnFiltration2, ← filtration_morphism_smul]
  simpa using d.toRankPreservingSubspaceMorphism.lipschitz_filtration_morphism.dist_le_mul _ _

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.EquivariantFiltrationGeometry
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : SubspaceSystemAction Γ M) (g : Γ)
theorem inner_group_act_eq (x y : M.F) : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y
theorem norm_group_act_eq (x : M.F) : radialNorm (a.actOnFiltration2 g x) = radialNorm x := rank_hom_filtration_norm _ _ x
theorem group_act_box (x y : M.F) : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y := map_filtration_convolution _ _ x y
theorem generated_subspace_action_smul_apply (t : ℝ≥0) (x : M.F) : a.actOnFiltration2 g (t • x) = t • a.actOnFiltration2 g x := map_filtration_smul _ _ t x
theorem mean_group_act_eq (x : M.F) : (a.actOnFiltration2 g x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _ x
theorem group_act_preserves_compatibility {x y z : M.F} (h : ValuedFiltration.IsSplitAlongFiltration x y z) :
    ValuedFiltration.IsSplitAlongFiltration (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) (a.actOnFiltration2 g z) := (isometric_hom_preserves_convolution _ _).2 h

end Action

/-- A vector and covector with evaluation one can simultaneously be obtained from the first basis vector and its coordinate functional. -/
theorem exists_act_basis_and_dual {v : DigitVector p} {ψ : DigitCovector p} (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v ∧ contragredientAction g (coordinateCovector p 0) = ψ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
/-- A nonzero vector admits a permitted covector evaluating to one on it. -/
theorem exists_dual_eval_eq_one {v : DigitVector p} (statusFlagWeight : v ≠ 0) : ∃ ψ : DigitCovector p, IsFiniteNonzeroCovector p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem exists_renaming_weightedCopies_move {v : DigitVector p} (statusFlagWeight : v ≠ 0) : ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := exists_dual_eval_eq_one statusFlagWeight
  exact (exists_act_basis_and_dual hψ h).imp fun _ ↦ And.left
theorem exists_common_covering_system {u v : DigitVector p} {φ ψ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ contragredientAction g (coordinateCovector p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
/-- A normalized covector and an independent kernel vector determine a group element with the stated images of two basis vectors and a coordinate covector. -/
theorem exists_act_basis_pair_and_dual {j v : DigitVector p} {ψ : DigitCovector p} (hj : j ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ contragredientAction g (coordinateCovector p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := exists_finite_biorthogonal_covectors ![j, v] hind
  exact exists_common_covering_system (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
/-- Distinct projective points give representatives that are images of the first two basis vectors under a single group element. -/
theorem exists_act_basis_projective_pair {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = projectiveDigitVector s ∧ g.1 (e p 1) = projectiveDigitVector t := by
  have z : ∀ r, projectiveDigitCovector r (projectiveDigitVector (p := p) r) = 0 := fun r ↦ projective_covector_eval_eq_zero_iff.2 rfl
  have hs : projectiveDigitCovector t (projectiveDigitVector (p := p) s) ≠ 0 := fun h' ↦ h (projective_covector_eval_eq_zero_iff.1 h').symm
  have ht : projectiveDigitCovector s (projectiveDigitVector (p := p) t) ≠ 0 := fun h' ↦ h (projective_covector_eval_eq_zero_iff.1 h')
  exact (exists_common_covering_system (u := projectiveDigitVector s) (v := projectiveDigitVector t)
    ((projective_covector_is_finite t).smul (inv_ne_zero hs)) ((projective_covector_is_finite s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h ↦ ⟨h.1, h.2.1⟩
theorem reindex_vector_ne_zero (ι : ℕ ↪ ℕ) {v : DigitVector p} (statusFlagWeight : v ≠ 0) : embedDigitVector ι v ≠ 0 :=
  (map_ne_zero_iff _ (embed_digit_vector_injective ι)).2 statusFlagWeight
theorem zero_not_mem_shift_range : 0 ∉ Set.range succIndexEmbedding := fun ⟨n, hn⟩ ↦ by simp at hn
@[simp] theorem act_swap_basis_vector (i j n : ℕ) : (finitaryBasisSwap p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  finitary_permutation_apply_basis _ _ n
@[simp] theorem dual_act_swap_coord (i j n : ℕ) :
    contragredientAction (finitaryBasisSwap p i j) (coordinateCovector p n) = coordinateCovector p (Equiv.swap i j n) := finitary_perm_action_coordinate_covector _ _ n

variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} (G : ProjectiveDigitRealization a)
theorem act_reindex_vector_filtration (g : finitaryDigitAutomorphisms p) {v} (statusFlagWeight : v ≠ 0) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.F (embedDigitVector succIndexEmbedding v)) = G.F (embedDigitVector succIndexEmbedding (g.1 v)) := by
  rw [G.vector_equivariant _ _ (reindex_vector_ne_zero succIndexEmbedding statusFlagWeight), reindex_finitary_apply_embed]
theorem act_reindex_dual_filtration (g : finitaryDigitAutomorphisms p) {ψ} (hψ : IsFiniteNonzeroCovector p ψ) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.H (embedDigitCovector succIndexEmbedding ψ)) = G.H (embedDigitCovector succIndexEmbedding (contragredientAction g ψ)) :=
  (G.covector_equivariant _ _ (hψ.embedDigitCovector succIndexEmbedding)).trans (congrArg G.H (embed_covector_action succIndexEmbedding g ψ))
theorem act_shifted_basis_filtration (g : finitaryDigitAutomorphisms p) (i : ℕ) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.f (i + 1)) = G.F (embedDigitVector succIndexEmbedding (g.1 (e p i))) := by
  simpa only [embed_digit_vector_basis, succ_index_embedding_apply] using act_reindex_vector_filtration G g (digit_basis_vector_ne_zero (p := p) i)
theorem act_shifted_basis_dual_filtration (g : finitaryDigitAutomorphisms p) (i : ℕ) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.h (i + 1)) = G.H (embedDigitCovector succIndexEmbedding (contragredientAction g (coordinateCovector p i))) := by
  simpa only [embed_coordinate_covector, succ_index_embedding_apply] using act_reindex_dual_filtration G g (coordinate_covector_is_finite (p := p) i)
theorem shifted_action_fixes_first_vector_step (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.f 0) = G.f 0 :=
  (G.vector_equivariant _ _ (digit_basis_vector_ne_zero 0)).trans (congrArg G.F (reindex_finitary_fixes_basis_off_range succIndexEmbedding g zero_not_mem_shift_range))
theorem shifted_action_fixes_first_dual_step (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (G.h 0) = G.h 0 :=
  (G.covector_equivariant _ _ (coordinate_covector_is_finite 0)).trans (congrArg G.H (reindex_finitary_fixes_covector_off_range succIndexEmbedding g zero_not_mem_shift_range))
theorem is_opposite_basis_filtrations (i : ℕ) : ValuedFiltration.IsOppositeFiltration (G.f i) (G.h i) := G.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)
theorem shifted_filtrations_opposite_of_eval_ne {v : DigitVector p} {ψ : DigitCovector p} (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ v ≠ 0) :
    ValuedFiltration.IsOppositeFiltration (G.F (embedDigitVector succIndexEmbedding v)) (G.H (embedDigitCovector succIndexEmbedding ψ)) := G.reversed_directions_are_opposite (hψ.embedDigitCovector succIndexEmbedding) (by rwa [embed_covector_apply_embed_vector])
theorem shifted_vector_filtration_normalize {v : DigitVector p} {ψ : DigitCovector p} (h : ψ v ≠ 0) :
    G.F (embedDigitVector succIndexEmbedding ((ψ v)⁻¹ • v)) = G.F (embedDigitVector succIndexEmbedding v) := by
  rw [map_smul, G.vector_smul_invariant _ _ (inv_ne_zero h)]
theorem basis_filtration_compatible_off_index {i j : ℕ} (h : i ≠ j) : G.IsParallelToDigitBasis i (G.f j) :=
  G.realizations_compatible_self.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (digit_basis_vector_ne_zero j) (.inl (by simp [h]))
theorem _root_.Shukta.DigitFiltrations.ProjectiveDigitRealization.AreCompatibleRealizations.dual_filtration_compatible_off_index {X : ProjectiveDigitRealization a} (hc : X.AreCompatibleRealizations G)
    {i j : ℕ} (h : j ≠ i) : G.IsParallelToDigitBasis i (X.h j) :=
  hc.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (coordinate_covector_is_finite j) (.inl (by simp [h]))
/-- A constant pairing along infinitely many compatible indexed tests must vanish. -/
theorem pairing_eq_zero_of_const_on_subsequence (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.IsParallelToDigitBasis (ι i) ξ)
    (ht : ∀ i, conePairing ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := pairing_lower_bound_nonpos_of_growth (fun n ↦ (G.reindexed_basis_sum_norm_sq ι n).2.le) fun i ↦ by
    rw [cone_pairing_comm, ht]
  have down : -t ≤ 0 := pairing_lower_bound_nonpos_of_growth (fun n ↦ (G.reindexed_basis_sum_norm_sq ι n).1.le) fun i ↦ by
    linarith [(is_opposite_basis_filtrations G (ι i)).pairing_opposite_eq_neg (hk i), ht i, cone_pairing_comm ξ (G.f (ι i))]
  linarith

end Shukta.DigitFiltrations.EquivariantFiltrationGeometry
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.EquivariantEmbeddingLemmas
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

section Hom
variable {Γ : Type} [Group Γ] {a : SubspaceSystemAction Γ M} {b : SubspaceSystemAction Γ N} (i : EquivariantRankEmbedding a b)
theorem isometry_equivariant_embedding : Isometry i.actOnFiltration2 := isometry_rank_hom_filtration_map _ _
theorem dist_equivariant_embedding (x y : M.F) : dist (i.actOnFiltration2 x) (i.actOnFiltration2 y) = dist x y := (isometry_equivariant_embedding i).dist_eq x y
theorem inner_embedding_eq (x y : M.F) : conePairing (i.actOnFiltration2 x) (i.actOnFiltration2 y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y
theorem radial_norm_act_on_filtration_eq (x : M.F) : radialNorm (i.actOnFiltration2 x) = radialNorm x := rank_hom_filtration_norm _ _ x
theorem embedding_filtration_box (x y : M.F) : i.actOnFiltration2 (x ⊞₂ y) = i.actOnFiltration2 x ⊞₂ i.actOnFiltration2 y := map_filtration_convolution _ _ x y
theorem embedding_filtration_smul (t : ℝ≥0) (x : M.F) : i.actOnFiltration2 (t • x) = t • i.actOnFiltration2 x := map_filtration_smul _ _ t x
theorem mean_embedding_eq (x : M.F) : (i.actOnFiltration2 x).slopeMoment = x.slopeMoment := isometric_hom_map_mean_eq _ _ x
theorem embedding_filtration_truncate (A : ℝ≥0) (x : M.F) : i.actOnFiltration2 (x.truncateRange A) = (i.actOnFiltration2 x).truncateRange A := map_filtration_truncate _ _ A x
theorem dist_embedding_truncate_eq (A : ℝ≥0) (x : M.F) : dist (i.actOnFiltration2 x) ((i.actOnFiltration2 x).truncateRange A) = dist x (x.truncateRange A) := by
  rw [← embedding_filtration_truncate, dist_equivariant_embedding]
end Hom

variable {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
theorem prime_field_section_norm_map (i : EquivariantRankEmbedding a b) (z : OnePoint (ZMod p) → M.F) : primeFieldSectionNorm (fun s ↦ i.actOnFiltration2 (z s)) = primeFieldSectionNorm z :=
  projective_line_norm_hom _ _ z
theorem vector_line_section_embedding (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).vectorLineSection = i.actOnFiltration2 X.vectorLineSection := by
  simp [ProjectiveDigitRealization.vectorLineSection, primeFieldSection, EquivariantRankEmbedding.actOnFiltration2, projective_conv_map_hom]
theorem vector_line_norm_sq_embedding (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).thetaSeries = X.thetaSeries := by
  simp [ProjectiveDigitRealization.thetaSeries, vector_line_section_embedding, radial_norm_act_on_filtration_eq]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem embedding_opposite_direction_eq (i : EquivariantRankEmbedding a b) (X : ProjectiveDigitRealization a) : (X.mapAlongEmbedding i).V' = i.actOnFiltration2 X.V' :=
  (embedding_filtration_box i _ _).symm
end Shukta.DigitFiltrations.EquivariantEmbeddingLemmas
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization
def integratedDegreeDefect (x x' z : M.F) : ℝ := -(conePairing z x + conePairing z x')
structure ApproximateProjectiveFiltration (X : ProjectiveDigitRealization a) (ε : ℝ) where
  H : DigitVector p → M.F
  covector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) j, j ≠ 0 → a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (H j) = H (g.1 j)
  covector_smul_invariant : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).truncateRange A) ≤ dist X.vectorLineSection (X.vectorLineSection.truncateRange A) + ε
  norm : |radialNorm (H (e p 0)) - radialNorm X.vectorLineSection| ≤ ε
  mean : |(H (e p 0)).slopeMoment| ≤ ε
  pairCompatibility : ∀ i ≤ 2, integratedDegreeDefect (X.f i) (X.h i) (H (e p 0)) ≤ ε
  basis_pairing_sum_error_le : |conePairing (H (e p 0)) (X.f 0) + conePairing (H (e p 0)) (X.f 1) - (p + 1) * radialNorm (X.f 0) ^ 2| ≤ ε
  proj_plane_conv_norm_sq_le : (p ^ 2 + p + 1) * (X.thetaSeries - p * radialNorm (X.f 0) ^ 2) ≤
    primeFieldSectionNorm (fun s ↦ H (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace ApproximateProjectiveFiltration
variable {X : ProjectiveDigitRealization a} {ε : ℝ} (Φ : ApproximateProjectiveFiltration X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := sequenceCenter fun n ↦ Φ.H (e p n)
/-- Convolves the average basis filtration with the indicated multiple of the first dual filtration. -/
def adjustedBasisAverage : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := conePairing Φ.H₀ (X.f 0) - (p + 1) * radialNorm (X.f 0) ^ 2 / 2
def IsParallelCompatible (G : ProjectiveDigitRealization a) (η : ℝ) : Prop := ∀ i ≤ 2, integratedDegreeDefect (G.f i) (G.h i) Φ.H₀ ≤ η
/-- On compatible tests, the distinguished filtration pairs at least as strongly as the sum over the projective line up to the stated norm error. -/
def HasApproximatePairingLowerBound (η : ℝ) (Z : M.F) : Prop :=
  X.IsParallelToDigitBasis 0 Z → ∑ s, conePairing (X.F (projectiveDigitVector s)) Z - η * radialNorm Z ≤ conePairing Φ.H₀ Z
def ConstraintTerm (η : ℝ) (Y : ProjectiveDigitRealization a) : Prop :=
  X.IsParallelToDigitBasis 0 (Y.f 0) → Y.thetaSeries ≤ X.thetaSeries + 2 * (p + 1) * conePairing Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2
def IsEndomorphismStable (η : ℝ) : Prop :=
  ∀ (N : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) (n n' : N.F),
    ValuedFiltration.IsOppositeFiltration n n' →
    (∀ x, ValuedFiltration.IsSplitAlongFiltration n n' (RankedSubspaceSystem.mapFiltration φ (h Unit) x)) →
    ∑ s, conePairing (RankedSubspaceSystem.mapFiltration φ (h Unit) (X.F (projectiveDigitVector s))) n - η * radialNorm n ≤
      conePairing (RankedSubspaceSystem.mapFiltration φ (h Unit) Φ.H₀) n
theorem is_convergent_basis_average : IsSwapInvariantSequence fun n ↦ Φ.H (e p n) := fun i j ↦
  ⟨a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding (finitaryBasisSwap p i j)), isometry_rank_hom_filtration_map _ _, map_filtration_smul _ _, fun n ↦
    (Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero n)).trans (congrArg Φ.H (finitary_permutation_apply_basis _ _ n))⟩
theorem shifted_action_fixes_basis_average (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.b = Φ.b := by
  refine Φ.is_convergent_basis_average.sequence_center_fixed_of_tail_fixed (isometry_rank_hom_filtration_map _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero n), hn]
theorem shifted_action_fixes_adjusted_average (g : finitaryDigitAutomorphisms p) : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) Φ.adjustedBasisAverage = Φ.adjustedBasisAverage := by
  have hl : a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (X.h 0) = X.h 0 :=
    (X.covector_equivariant _ _ (coordinate_covector_is_finite 0)).trans (congrArg X.H (reindex_finitary_fixes_covector_off_range succIndexEmbedding g (by simp)))
  change RankedSubspaceSystem.mapFiltration _ _ (_ ⊞₂ _) = _
  rw [map_filtration_convolution, map_filtration_smul]
  exact congrArg₂ (· ⊞₂ ·) (Φ.shifted_action_fixes_basis_average g) (congrArg _ hl)

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
open EquivariantEmbeddingLemmas
include hM in
theorem ultralimit_order_comparison (i : EquivariantRankEmbedding a a₂) :
    ∃ Φ' : ApproximateProjectiveFiltration (X.mapAlongEmbedding i) ε, ∀ j, Φ'.H j = i.actOnFiltration2 (Φ.H j) := by
  refine ⟨⟨fun j ↦ i.actOnFiltration2 (Φ.H j), fun g j hj ↦ by rw [← i.filtration_map_commutes_with_action, Φ.covector_equivariant g j hj],
    fun c j hc ↦ congrArg i.actOnFiltration2 (Φ.covector_smul_invariant c j hc), fun A ↦ ?_, ?_, ?_, fun k hk ↦ ?_, ?_, ?_⟩,
    fun _ ↦ rfl⟩
  · rw [vector_line_section_embedding, dist_embedding_truncate_eq, dist_embedding_truncate_eq]; exact Φ.tail A
  · rw [vector_line_section_embedding, radial_norm_act_on_filtration_eq, radial_norm_act_on_filtration_eq]; exact Φ.norm
  · rw [mean_embedding_eq]; exact Φ.mean
  · simpa only [integratedDegreeDefect, ProjectiveDigitRealization.f, ProjectiveDigitRealization.h, map_embedding_vector_apply, map_embedding_covector_apply, inner_embedding_eq] using Φ.pairCompatibility k hk
  · simpa only [ProjectiveDigitRealization.f, map_embedding_vector_apply, inner_embedding_eq, radial_norm_act_on_filtration_eq] using Φ.basis_pairing_sum_error_le
  · simpa only [vector_line_norm_sq_embedding, ProjectiveDigitRealization.f, ProjectiveDigitRealization.h, map_embedding_vector_apply, map_embedding_covector_apply, radial_norm_act_on_filtration_eq, ← embedding_filtration_smul, ← embedding_filtration_box,
      prime_field_section_norm_map] using Φ.proj_plane_conv_norm_sq_le
def map (i : EquivariantRankEmbedding a a₂) : ApproximateProjectiveFiltration (X.mapAlongEmbedding i) ε := (Φ.ultralimit_order_comparison hM i).choose
theorem approx_projective_map_apply (i : EquivariantRankEmbedding a a₂) (j) : (Φ.map hM i).H j = i.actOnFiltration2 (Φ.H j) :=
  (Φ.ultralimit_order_comparison hM i).choose_spec j
theorem approx_projective_barycenter_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).b = i.actOnFiltration2 Φ.b := by
  simp only [ApproximateProjectiveFiltration.b, approx_projective_map_apply]
  exact (Φ.is_convergent_basis_average.isometry_sequence_center (isometry_equivariant_embedding i)).symm
theorem adjusted_basis_average_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).adjustedBasisAverage = i.actOnFiltration2 Φ.adjustedBasisAverage := by
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage, ApproximateProjectiveFiltration.adjustedBasisAverage, approx_projective_barycenter_map, embedding_filtration_box, embedding_filtration_smul]; rfl
theorem approx_projective_signature_map (i : EquivariantRankEmbedding a a₂) : (Φ.map hM i).sig = i.actOnFiltration2 Φ.sig := by
  rw [ApproximateProjectiveFiltration.sig, ApproximateProjectiveFiltration.sig, ApproximateProjectiveFiltration.H₀, ApproximateProjectiveFiltration.H₀, approx_projective_map_apply, embedding_opposite_direction_eq, embedding_filtration_box, embedding_filtration_smul]
theorem approx_projective_pairing_bound_map (i : EquivariantRankEmbedding a a₂) {G η} (h : Φ.IsParallelCompatible G η) :
    (Φ.map hM i).IsParallelCompatible (G.mapAlongEmbedding i) η := fun k hk ↦ by
  simpa only [integratedDegreeDefect, ApproximateProjectiveFiltration.H₀, approx_projective_map_apply, ProjectiveDigitRealization.f, ProjectiveDigitRealization.h, map_embedding_vector_apply, map_embedding_covector_apply, inner_embedding_eq] using h k hk

end ApproximateProjectiveFiltration
def ApproximateProjectiveFiltration.IsDiscriminantCoprimePrime {X : ProjectiveDigitRealization a₂} (Φ : ApproximateProjectiveFiltration X 0) (i : EquivariantRankEmbedding a a₂) : Prop :=
  (∀ Z, Φ.HasApproximatePairingLowerBound 0 (i.actOnFiltration2 Z)) ∧ ∀ Y : ProjectiveDigitRealization a, Φ.ConstraintTerm 0 (Y.mapAlongEmbedding i)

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
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime]
theorem inv_prime_pow_ne_zero (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 := by
  simp [(Fact.out : p.Prime).ne_zero]
/-- Chooses an integral cell approximating an opposite pair at the given prime-power scale, shift, and cutoff. -/
def primePowerGridCell {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : PolynomialFiltrations.IntegralOppositePair M :=
  (exists_common_cell_realization h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose
def gradedSlice (e : PolynomialFiltrations.IntegralOppositePair M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
/-- A cell is assembled from a family of cells when both filtrations agree with the prescribed component on each graded piece of the splitting cell. -/
structure IsCellwiseAssembly (e c : PolynomialFiltrations.IntegralOppositePair M) (cs : ℤ → PolynomialFiltrations.IntegralOppositePair M) : Prop where
  pairwise_split : ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ gradedSlice e m = (cs m).z.step t ⊓ gradedSlice e m ∧
    c.z'.step t ⊓ gradedSlice e m = (cs m).z'.step t ⊓ gradedSlice e m
/-- Each pair is opposite and both filtrations in the second pair are compatible with the first pair. -/
structure AreCompatibleOppositePairs (α α' β β' : M.F) : Prop where
  first_pair_opposite : ValuedFiltration.IsOppositeFiltration α α'
  second_pair_opposite : ValuedFiltration.IsOppositeFiltration β β'
  pairwise_split : ValuedFiltration.IsSplitAlongFiltration α α' β ∧ ValuedFiltration.IsSplitAlongFiltration α α' β'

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
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (e : PolynomialFiltrations.IntegralOppositePair M) {S T : M.Sub Unit}

/-- The integer indices from the negative cell radius through the positive cell radius. -/
def cellGradeIndices (e : PolynomialFiltrations.IntegralOppositePair M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem image_finset_sup_le_of_each_le (u : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).endomorphismImage u ≤ T) : SubspaceSystem.Sub.endomorphismImage u (s.sup A) ≤ T :=
  (SubspaceSystem.Sub.endomorphism_image_preimage_gc u).l_le (Finset.sup_le fun m hm ↦ (SubspaceSystem.Sub.endomorphism_image_preimage_gc u).le_u (h m hm))

private theorem idempotent_fixes_image {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (SubspaceSystem.Sub.endomorphismImage f (⊤ : M.Sub Unit)).1) : (fun i ↦ f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i ↦ LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem exists_projection_pythagorean : ∃ π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra,
    (∀ m (S : M.Sub Unit), S ⊓ gradedSlice e m ≤ S.endomorphismImage (π m)) ∧
    (∀ m (S : M.Sub Unit), S.endomorphismImage (π m) ≤ gradedSlice e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ gradedSlice e m → S.endomorphismImage (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ gradedSlice e m' → S.endomorphismImage (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (cellGradeIndices e).sup fun m ↦ S.endomorphismImage (π m)) ∧
    ∀ S : M.Sub Unit, ValuedFiltration.IsSplitElement e.z e.z' S ↔ ∀ m, S.endomorphismImage (π m) ≤ S := by
  obtain ⟨π, idem, mul_eq_zero_of_ne, sum, integerMatrixSubspaceImage, -, -, pairwise_split⟩ := e.exists_idempotent_of_opposite_steps
  have hGradeProjectionRange : ∀ m, SubspaceSystem.Sub.endomorphismImage (π m) ⊤ = gradedSlice e m := integerMatrixSubspaceImage
  have mem : ∀ m x, x ∈ (gradedSlice e m).1 → x ∈ (SubspaceSystem.Sub.endomorphismImage (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx ↦ by rwa [hGradeProjectionRange]
  refine ⟨π, fun m S x hx ↦ ⟨x, hx.1, idempotent_fixes_image (idem m) (mem m x hx.2)⟩,
    fun m S ↦ (SubspaceSystem.Sub.endomorphism_image_mono _ le_top).trans (hGradeProjectionRange m).le, fun m S hS ↦ ?_,
    fun m m' S hmm hS ↦ ?_, fun S ↦ ?_, pairwise_split⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i ↦ (π m).1 (x i)) ∈ S.1
    rwa [idempotent_fixes_image (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine SubspaceSystem.Sub.mem_subspace_bot_iff.2 (funext fun i ↦ ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (mul_eq_zero_of_ne m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.endomorphismImage (∑ m ∈ s, π m) ≤ s.sup fun m ↦ S.endomorphismImage (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [SubspaceSystem.Sub.endomorphism_image_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (SubspaceSystem.Sub.endomorphism_image_add_le_sup _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ cellGradeIndices e, π m = 1 from sum, SubspaceSystem.Sub.endomorphism_image_one] using key (cellGradeIndices e)

variable {e}
/-- A subspace compatible with a cell is the join of its intersections with all the cell grades. -/
theorem eq_sup_inf_cell_grades (hS : ValuedFiltration.IsSplitElement e.z e.z' S) :
    S = (cellGradeIndices e).sup fun m ↦ S ⊓ gradedSlice e m := by
  obtain ⟨π, -, integerMatrixSubspaceImage, -, -, cover, pairwise_split⟩ := exists_projection_pythagorean e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ ↦ le_inf ((pairwise_split S).1 hS m)
    (integerMatrixSubspaceImage m S))) (Finset.sup_le fun m _ ↦ inf_le_left)

section GradeSubspaceJoins
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ gradedSlice e m)
include hA
theorem sup_grades_inf_grade_eq_ite (m : ℤ) : s.sup A ⊓ gradedSlice e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, mul_eq_zero_of_ne, -, -⟩ := exists_projection_pythagorean e
  refine le_antisymm ((sub m _).trans (image_finset_sup_le_of_each_le _ s fun k hk ↦ ?_)) ?_
  · by_cases hIndexEq : k = m
    · subst hIndexEq; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (mul_eq_zero_of_ne m k _ (Ne.symm hIndexEq) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem subspace_le_grade_compatible (m : ℤ) : ValuedFiltration.IsSplitElement e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, mul_eq_zero_of_ne, -, pairwise_split⟩ := exists_projection_pythagorean e
  refine (pairwise_split _).2 fun k ↦ ?_
  by_cases hIndexEq : k = m
  · exact hIndexEq ▸ self k _ (hA k)
  · exact (mul_eq_zero_of_ne k m _ hIndexEq (hA m)).trans bot_le

theorem sup_grade_subspaces_compatible : ValuedFiltration.IsSplitElement e.z e.z' (s.sup A) :=
  e.opposite_pairs.parallel_subspace_finset_sup s fun m _ ↦ subspace_le_grade_compatible hA m

theorem val_sup_grade_subspaces_eq_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using sup_grades_inf_grade_eq_ite s hA a)
    have := ContinuousValuedLattice.val_sup_add_val_inf (A a) (s.sup A)
    rw [meet, NormalizedCompleteValuedLattice.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end GradeSubspaceJoins

theorem sup_cell_grades_eq_top (e : PolynomialFiltrations.IntegralOppositePair M) : (cellGradeIndices e).sup (gradedSlice e) = ⊤ := by
  simpa using (eq_sup_inf_cell_grades e.opposite_pairs.top_mem_parallel_subspaces).symm

theorem cell_grade_eq_bot_of_not_mem {m : ℤ} (hm : m ∉ cellGradeIndices e) : gradedSlice e m = ⊥ := by
  simpa [sup_cell_grades_eq_top, hm] using sup_grades_inf_grade_eq_ite (cellGradeIndices e) (fun k ↦ le_refl (gradedSlice e k)) m

theorem val_eq_sum_val_inf_cell_grades (hS : ValuedFiltration.IsSplitElement e.z e.z' S) :
    val S = ∑ m ∈ cellGradeIndices e, val (S ⊓ gradedSlice e m) :=
  (congrArg val (eq_sup_inf_cell_grades hS)).trans (val_sup_grade_subspaces_eq_sum _ fun m ↦ inf_le_right)

theorem eq_of_inf_cell_grades_eq (hS : ValuedFiltration.IsSplitElement e.z e.z' S) (hT : ValuedFiltration.IsSplitElement e.z e.z' T)
    (h : ∀ m ∈ cellGradeIndices e, S ⊓ gradedSlice e m = T ⊓ gradedSlice e m) : S = T :=
  (eq_sup_inf_cell_grades hS).trans ((Finset.sup_congr rfl h).trans (eq_sup_inf_cell_grades hT).symm)

/-- Forms the complement of the chosen cell grade by joining all the other grades. -/
def cellGradeComplement (e : PolynomialFiltrations.IntegralOppositePair M) (m : ℤ) : M.Sub Unit := ((cellGradeIndices e).erase m).sup (gradedSlice e)

theorem cell_grade_inf_complement_eq_bot (e : PolynomialFiltrations.IntegralOppositePair M) (m : ℤ) : gradedSlice e m ⊓ cellGradeComplement e m = ⊥ := by
  simpa [cellGradeComplement, inf_comm] using sup_grades_inf_grade_eq_ite ((cellGradeIndices e).erase m) (fun k ↦ le_refl (gradedSlice e k)) m

theorem eq_inf_grade_sup_inf_complement (hS : ValuedFiltration.IsSplitElement e.z e.z' S) (m : ℤ) :
    S = (S ⊓ gradedSlice e m) ⊔ (S ⊓ cellGradeComplement e m) := by
  refine le_antisymm ((eq_sup_inf_cell_grades hS).le.trans (Finset.sup_le fun k hk ↦ ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases hIndexEq : k = m
  · exact hIndexEq ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := gradedSlice e) (Finset.mem_erase.2 ⟨hIndexEq, hk⟩))).trans
      le_sup_right

theorem cell_grade_compatible_with_pair {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hz : ValuedFiltration.IsSplitAlongFiltration n n' e.z)
    (hz' : ValuedFiltration.IsSplitAlongFiltration n n' e.z') (m : ℤ) : ValuedFiltration.IsSplitElement n n' (gradedSlice e m) :=
  (h.is_split_element_sup_inf (hz _) (hz' _)).2

theorem cell_grade_complement_compatible {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (hz : ValuedFiltration.IsSplitAlongFiltration n n' e.z)
    (hz' : ValuedFiltration.IsSplitAlongFiltration n n' e.z') (m : ℤ) : ValuedFiltration.IsSplitElement n n' (cellGradeComplement e m) :=
  h.parallel_subspace_finset_sup _ fun k _ ↦ cell_grade_compatible_with_pair h hz hz' k

/-- The pairing of a compatible subspace with a compatible filtration is the sum of its pairings on the graded components. -/
theorem inner_single_step_eq_sum_grades (hS : ValuedFiltration.IsSplitElement e.z e.z' S) {x : M.F} (hx : ValuedFiltration.IsSplitAlongFiltration e.z e.z' x) :
    conePairing (ValuedFiltration.unitStep S) x = ∑ m ∈ cellGradeIndices e, conePairing (ValuedFiltration.unitStep (S ⊓ gradedSlice e m)) x := by
  simp only [ValuedFiltration.pairing_unit_step_eq_integral_val_inf]
  rw [← integral_finsetSum _ fun m _ ↦ ValuedFiltration.integrable_centered_val_inf_step _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, val_eq_sum_val_inf_cell_grades (e.opposite_pairs.is_split_element_sup_inf hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [inf_right_comm]
  · split_ifs
    exacts [val_eq_sum_val_inf_cell_grades hS, Finset.sum_const_zero.symm]

theorem inner_single_step_eq_of_inf_steps_eq {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    conePairing (ValuedFiltration.unitStep S) x = conePairing (ValuedFiltration.unitStep S) y := by
  simp only [ValuedFiltration.pairing_unit_step_eq_integral_val_inf, inf_comm S, h]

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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

/-- A cell is obtained by bounded rounding after scaling and shifting one side of an opposite pair while preserving compatible subspaces. -/
structure IsScaledGridCell (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : PolynomialFiltrations.IntegralOppositePair M) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration n n'
  range : c.R = R
  z : c.z = truncateToIntegralFiltration R ((κ • n).translateLevels θ)
  preserves_compatible_subspaces : ∀ S, ValuedFiltration.IsSplitElement n n' S → ValuedFiltration.IsSplitElement c.z c.z' S
/-- An opposite pair admits a bounded integral cell at any nonzero scale and chosen shift, preserving compatibility of subspaces. -/
theorem exists_scaled_shifted_grid_cell {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, IsScaledGridCell n n' κ θ R c := by
  obtain ⟨c, hR, hz, hk⟩ := exists_common_cell_realization h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem is_prime_power_grid_cell (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : IsScaledGridCell n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (primePowerGridCell p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (exists_common_cell_realization h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
/-- A top and valuation preserving order map commutes with bounded rounding of a scaled and shifted filtration. -/
theorem map_bounded_round_smul_shift (f : M.Sub Unit →o N.Sub Unit) (statusFlagWeight ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : ValuedFiltration.mapValuationPreserving f statusFlagWeight ht (truncateToIntegralFiltration R ((κ • n).translateLevels θ)) =
      truncateToIntegralFiltration R ((κ • ValuedFiltration.mapValuationPreserving f statusFlagWeight ht n).translateLevels θ) := by
  rw [truncateToIntegralFiltration, truncateToIntegralFiltration, ← ValuedFiltration.map_valuation_preserving_smul]
  ext a
  simp only [ValuedFiltration.step_map_valuation_preserving, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_truncate_range, ValuedFiltration.step_translate_levels, apply_ite f, ht,
    ValuedFiltration.map_bot_of_val_preserving f statusFlagWeight]
namespace IsScaledGridCell
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : PolynomialFiltrations.IntegralOppositePair M} (h : IsScaledGridCell n n' κ θ R c)
include h
theorem pairwise_split {x} (hx : ValuedFiltration.IsSplitAlongFiltration n n' x) : ValuedFiltration.IsSplitAlongFiltration c.z c.z' x := fun a ↦ h.preserves_compatible_subspaces _ (hx a)
theorem pairCompatibility : ValuedFiltration.IsSplitAlongFiltration n n' c.z ∧ ValuedFiltration.IsSplitAlongFiltration n n' c.z' :=
  h.opposite_pairs.parallel_set_reciprocal_of_opposites c.opposite_pairs (h.pairwise_split h.opposite_pairs.is_split_along_opposite_left) (h.pairwise_split h.opposite_pairs.is_split_along_opposite_right)
theorem grid_cell_compatible_with_common_pair {u u'} (hu : ValuedFiltration.IsOppositeFiltration u u') (h₁ : ValuedFiltration.IsSplitAlongFiltration u u' n) (h₂ : ValuedFiltration.IsSplitAlongFiltration u u' n') :
    ValuedFiltration.IsSplitAlongFiltration u u' c.z ∧ ValuedFiltration.IsSplitAlongFiltration u u' c.z' :=
  (fun k ↦ hu.parallel_set_reciprocal_of_opposites c.opposite_pairs (h.pairwise_split k.1) (h.pairwise_split k.2)) (h.opposite_pairs.parallel_set_reciprocal_of_opposites hu h₁ h₂)
theorem opposite_grid_side_unique {y} (hy : ValuedFiltration.IsOppositeFiltration c.z y) (hk : ValuedFiltration.IsSplitAlongFiltration n n' y) : c.z' = y :=
  (c.opposite_pairs.opposite_eq_of_mem_parallel_set hy (h.pairwise_split hk)).symm
theorem grid_step_is_extreme_or_source_step (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, truncateToIntegralFiltration, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_truncate_range]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [ValuedFiltration.step_translate_levels, ValuedFiltration.smul_filtration_step hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem dist_le_of_near_minimizers (hM : M.totalValuation = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncateRange ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncateRange ϱ) + 2 / κ := by
  have hm : Shukta.totalValuation (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).translateLevels θ).truncateRange R) ≤ 1 := by
    have := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) one_pos (((κ • n).translateLevels θ).truncateRange R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← truncateToIntegralFiltration, ← h.z] at this
  have hc : (κ • n).truncateRange R = κ • n.truncateRange ϱ := by rw [hR, ValuedFiltration.truncate_smul_mul_eq hκ]
  have l := (ValuedFiltration.lipschitzWith_truncate_range (L := M.Sub Unit) R).dist_le_mul ((κ • n).translateLevels θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).translateLevels θ).truncateRange R) ((κ • n).truncateRange R) (κ • n)
  rw [NNReal.coe_one, one_mul, ValuedFiltration.dist_translate_self_of_total_val_one hm, hc] at l
  rw [hc, MetricCone.dist_scale_cone_points] at t
  refine ⟨?_, ((c.opposite_pairs.smul κ⁻¹).dist_eq_scaled_dist h.opposite_pairs (h.opposite_pairs.is_split_along_smul h.pairCompatibility.2 κ⁻¹)
    fun a ↦ (h.pairwise_split h.opposite_pairs.is_split_along_opposite_left a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, MetricCone.dist_scale_cone_points, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.truncateRange ϱ) n] at this
    linarith
end IsScaledGridCell

section GradedFiltrationAssembly
variable (e : PolynomialFiltrations.IntegralOppositePair M) {x : ℤ → M.F} {R : ℕ}
/-- Uniformly integrally bounded filtrations can be assembled into a compatible filtration with the prescribed steps on each grade. -/
private theorem exists_filtration_assembled_on_grades (hx : ∀ m, IsBoundedIntegralFiltration (x m) R) : ∃ y : M.F, IsBoundedIntegralFiltration y R ∧
    ValuedFiltration.IsSplitAlongFiltration e.z e.z' y ∧ ∀ m t, y.step t ⊓ gradedSlice e m = (x m).step t ⊓ gradedSlice e m := by
  set s : ℝ → M.Sub Unit := fun a ↦ (cellGradeIndices e).sup fun m ↦ gradedSlice e m ⊓ (x m).step a
  have hAssembledStepVal : ∀ a, val (s a) = ∑ m ∈ cellGradeIndices e, val (gradedSlice e m ⊓ (x m).step a) :=
    fun a ↦ val_sup_grade_subspaces_eq_sum _ fun _ ↦ inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha ↦ (Finset.sup_congr rfl fun m _ ↦ by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (sup_cell_grades_eq_top e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha ↦ (Finset.sup_eq_bot_iff _ _).2 fun m _ ↦
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a ↦ Finset.sup_congr rfl fun m _ ↦ by
    rw [(hx m).1 a]
  refine ⟨ValuedFiltration.ofSubspaceFamily s (ValuedFiltration.is_filtration_of_summed_val_bounds (fun j : cellGradeIndices e ↦ x j)
    (fun a b hab ↦ Finset.sup_mono_fun fun m _ ↦ inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a ↦ sup_grade_subspaces_compatible (cellGradeIndices e) fun m ↦ inf_le_left, fun m t ↦ ?_⟩
  · simp only [Finset.sum_coe_sort (cellGradeIndices e) fun m ↦ val ((x m).step a) - val ((x m).step b)]
    rw [hAssembledStepVal, hAssembledStepVal, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ ↦ ContinuousValuedLattice.val_inf_increment_le _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (cellGradeIndices e) fun m ↦ val ((x m).step a)]
    rw [hAssembledStepVal]
    exact Finset.sum_le_sum fun m _ ↦ ContinuousValuedLattice.val_le_val_of_le inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ cellGradeIndices e) ↦
      ContinuousValuedLattice.val_inf_increment_le (gradedSlice e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← hAssembledStepVal] at this
    simp only [inf_top_eq] at this
    rw [← val_sup_grade_subspaces_eq_sum _ fun _ ↦ le_rfl, sup_cell_grades_eq_top] at this
    simp only [Finset.sum_coe_sort (cellGradeIndices e) fun m ↦ totalValuation (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [sup_grades_inf_grade_eq_ite (cellGradeIndices e) (A := fun m ↦ gradedSlice e m ⊓ (x m).step t) (fun m ↦ inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [cell_grade_eq_bot_of_not_mem hm, inf_bot_eq]
/-- Cells compatible with a fixed splitting cell and uniformly bounded in radius can be assembled grade by grade. -/
theorem exists_cellwise_assembly (cs : ℤ → PolynomialFiltrations.IntegralOppositePair M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (cs m).z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' (cs m).z') :
    ∃ c, IsCellwiseAssembly e c cs := by
  obtain ⟨y, hy, hFiltrationCompatibility, projectiveDenominator⟩ := exists_filtration_assembled_on_grades e fun m ↦ (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hAssembledOppositeSteps⟩ := exists_filtration_assembled_on_grades e fun m ↦ (cs m).second_filtration_is_integral.mono (hR m)
  have opposite_pairs : ValuedFiltration.IsOppositeFiltration y y' := by
    refine ValuedFiltration.is_opposite_of_inf_bot_and_mean_nonneg (fun a b hab ↦ ?_) ?_
    · refine eq_of_inf_cell_grades_eq (e.opposite_pairs.is_split_element_sup_inf (hFiltrationCompatibility a) (ky' b)).2 (ValuedFiltration.bot_mem_parallel_subspaces _ _)
        fun m _ ↦ ?_
      rw [bot_inf_eq, inf_inf_distrib_right, projectiveDenominator, hAssembledOppositeSteps, ← inf_inf_distrib_right,
        (cs m).opposite_pairs.step_inf_filtrations hab, bot_inf_eq]
    · rw [← ValuedFiltration.pairing_unit_step_top_eq_moment, ← ValuedFiltration.pairing_unit_step_top_eq_moment, inner_single_step_eq_sum_grades e.opposite_pairs.top_mem_parallel_subspaces hFiltrationCompatibility,
        inner_single_step_eq_sum_grades e.opposite_pairs.top_mem_parallel_subspaces ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ ↦ ?_).ge
      have hCellwiseCompatibility := (cs m).opposite_pairs.parallel_set_reciprocal_of_opposites e.opposite_pairs (hk m).1 (hk m).2
      rw [top_inf_eq, inner_single_step_eq_of_inf_steps_eq (projectiveDenominator m), inner_single_step_eq_of_inf_steps_eq (hAssembledOppositeSteps m)]
      exact cell_grade_compatible_with_pair (cs m).opposite_pairs hCellwiseCompatibility.1 hCellwiseCompatibility.2 m
  exact ⟨⟨y, y', R, opposite_pairs, hy⟩, ⟨hFiltrationCompatibility, ky'⟩, fun m t ↦ ⟨projectiveDenominator m t, hAssembledOppositeSteps m t⟩⟩
end GradedFiltrationAssembly
/-- Shifts the two cell filtrations by opposite integers and increases the radius by the absolute value of the shift. -/
def shiftGridCell (c : PolynomialFiltrations.IntegralOppositePair M) (k : ℤ) : PolynomialFiltrations.IntegralOppositePair M :=
  ⟨c.z.translateLevels k, c.z'.translateLevels (-k), c.R + k.natAbs, c.opposite_pairs.translateLevels k, c.int.translateLevels k⟩
theorem shift_cell_preserves_compatibility {c : PolynomialFiltrations.IntegralOppositePair M} {n n' : M.F}
    (h : ValuedFiltration.IsSplitAlongFiltration n n' c.z ∧ ValuedFiltration.IsSplitAlongFiltration n n' c.z') (k : ℤ) :
    ValuedFiltration.IsSplitAlongFiltration n n' (shiftGridCell c k).z ∧ ValuedFiltration.IsSplitAlongFiltration n n' (shiftGridCell c k).z' :=
  ⟨fun a ↦ h.1 (a - k), fun a ↦ h.2 (a - -k)⟩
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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {A B : M.Sub Unit}

/-- Both cells are compatible with the subspace and their corresponding filtration steps agree after intersecting with it. -/
structure CellsAgreeOnSubspace (A : M.Sub Unit) (c c' : PolynomialFiltrations.IntegralOppositePair M) : Prop where
  pairwise_split : ValuedFiltration.IsSplitElement c.z c.z' A
  second_cell_compatible : ValuedFiltration.IsSplitElement c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace CellsAgreeOnSubspace
variable {c c' : PolynomialFiltrations.IntegralOppositePair M} (h : CellsAgreeOnSubspace A c c')
include h
theorem symm : CellsAgreeOnSubspace A c' c := ⟨h.second_cell_compatible, h.pairwise_split, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : CellsAgreeOnSubspace A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.pairwise_split.smul _, h.second_cell_compatible.smul _, fun t ↦ ?_, fun t ↦ ?_⟩ <;>
    simp only [PolynomialFiltrations.IntegralOppositePair.smul, ValuedFiltration.smul_filtration_step hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedGradedFamily M} (hApproximationComparison : 𝔟 ≤ .const A)
include hg hApproximationComparison
private theorem graded_piece_inf_eq_of_cells_agree {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.shiftedMeet g c.z R j ⊓ A = 𝔟.shiftedMeet g c'.z R j ⊓ A := by
  have hCoordinateImageBound : 𝔟.jetFiber g (2 * R + 1) ≤ coordinateProduct fun _ ↦ A :=
    (SaturatedGradedFamily.jet_fiber_mono hApproximationComparison g _).trans (SaturatedGradedFamily.jet_fiber_const A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.jetFiber g (2 * R + 1) ⊓ coordinateProduct Z).map (tensorFunctional K (2 * R + 1) j) ≤ A := fun Z ↦ by
    refine SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 (inf_le_left.trans (hCoordinateImageBound.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [tensorFunctional]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold SaturatedGradedFamily.shiftedMeet; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 hCoordinateImageBound, inf_assoc, inf_assoc, coordinate_product_inf, coordinate_product_inf]
  simp only [inf_comm A, h.z]

private theorem specialization_le_of_radius_eq (hR : c.R = c'.R) : 𝔟.gradedJetEvaluation g c ≤ 𝔟.gradedJetEvaluation g c' := by
  refine iSup_le fun ⟨j, hj⟩ ↦ le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((SaturatedGradedFamily.cell_specialization_mono c hApproximationComparison).trans_eq
    ((SaturatedGradedFamily.cell_specialization_const hg c A).trans (c.associated_graded_eq_of_compatible h.pairwise_split)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.graded_piece_inf_eq_of_cells_agree hg hApproximationComparison (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

/-- Cells agreeing on a subspace give the same specialization of every level family bounded by that constant subspace. -/
theorem specialization_eq_of_cells_agree : 𝔟.gradedJetEvaluation g c = 𝔟.gradedJetEvaluation g c' := by
  let c₁ : PolynomialFiltrations.IntegralOppositePair M := ⟨c.z, c.z', max c.R c'.R, c.opposite_pairs, c.int.mono (le_max_left _ _)⟩
  let c₂ : PolynomialFiltrations.IntegralOppositePair M := ⟨c'.z, c'.z', max c.R c'.R, c'.opposite_pairs, c'.int.mono (le_max_right _ _)⟩
  have h₁ : CellsAgreeOnSubspace A c₁ c₂ := ⟨h.pairwise_split, h.second_cell_compatible, h.z, h.z'⟩
  rw [← SaturatedGradedFamily.cell_specialization_congr hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← SaturatedGradedFamily.cell_specialization_congr hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.specialization_le_of_radius_eq hg hApproximationComparison rfl) (h₁.symm.specialization_le_of_radius_eq hg hApproximationComparison rfl)

end CellsAgreeOnSubspace

private theorem det_fin_two_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by simp [projective_chart_det_eq_one]

variable [Infinite K] {Λ : IsAdmissibleReindexing K} (j : ℕ) (s : OnePoint K)

private theorem exists_near_generator_from_level (x : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ContinuousValuedLattice.valuationDistance x (CompletedSubspaceFamily.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, hApproximationComparison, tendsto_of_approximation⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, CompletedSubspaceFamily.gen Λ (f + n) 𝔞 ha = CompletedSubspaceFamily.gen Λ f 𝔟 hApproximationComparison := fun n ↦
    n.rec ⟨𝔟, hApproximationComparison, rfl⟩ fun n ⟨𝔞, ha, e⟩ ↦ ⟨_, _, (CompletedSubspaceFamily.gen_pull_succ_eq (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (CompletedSubspaceFamily.family_dist_le_iff_pointwise _ _ _).2 tendsto_of_approximation⟩

private theorem const_family_eq_gen_const (A : M.Sub Unit) (f : ℕ) : CompletedSubspaceFamily.constantLift Λ A = CompletedSubspaceFamily.gen Λ f (.const A)
    (SaturatedGradedFamily.const_family_bounded_zero_defect A).1 := CompletedSubspaceFamily.ext fun _ ↦ (SaturatedGradedFamily.evaluation_fiber_const A _).symm

private theorem cell_order_map_const_eq_of_compatible {c : PolynomialFiltrations.IntegralOppositePair M} (h : ValuedFiltration.IsSplitElement c.z c.z' A) :
    CompletedSubspaceFamily.cellSpecializationOrderMap j s c (CompletedSubspaceFamily.constantLift Λ A) = A := by
  rw [const_family_eq_gen_const A j]
  exact (CompletedSubspaceFamily.cell_specialization_order_map_gen j s c 0 _ _).trans
    ((SaturatedGradedFamily.cell_specialization_const (det_fin_two_ne_zero _) _ A).trans ((c.smul _).associated_graded_eq_of_compatible (h.smul _)))

theorem CellsAgreeOnSubspace.cellSpecializationOrderMap {c c' : PolynomialFiltrations.IntegralOppositePair M} (h : CellsAgreeOnSubspace A c c') {y : CompletedSubspaceFamily Λ M} (hy : y ≤ CompletedSubspaceFamily.constantLift Λ A) :
    CompletedSubspaceFamily.cellSpecializationOrderMap j s c y = CompletedSubspaceFamily.cellSpecializationOrderMap j s c' y := by
  refine ContinuousValuedLattice.eq_of_valuation_distance_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ContinuousValuedLattice.valuation_distance_nonneg ..))
  obtain ⟨i, 𝔟, hApproximationComparison, tendsto_of_approximation⟩ := exists_near_generator_from_level j y (half_pos hε)
  obtain ⟨G, hRepresentationEq⟩ : ∃ G, G = CompletedSubspaceFamily.gen Λ (j + i) _ (hApproximationComparison.meet_closed (SaturatedGradedFamily.const_family_bounded_zero_defect A).1) := ⟨_, rfl⟩
  have hG : ContinuousValuedLattice.valuationDistance y G ≤ ε / 2 := by
    rw [hRepresentationEq, CompletedSubspaceFamily.gen_inf_eq _ hApproximationComparison (SaturatedGradedFamily.const_family_bounded_zero_defect A).1, ← const_family_eq_gen_const, ← inf_eq_left.2 hy]
    exact (ContinuousValuedLattice.valuation_distance_inf_inf_le _ _ _).trans tendsto_of_approximation
  have d₁ := ContinuousValuedLattice.valuation_distance_image_le (CompletedSubspaceFamily.cellSpecializationOrderMap j s c).mono (CompletedSubspaceFamily.val_cell_specialization_order_map j s c) y G
  rw [show CompletedSubspaceFamily.cellSpecializationOrderMap j s c G = CompletedSubspaceFamily.cellSpecializationOrderMap j s c' G by
    rw [hRepresentationEq, CompletedSubspaceFamily.cell_specialization_order_map_gen, CompletedSubspaceFamily.cell_specialization_order_map_gen]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).specialization_eq_of_cells_agree (det_fin_two_ne_zero _)
      (SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right)] at d₁
  linarith [ContinuousValuedLattice.valuation_distance_triangle (CompletedSubspaceFamily.cellSpecializationOrderMap j s c y) (CompletedSubspaceFamily.cellSpecializationOrderMap j s c' G) (CompletedSubspaceFamily.cellSpecializationOrderMap j s c' y),
    ContinuousValuedLattice.valuation_distance_comm y G, ContinuousValuedLattice.valuation_distance_image_le (CompletedSubspaceFamily.cellSpecializationOrderMap j s c').mono (CompletedSubspaceFamily.val_cell_specialization_order_map j s c') G y]

/-- Specializing the intersection with a compatible summand equals intersecting the specialization with the summand for a pointwise split family. -/
theorem cell_order_map_inf_const_of_split {c : PolynomialFiltrations.IntegralOppositePair M} (hAB : A ⊓ B = ⊥) (hA : ValuedFiltration.IsSplitElement c.z c.z' A)
    (hB : ValuedFiltration.IsSplitElement c.z c.z' B) {x : CompletedSubspaceFamily Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    CompletedSubspaceFamily.cellSpecializationOrderMap j s c x ⊓ A = CompletedSubspaceFamily.cellSpecializationOrderMap j s c (x ⊓ CompletedSubspaceFamily.constantLift Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := CompletedSubspaceFamily.cellSpecializationOrderMap (Λ := Λ) j s c
  have hSpecializedLeftLe : F (x ⊓ CompletedSubspaceFamily.constantLift Λ A) ≤ A := (F.mono inf_le_right).trans (cell_order_map_const_eq_of_compatible j s hA).le
  have hSpecializedRightLe : F (x ⊓ CompletedSubspaceFamily.constantLift Λ B) ≤ B := (F.mono inf_le_right).trans (cell_order_map_const_eq_of_compatible j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ ↦ by
      have := ContinuousValuedLattice.val_sup_add_val_inf P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), NormalizedCompleteValuedLattice.val_bot, add_zero] at this
  have rayClassCharacterData : val x = val (x ⊓ CompletedSubspaceFamily.constantLift Λ A) + val (x ⊓ CompletedSubspaceFamily.constantLift Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((CompletedSubspaceFamily.tendsto_subspace_inf x _).add (CompletedSubspaceFamily.tendsto_subspace_inf x _)).congr fun t ↦ ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, CompletedSubspaceFamily.val_eval_eq_family_val]
  have hsup : F (x ⊓ CompletedSubspaceFamily.constantLift Λ A) ⊔ F (x ⊓ CompletedSubspaceFamily.constantLift Λ B) = F x := by
    refine ContinuousValuedLattice.eq_of_le_of_val_le (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split hSpecializedLeftLe hSpecializedRightLe, CompletedSubspaceFamily.val_cell_specialization_order_map, CompletedSubspaceFamily.val_cell_specialization_order_map, CompletedSubspaceFamily.val_cell_specialization_order_map, rayClassCharacterData]
  rw [← hsup, sup_inf_assoc_of_le _ hSpecializedLeftLe,
    le_bot_iff.1 ((inf_le_inf_right A hSpecializedRightLe).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

/-- Agreement of two compatible cells on a grade implies agreement of the specialized steps on that grade. -/
theorem specialization_inf_grade_eq {e c c' : PolynomialFiltrations.IntegralOppositePair M} (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (ξ.evaluationFiber t))
    (hc : ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z')
    (hc' : ValuedFiltration.IsSplitAlongFiltration e.z e.z' c'.z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ gradedSlice e m = c'.z.step t ⊓ gradedSlice e m ∧
      c.z'.step t ⊓ gradedSlice e m = c'.z'.step t ⊓ gradedSlice e m) (t : ℝ) :
    (ξ.gradedJetEvaluation j s c).step t ⊓ gradedSlice e m = (ξ.gradedJetEvaluation j s c').step t ⊓ gradedSlice e m := by
  have swapInteriorLabel := c.opposite_pairs.parallel_set_reciprocal_of_opposites e.opposite_pairs hc.1 hc.2
  have hSecondCellReverseCompatibility := c'.opposite_pairs.parallel_set_reciprocal_of_opposites e.opposite_pairs hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ gradedSlice e m) ⊔ ((ξ.step t).1 u ⊓ cellGradeComplement e m) :=
    fun u ↦ eq_inf_grade_sup_inf_complement (hξ u t) m
  have hCellsAgreeOnGrade : CellsAgreeOnSubspace (gradedSlice e m) c c' := ⟨cell_grade_compatible_with_pair c.opposite_pairs swapInteriorLabel.1 swapInteriorLabel.2 m,
    cell_grade_compatible_with_pair c'.opposite_pairs hSecondCellReverseCompatibility.1 hSecondCellReverseCompatibility.2 m, fun u ↦ (h u).1, fun u ↦ (h u).2⟩
  show CompletedSubspaceFamily.cellSpecializationOrderMap j s c (ξ.step t) ⊓ _ = CompletedSubspaceFamily.cellSpecializationOrderMap j s c' (ξ.step t) ⊓ _
  rw [cell_order_map_inf_const_of_split j s (cell_grade_inf_complement_eq_bot e m) hCellsAgreeOnGrade.pairwise_split (cell_grade_complement_compatible c.opposite_pairs swapInteriorLabel.1 swapInteriorLabel.2 m) hx,
    cell_order_map_inf_const_of_split j s (cell_grade_inf_complement_eq_bot e m) hCellsAgreeOnGrade.second_cell_compatible (cell_grade_complement_compatible c'.opposite_pairs hSecondCellReverseCompatibility.1 hSecondCellReverseCompatibility.2 m) hx]
  exact hCellsAgreeOnGrade.cellSpecializationOrderMap j s inf_le_right

/-- Shifting the assembled cells by independent integers on the grades preserves specialization of compatible completed filtrations. -/
theorem specialization_eq_of_cellwise_shifts {e c c' : PolynomialFiltrations.IntegralOppositePair M} {cs : ℤ → PolynomialFiltrations.IntegralOppositePair M} {k : ℤ → ℤ}
    (hc : IsCellwiseAssembly e c cs) (hc' : IsCellwiseAssembly e c' fun m ↦ shiftGridCell (cs m) (k m)) (ξ : CompletedFamilyFiltration Λ M)
    (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (ξ.evaluationFiber t)) (hk : ∀ m, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (cs m).z ∧
      ValuedFiltration.IsSplitAlongFiltration e.z e.z' (cs m).z') : ξ.gradedJetEvaluation j s c' = ξ.gradedJetEvaluation j s c := by
  refine ValuedFiltration.ext (funext fun t ↦ eq_of_inf_cell_grades_eq
    (CompletedFamilyFiltration.filtration_specialization_compatible ξ j s c' e.opposite_pairs hξ hc'.pairwise_split.1 hc'.pairwise_split.2 t)
    (CompletedFamilyFiltration.filtration_specialization_compatible ξ j s c e.opposite_pairs hξ hc.pairwise_split.1 hc.pairwise_split.2 t) fun m _ ↦ ?_)
  rw [specialization_inf_grade_eq j s ξ hξ hc'.pairwise_split (shift_cell_preserves_compatibility hc.pairwise_split (k m)) (fun u ↦
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    CompletedFamilyFiltration.cell_specialization_congr ξ j s c (shiftGridCell c (k m)) (k m) rfl rfl]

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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
open Set ValuedFiltration.Flat

/-- Clamps a real number to the symmetric interval determined by a natural radius and takes the integer floor. -/
def clampedFloor (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem le_clamped_floor_iff {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ clampedFloor R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [clampedFloor, Int.le_floor, le_max_iff, le_min_iff]

theorem clamped_floor_mem_Icc (R : ℕ) (x : ℝ) : clampedFloor R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨le_clamped_floor_iff.2 (.inl (by simp)), ?_⟩
  rw [clampedFloor, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem clamped_floor_eq_floor_of_abs_le {R : ℕ} {x : ℝ} (h : |x| ≤ R) : clampedFloor R x = ⌊x⌋ := by
  rw [clampedFloor, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_clamped_floor (R : ℕ) : Measurable fun x ↦ (clampedFloor R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : ValuedFiltration.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem flat_rep_bounded_round {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω ↦ clampedFloor R (f ω)) (truncateToIntegralFiltration R x) := by
  have hm := (measurable_clamped_floor R).comp (Φ.profile_measurable hx)
  refine flat_rep_of_superlevel_steps hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω ↦ ?_)) fun a ↦ ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (clamped_floor_mem_Icc R (f ω)))
  simp only [truncateToIntegralFiltration, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_truncate_range, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.represents_univ_top.congr ?_; refine (represents_superlevel_step hx _).congr ?_;
    refine Φ.represents_empty_bot.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, le_clamped_floor_iff]

/-- An integer-valued function represents a cell when its superlevel sets and those of its negative represent the two families of steps. -/
structure HasGridCellFlatRepresentation (Φ : ValuedFiltration.Flat (M.Sub Unit) ν) (c : PolynomialFiltrations.IntegralOppositePair M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.RepresentsMeasurableSet {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.RepresentsMeasurableSet {ω | t ≤ -μ ω} (c.z'.step t)

/-- A flat representation of the constituent data gives a representation of the resulting grid cell by an integer-valued function. -/
theorem IsScaledGridCell.has_grid_cell_flat_representation {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : PolynomialFiltrations.IntegralOppositePair M}
    (h : IsScaledGridCell n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω ↦ -f ω) n') :
    HasGridCellFlatRepresentation Φ c fun ω ↦ clampedFloor R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω ↦ clampedFloor R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact flat_rep_bounded_round (ValuedFiltration.Flat.translateLevels (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.profile_measurable hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.opposite_grid_side_unique (ValuedFiltration.Flat.opposite_pairs hz hu) (ValuedFiltration.Flat.pairwise_split hn hn' hu)
  exact ⟨ValuedFiltration.Flat.represents_superlevel_step hz, fun t ↦ hz' ▸ ValuedFiltration.Flat.represents_superlevel_step hu t⟩

variable {e c c' : PolynomialFiltrations.IntegralOppositePair M} {μ φ ψ : Ω → ℤ}
theorem HasGridCellFlatRepresentation.gradedSlice (h : HasGridCellFlatRepresentation Φ e μ) (m : ℤ) : Φ.RepresentsMeasurableSet {ω | μ ω = m} (gradedSlice e m) := by
  refine ((h.z m).meet_closed (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem HasGridCellFlatRepresentation.shift (h : HasGridCellFlatRepresentation Φ c φ) (k : ℤ) : HasGridCellFlatRepresentation Φ (shiftGridCell c k) fun ω ↦ φ ω + k := by
  refine ⟨fun t ↦ (h.z _).congr ?_, fun t ↦ (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

/-- The assembled step represents the superlevel set obtained by choosing the appropriate function on each grade. -/
private theorem represents_assembled_superlevel_set (he : HasGridCellFlatRepresentation Φ e μ) (hμ : ∀ ω, μ ω ∈ cellGradeIndices e) {x : M.F} {xs : ℤ → M.F}
    (hx : ValuedFiltration.IsSplitAlongFiltration e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ gradedSlice e m = (xs m).step t ⊓ gradedSlice e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.RepresentsMeasurableSet {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.RepresentsMeasurableSet {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [eq_sup_inf_cell_grades (hx t), Finset.sup_congr rfl fun m _ ↦ eq m]
  refine (RepresentsMeasurableSet.generated_finset_sup _ fun m _ ↦ (hg m).meet_closed (he.gradedSlice m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ ↦ h₂ ▸ h₁, fun h₁ ↦ ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem IsCellwiseAssembly.has_grid_cell_flat_representation {cs : ℤ → PolynomialFiltrations.IntegralOppositePair M} (h : IsCellwiseAssembly e c cs) (he : HasGridCellFlatRepresentation Φ e μ) (hμ : ∀ ω, μ ω ∈ cellGradeIndices e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, HasGridCellFlatRepresentation Φ (cs m) (φ m)) : HasGridCellFlatRepresentation Φ c fun ω ↦ φ (μ ω) ω :=
  ⟨fun t ↦ represents_assembled_superlevel_set he hμ h.pairwise_split.1 (fun m ↦ (h.eq m t).1) fun m ↦ (hcs m).z t,
    fun t ↦ represents_assembled_superlevel_set he hμ h.pairwise_split.2 (fun m ↦ (h.eq m t).2) fun m ↦ (hcs m).z' t⟩

/-- If the integer representatives of two cells agree outside a measurable set, the specialized step distance is at most four times its measure. -/
theorem HasGridCellFlatRepresentation.specialization_step_dist_le_measure [Infinite K] {Λ : IsAdmissibleReindexing K} (h : HasGridCellFlatRepresentation Φ c φ) (h' : HasGridCellFlatRepresentation Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : CompletedFamilyFiltration Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : ContinuousValuedLattice.valuationDistance ((ξ.gradedJetEvaluation j s c).step a) ((ξ.gradedJetEvaluation j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.exists_subspace_rep_measurable_set hB.compl
  obtain ⟨T, hT⟩ := Φ.exists_subspace_rep_measurable_set hB
  have hT' : Φ.RepresentsMeasurableSet Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.RepresentsMeasurableSet {ω | t ≤ u ω} U → Φ.RepresentsMeasurableSet {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv ↦
    (hU.meet_closed hS).eq_of_same_limit_data ((hV.meet_closed hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.specialization_dist_le_four_mul_rank j s c c' (hS.isCompl_steps_of_atomless_level hT') (fun a ↦ ?_) (fun a ↦ ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω ↦ by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω ↦ by simp [eq ω hω]⟩
  · rw [← RankedSubspaceSystem.lattice_val_eq_subspace_rank, hT.stepBoxUnion_val_eq_measure]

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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
open Set
/-- The pairs of real values for which the shifted floors disagree at the selected subdivision index. -/
private def roundingMismatchSet (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurableSet_rounding_mismatch (J i : ℕ) : MeasurableSet (roundingMismatchSet J i) := by
  have fl : Measurable fun q : ℝ × ℝ ↦ ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem exists_integer_in_mismatch_interval {J i : ℕ} (shift_scale_tendsto_atTop : 0 < J) {q : ℝ × ℝ} (h : q ∈ roundingMismatchSet J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 shift_scale_tendsto_atTop
  set d := (J : ℝ) * (q.1 - q.2)
  have scaledMidpointDistance : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem pairwise_disjoint_rounding_mismatch {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J ↦ roundingMismatchSet J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' ↦ ne ?_
  obtain ⟨k, hk, hk'⟩ := exists_integer_in_mismatch_interval i.pos h
  obtain ⟨l, hl, hl'⟩ := exists_integer_in_mismatch_interval i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | hReverseComparison
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
/-- Outside the rounding mismatch set, the clamped floors agree after applying the stated integer correction. -/
private theorem clamped_floor_shift_eq_of_no_mismatch {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ roundingMismatchSet J i) {m : ℤ} (hm : m = clampedFloor R' (Q * J * (a + b) + 0)) :
    clampedFloor R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clampedFloor R (Q * -b + (i : ℕ) / J) := by
  have shift_scale_tendsto_atTop : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have hScaleNonneg : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg hScaleNonneg (sub_nonneg.2 a₂)) (mul_nonneg hScaleNonneg (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg hScaleNonneg (sub_nonneg.2 b₂)) (mul_nonneg hScaleNonneg (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, clamped_floor_eq_floor_of_abs_le]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 shift_scale_tendsto_atTop.le, mul_nonneg pb.1 shift_scale_tendsto_atTop.le,
      mul_nonneg pa.2 shift_scale_tendsto_atTop.le, mul_nonneg pb.2 shift_scale_tendsto_atTop.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one shift_scale_tendsto_atTop).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [clamped_floor_eq_floor_of_abs_le (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    clamped_floor_eq_floor_of_abs_le (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [roundingMismatchSet, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] {Λ : IsAdmissibleReindexing K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem AreCompatibleOppositePairs.box_opposite_pairs_in_common_flat (H : AreCompatibleOppositePairs α α' β β') : ValuedFiltration.IsOppositeFiltration (α ⊞₂ β) (α' ⊞₂ β') ∧
    ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') α ∧ ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨hForwardGridCompatibility, hSecondReverseCompatibility⟩ := H.second_pair_opposite.parallel_set_reciprocal_of_opposites H.first_pair_opposite H.pairwise_split.1 H.pairwise_split.2
  have par := fun z hz ↦ (H.second_pair_opposite.is_split_along_iff_pairing_sum_zero z).1 hz
  obtain ⟨o, sum⟩ := MetricCone.box_opposite_pairs_in_common_flat H.second_pair_opposite H.first_pair_opposite (par _ hForwardGridCompatibility) (par _ hSecondReverseCompatibility)
  refine ⟨o, (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o _).2 (sum _ (par _ hForwardGridCompatibility) ?_),
    (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o _).2 (sum _ (par _ hSecondReverseCompatibility) ?_)⟩
  exacts [(H.first_pair_opposite.is_split_along_iff_pairing_sum_zero _).1 H.first_pair_opposite.is_split_along_opposite_left, (H.first_pair_opposite.is_split_along_iff_pairing_sum_zero _).1 H.first_pair_opposite.is_split_along_opposite_right]
omit [Infinite K] in
theorem AreCompatibleOppositePairs.prime_grid_directions_compatible (H : AreCompatibleOppositePairs α α' β β') {κ θ R e}
    (he : IsScaledGridCell (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    ValuedFiltration.IsSplitAlongFiltration e.z e.z' (primePowerGridCell p H.first_pair_opposite j τ ϱ).z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' (primePowerGridCell p H.first_pair_opposite j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.box_opposite_pairs_in_common_flat
  obtain ⟨c, c'⟩ := (is_prime_power_grid_cell p H.first_pair_opposite j τ ϱ).grid_cell_compatible_with_common_pair o k k'
  exact ⟨he.pairwise_split c, he.pairwise_split c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : ValuedFiltration.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
/-- The union of the sets where either function exceeds the absolute cutoff. -/
private def tailExceptionalSet (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurableSet_tail_exception (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (tailExceptionalSet a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem tendsto_measure_tail_exception_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ ↦ ν.real (tailExceptionalSet a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (tailExceptionalSet a b) := fun m n hmn ω hω ↦ by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [tailExceptionalSet, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, tailExceptionalSet a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [tailExceptionalSet, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n ↦ (measurableSet_tail_exception ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
/-- The step distance between the assembled cell specialization and the target specialization is bounded by four times the measure of the exceptional set. -/
private theorem grid_step_dist_le_exception_measure (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω ↦ -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω ↦ -b ω) β')
    (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : PolynomialFiltrations.IntegralOppositePair M}
    (he : IsScaledGridCell (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : IsCellwiseAssembly e c fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ContinuousValuedLattice.valuationDistance ((ξ.gradedJetEvaluation j s c).step t) ((ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (tailExceptionalSet a b ϱ ∪
        (fun ω ↦ ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' roundingMismatchSet J i) := by
  set cs := fun m : ℤ ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m ↦ if m ∈ cellGradeIndices e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have hShiftAbsLeMax : ∀ m, (k m).natAbs ≤ (cellGradeIndices e).sup fun m ↦ (k m).natAbs := fun m ↦ by
    by_cases hm : m ∈ cellGradeIndices e
    exacts [Finset.le_sup (f := fun m ↦ (k m).natAbs) hm, by simp [k, hm]]
  have hCellwiseCompatibility := fun m : ℤ ↦ H.prime_grid_directions_compatible (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := exists_cellwise_assembly e (fun m ↦ shiftGridCell (cs m) (k m))
    (fun m ↦ add_le_add (is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).range.le (hShiftAbsLeMax m))
    fun m ↦ shift_cell_preserves_compatibility (hCellwiseCompatibility m) _
  rw [← specialization_eq_of_cellwise_shifts j s hc hc' ξ (fun t ↦ he.pairwise_split (hξ t)) hCellwiseCompatibility]
  have hClampedFloorInGradeRange : ∀ x, clampedFloor (2 * J * (ϱ * p ^ j)) x ∈ cellGradeIndices e := fun x ↦ by
    rw [cellGradeIndices, he.range]; exact clamped_floor_mem_Icc _ x
  have lv := hc'.has_grid_cell_flat_representation (he.has_grid_cell_flat_representation (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω ↦ hClampedFloorInGradeRange _) fun m ↦ ((is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).has_grid_cell_flat_representation ha ha').shift (k m)
  have hOppositeGridRepresentation := (is_prime_power_grid_cell p hβ j ((i : ℕ) / J) ϱ).has_grid_cell_flat_representation hb' (by simpa only [neg_neg] using hb)
  refine lv.specialization_step_dist_le_measure hOppositeGridRepresentation ((measurableSet_tail_exception (Φ.profile_measurable ha) (Φ.profile_measurable hb) ϱ).union
    ((measurableSet_rounding_mismatch J i).preimage (by have := Φ.profile_measurable ha; have := Φ.profile_measurable hb; fun_prop)))
    (fun ω hω ↦ ?_) ξ j s t
  simp only [tailExceptionalSet, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, hClampedFloorInGradeRange, ite_true]; push_cast
  exact clamped_floor_shift_eq_of_no_mismatch (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
/-- For every sufficiently large cutoff and every level, assembled cells can be chosen with total specialization error bounded by the subdivision count times the tolerance. -/
theorem exists_assembled_grid_dist_sum_le (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ cutoffThreshold J : ℕ, 0 < J ∧ ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ (e : PolynomialFiltrations.IntegralOppositePair M) (c : Fin J → PolynomialFiltrations.IntegralOppositePair M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ IsScaledGridCell (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, IsCellwiseAssembly e (c i) fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : ValuedFiltration.IsCompatibleOppositeFamily (fun i : Bool ↦ cond i α β) fun i ↦ cond i α' β' := by
    refine ⟨fun i ↦ by cases i; exacts [H.second_pair_opposite, H.first_pair_opposite], fun i i' ↦ ?_⟩
    cases i <;> cases i'
    exacts [⟨H.second_pair_opposite.is_split_along_opposite_left, H.second_pair_opposite.is_split_along_opposite_right⟩,
      H.second_pair_opposite.parallel_set_reciprocal_of_opposites H.first_pair_opposite H.pairwise_split.1 H.pairwise_split.2, H.pairwise_split,
      ⟨H.first_pair_opposite.is_split_along_opposite_left, H.first_pair_opposite.is_split_along_opposite_right⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_common_flat_of_opposite_families
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((ValuedFiltration.tendsto_dist_truncate_nat ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have hScaledErrorBudget : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) shift_scale_tendsto_atTop
  obtain ⟨cutoffThreshold, hTailBoundEventually⟩ := eventually_atTop.1 ((tendsto_measure_tail_exception_zero (ν := ν) (Φ.profile_measurable ha)
    (Φ.profile_measurable hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨cutoffThreshold, J, Nat.cast_pos.1 hJ₀, fun ϱ hShiftNonneg j ↦ ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_scaled_shifted_grid_cell H.box_opposite_pairs_in_common_flat.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J ↦ exists_cellwise_assembly e
    (fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m ↦ (is_prime_power_grid_cell p H.first_pair_opposite j _ ϱ).range.le) fun m ↦ H.prime_grid_directions_compatible he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J ↦ (fun ω ↦ ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    roundingMismatchSet J i
  have localMetricSpace : ∀ i, MeasurableSet (B i) := fun i ↦
    (measurableSet_rounding_mismatch J i).preimage (by have := Φ.profile_measurable ha; have := Φ.profile_measurable hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ ↦ localMetricSpace i) fun i _ i' _ ne ↦ (pairwise_disjoint_rounding_mismatch ne).preimage _
    rwa [Φ.real_mass_eq_total_rank, show totalValuation (M.Sub Unit) = 1 from hM] at this
  have hPointwiseSpecializationBound : ∀ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i ↦ by
    have d := ValuedFiltration.dist_le_truncation_add_step_error (grid_step_dist_le_exception_measure H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [ValuedFiltration.dist_truncation_eq_of_distribution_eq (ξ.law_cell_specialization_eq j s _), ValuedFiltration.dist_truncation_eq_of_distribution_eq (ξ.law_cell_specialization_eq j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (tailExceptionalSet (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (hTailBoundEventually ϱ hShiftNonneg) _)
    have r := (sqrt_four_mul_le_div_add measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ ↦ hPointwiseSpecializationBound i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at shift_scale_tendsto_atTop; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left hScaledErrorBudget hJ₀.le]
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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}
theorem IsScaledGridCell.exists_ultraproduct_morphism {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : PolynomialFiltrations.IntegralOppositePair M}
    (he : IsScaledGridCell V V' κ θ R e) (hκ : κ ≠ 0) (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)
    (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 V) (d.actOnFiltration2 V')) : ∃ e' : PolynomialFiltrations.IntegralOppositePair N, IsScaledGridCell (d.actOnFiltration2 V) (d.actOnFiltration2 V') κ θ R e' ∧
      e'.z = d.actOnFiltration2 e.z ∧ e'.z' = d.actOnFiltration2 e.z' := by
  obtain ⟨e', hBasisEmbeddingOrPos⟩ := exists_scaled_shifted_grid_cell hd hκ θ R
  have hz : e'.z = d.actOnFiltration2 e.z := by rw [hBasisEmbeddingOrPos.z, he.z]; exact (map_bounded_round_smul_shift _ _ _ R κ θ V).symm
  have hRoundedCompatible := map_parallel_and_pairing_eq d hd he.pairCompatibility.2
  have hip : conePairing (d.actOnFiltration2 e.z) (d.actOnFiltration2 e.z') = conePairing e.z e.z' :=
    ValuedFiltration.mapped_pairing_eq_of_steps_from_chain _ _ _ (by rw [cone_pairing_comm]; exact (hRoundedCompatible.2.1.trans (cone_pairing_comm _ _)).le)
      (he.grid_step_is_extreme_or_source_step hκ)
  have opposite_pairs : ValuedFiltration.IsOppositeFiltration e'.z (d.actOnFiltration2 e.z') := by
    rw [hz]; exact (d.filtration_action_convolution hip).symm.trans ((congrArg d.actOnFiltration2 e.opposite_pairs).trans d.filtration_action_zero2)
  exact ⟨e', hBasisEmbeddingOrPos, hz, hBasisEmbeddingOrPos.opposite_grid_side_unique opposite_pairs hRoundedCompatible.1⟩
/-- Reduction commutes with intersection by the corresponding grade under the stated compatibility conditions. -/
theorem reduction_inf_cell_grade {e : PolynomialFiltrations.IntegralOppositePair M} {e' : PolynomialFiltrations.IntegralOppositePair N} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hR : e'.R = e.R)
    (hz : e'.z = d.actOnFiltration2 e.z) (hz' : e'.z' = d.actOnFiltration2 e.z') {S : M.Sub Unit}
    (hS : ValuedFiltration.IsSplitElement e.z e.z' S)
    (hS' : ValuedFiltration.IsSplitElement e'.z e'.z' (d.gradedTarget Unit S)) {m : ℤ} (hm : m ∈ cellGradeIndices e') :
    d.gradedTarget Unit S ⊓ gradedSlice e' m = d.gradedTarget Unit (S ⊓ gradedSlice e m) := by
  have g := (d.gradedTarget Unit).mono
  have le : ∀ m, d.gradedTarget Unit (S ⊓ gradedSlice e m) ≤ d.gradedTarget Unit S ⊓ gradedSlice e' m := fun m ↦ by
    unfold gradedSlice; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : cellGradeIndices e' = cellGradeIndices e := by rw [cellGradeIndices, cellGradeIndices, hR]
  have sum : ∑ m ∈ cellGradeIndices e, val (d.gradedTarget Unit (S ⊓ gradedSlice e m)) =
      ∑ m ∈ cellGradeIndices e, val (d.gradedTarget Unit S ⊓ gradedSlice e' m) := by
    rw [← hr, ← val_eq_sum_val_inf_cell_grades hS', hr, show val (d.gradedTarget Unit S) = val S from d.preserves_subspace_rank Unit S,
      val_eq_sum_val_inf_cell_grades hS]
    exact Finset.sum_congr rfl fun m _ ↦ d.preserves_subspace_rank Unit _
  exact (ContinuousValuedLattice.eq_of_le_of_val_le (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ ↦ ContinuousValuedLattice.val_le_val_of_le (le m)).1 sum m (hr ▸ hm)).ge).symm
/-- Permuting the family independently on each grade preserves the sum of pairings with a compatible filtration. -/
theorem sum_inner_eq_of_grade_permutations {ι : Type} [Fintype ι] {e : PolynomialFiltrations.IntegralOppositePair M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (x i)) (hy : ∀ i, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (y i))
    (hz : ValuedFiltration.IsSplitAlongFiltration e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ cellGradeIndices e, ∀ t, (x i).step t ⊓ gradedSlice e m = (y (σ m i)).step t ⊓ gradedSlice e m) :
    ∑ i, conePairing (x i) z = ∑ i, conePairing (y i) z := by
  have step : ∀ a, ∑ i, conePairing (ValuedFiltration.unitStep ((x i).step a)) z = ∑ i, conePairing (ValuedFiltration.unitStep ((y i).step a)) z :=
    fun a ↦ by
    simp only [inner_single_step_eq_sum_grades (hx _ a) hz, inner_single_step_eq_sum_grades (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm ↦ ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i ↦ conePairing (ValuedFiltration.unitStep ((y i).step a ⊓ gradedSlice e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [ValuedFiltration.pairing_eq_integral_centered_step (x _), ValuedFiltration.pairing_eq_integral_centered_step (y _)]
  rw [← integral_finsetSum _ fun i _ ↦ ValuedFiltration.integrable_centered_weighted_tail _ _,
    ← integral_finsetSum _ fun i _ ↦ ValuedFiltration.integrable_centered_weighted_tail _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem exists_finitary_perm_agrees_on_prefix {J : ℕ} (shift_scale_tendsto_atTop : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast shift_scale_tendsto_atTop
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i ↦ ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i ↦ ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e ↦ Fin.ext ?_, fun i ↦ ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : IsAdmissibleReindexing K} {α α' β β' : M.F}
/-- For each sufficiently large cutoff, some common shift gives the stated one-sided comparison between the two reduced specialized pairings. -/
theorem exists_shift_reduced_pairing_le_add (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : CompletedFamilyFiltration Λ M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K)
    (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β'))) (z : N.F)
    (hz : ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ cutoffThreshold : ℕ, ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j θ ϱ))) z - ε ≤
        conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p H.first_pair_opposite j θ ϱ))) z := by
  have n0 := radial_norm_nonneg z
  obtain ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, tendsto_of_approximation⟩ := exists_assembled_grid_dist_sum_le (p := p) hM H hβ ξ hξ s (ε := ε / (radialNorm z + 1))
    (div_pos hε (by linarith))
  refine ⟨cutoffThreshold, fun ϱ hShiftNonneg j ↦ ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, spliceConfig, hsum⟩ := tendsto_of_approximation ϱ hShiftNonneg j
  obtain ⟨e', hBasisEmbeddingOrPos, hz₁, hz₂⟩ := he.exists_ultraproduct_morphism hκ d hd
  have ke : ∀ {X}, ValuedFiltration.IsSplitAlongFiltration e.z e.z' X → ValuedFiltration.IsSplitAlongFiltration e'.z e'.z' (d.actOnFiltration2 X) := fun hX ↦ by
    rw [hz₁, hz₂]; exact (map_parallel_and_pairing_eq d (hz₁ ▸ hz₂ ▸ e'.opposite_pairs) hX).1
  have hLeftEndpointFormula : ∀ t, ValuedFiltration.IsSplitAlongFiltration e.z e.z' (ξ.evaluationFiber t) := fun t ↦ he.pairwise_split (hξ t)
  have hForwardGridCompatibility := fun τ ↦ H.prime_grid_directions_compatible (p := p) he j τ ϱ
  have hReducedCellCompatibility := fun {c : PolynomialFiltrations.IntegralOppositePair M} (hc : ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z ∧ ValuedFiltration.IsSplitAlongFiltration e.z e.z' c.z') ↦
    ξ.filtration_specialization_compatible j s c e.opposite_pairs hLeftEndpointFormula hc.1 hc.2
  choose σ hσ hfr using exists_finitary_perm_agrees_on_prefix shift_scale_tendsto_atTop
  have perm := sum_inner_eq_of_grade_permutations (x := fun i ↦ d.actOnFiltration2 (ξ.gradedJetEvaluation j s (c i)))
    (y := fun k : Fin J ↦ d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p H.first_pair_opposite j ((k : ℕ) / J) ϱ)))
    (fun i ↦ ke (hReducedCellCompatibility (spliceConfig i).pairwise_split)) (fun k ↦ ke (hReducedCellCompatibility (hForwardGridCompatibility _))) (hBasisEmbeddingOrPos.pairwise_split hz) hσ fun i m hm t ↦ by
      have gp := fun {c : PolynomialFiltrations.IntegralOppositePair M} hc ↦ reduction_inf_cell_grade d (hBasisEmbeddingOrPos.range.trans he.range.symm) hz₁ hz₂
        (hReducedCellCompatibility (c := c) hc t) (ke (hReducedCellCompatibility hc) t) hm
      rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2, gp (spliceConfig i).pairwise_split, gp (hForwardGridCompatibility _),
        specialization_inf_grade_eq j s ξ hLeftEndpointFormula (spliceConfig i).pairwise_split (hForwardGridCompatibility _)
          (fun t ↦ by simpa only [hfr m i] using (spliceConfig i).eq m t) t]
  have bound : ∀ x y, conePairing (d.actOnFiltration2 x) z ≤ conePairing (d.actOnFiltration2 y) z + radialNorm z * dist y x := fun x y ↦ by
    have := d.lipschitz_filtration_morphism.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [cone_pairing_comm, cone_pairing_comm (d.actOnFiltration2 y)]
    nlinarith [cone_pairing_sub_le_norm_mul_dist z (d.actOnFiltration2 x) (d.actOnFiltration2 y), dist_comm x y]
  have q : radialNorm z * (J * (ε / (radialNorm z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, shift_scale_tendsto_atTop⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ ↦
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast shift_scale_tendsto_atTop)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) ↦
    bound (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) (ξ.gradedJetEvaluation j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem prime_power_grid_cell_forward_eq :
    (primePowerGridCell p h j θ ϱ).z = truncateToIntegralFiltration (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).translateLevels θ) :=
  (is_prime_power_grid_cell p h j θ ϱ).z
theorem compatible_with_prime_grid_of_pair {x} (hx : ValuedFiltration.IsSplitAlongFiltration n n' x) :
    ValuedFiltration.IsSplitAlongFiltration (primePowerGridCell p h j θ ϱ).z (primePowerGridCell p h j θ ϱ).z' x :=
  (is_prime_power_grid_cell p h j θ ϱ).pairwise_split hx
theorem prime_grid_directions_compatible : ValuedFiltration.IsSplitAlongFiltration n n' (primePowerGridCell p h j θ ϱ).z ∧ ValuedFiltration.IsSplitAlongFiltration n n' (primePowerGridCell p h j θ ϱ).z' :=
  (is_prime_power_grid_cell p h j θ ϱ).pairCompatibility
theorem prime_grid_compatible_with_common_pair {u u'} (hu : ValuedFiltration.IsOppositeFiltration u u') (h₁ : ValuedFiltration.IsSplitAlongFiltration u u' n)
    (h₂ : ValuedFiltration.IsSplitAlongFiltration u u' n') :
    ValuedFiltration.IsSplitAlongFiltration u u' (primePowerGridCell p h j θ ϱ).z ∧ ValuedFiltration.IsSplitAlongFiltration u u' (primePowerGridCell p h j θ ϱ).z' :=
  (is_prime_power_grid_cell p h j θ ϱ).grid_cell_compatible_with_common_pair hu h₁ h₂
theorem prime_power_grid_cell_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (h' : ValuedFiltration.IsOppositeFiltration (RankedSubspaceSystem.mapFiltration φ hφ n) (RankedSubspaceSystem.mapFiltration φ hφ n')) :
    (primePowerGridCell p h' j θ ϱ).z = RankedSubspaceSystem.mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z ∧
      (primePowerGridCell p h' j θ ϱ).z' = RankedSubspaceSystem.mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z' := by
  have hz : (primePowerGridCell p h' j θ ϱ).z = RankedSubspaceSystem.mapFiltration φ hφ (primePowerGridCell p h j θ ϱ).z := by
    rw [prime_power_grid_cell_forward_eq, prime_power_grid_cell_forward_eq]
    exact (map_bounded_round_smul_shift _ hφ _ _ _ _ _).symm
  refine ⟨hz, (is_prime_power_grid_cell p h' j θ ϱ).opposite_grid_side_unique ?_ ((isometric_hom_preserves_convolution φ hφ).2 (prime_grid_directions_compatible h j θ ϱ).2)⟩
  exact hz ▸ (opposite_map_filtration φ hφ).2 (IntegralOppositePair.opposite_pairs _)
/-- The two rescaled grid filtrations approximate the opposite pair within the truncation errors plus twice the inverse prime-power scale. -/
theorem dist_rescaled_prime_grid_le (hM : M.totalValuation = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerGridCell p h j θ ϱ).z) n ≤ dist n (n.truncateRange ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (primePowerGridCell p h j θ ϱ).z') n' ≤ dist n (n.truncateRange ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (is_prime_power_grid_cell p h j θ ϱ).dist_le_of_near_minimizers hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
/-- A uniform step distance bound controls the filtration distance up to the two truncation errors. -/
theorem dist_le_truncation_add_sqrt_step_dist (hTotalValuationOne : M.totalValuation = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, ContinuousValuedLattice.valuationDistance (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.truncateRange A) + dist y (y.truncateRange A) + 2 * A * √η :=
  ValuedFiltration.dist_le_truncation_add_step_error hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
/-- Compatible assembled cells approximate the target specializations on average, with a bounded rounded convolution as the splitting filtration. -/
theorem exists_prime_grid_assembly_approx (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : FrobeniusFamilyFiltration p M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ cutoffThreshold J : ℕ, 0 < J ∧ ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ (e : PolynomialFiltrations.IntegralOppositePair M) (c : Fin J → PolynomialFiltrations.IntegralOppositePair M),
      (∀ S, ValuedFiltration.IsSplitElement (α ⊞₂ β) (α' ⊞₂ β') S → ValuedFiltration.IsSplitElement e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = truncateToIntegralFiltration R (κ • (α ⊞₂ β))) ∧
      (∀ i, IsCellwiseAssembly e (c i) fun m ↦ primePowerGridCell p H.first_pair_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetEvaluation j s (c i)) (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, main⟩ := exists_assembled_grid_dist_sum_le (p := p) hM H hβ ξ hξ s hε
  exact ⟨cutoffThreshold, J, shift_scale_tendsto_atTop, fun ϱ hShiftNonneg j ↦ let ⟨e, c, κ, R, _, he, hc, tendsto_of_approximation⟩ := main ϱ hShiftNonneg j
    ⟨e, c, he.preserves_compatible_subspaces, ⟨κ, R, by rw [he.z, ValuedFiltration.translate_levels_zero]⟩, hc, tendsto_of_approximation⟩⟩
/-- At every level and sufficiently large cutoff, shifts can be chosen so the reduced pairing for the second pair is bounded by the first plus tolerance. -/
theorem exists_shifts_pairing_comparison (hM : M.totalValuation = 1) (H : AreCompatibleOppositePairs α α' β β') (hβ : ValuedFiltration.IsOppositeFiltration β' β)
    (ξ : FrobeniusFamilyFiltration p M) (hξ : ∀ t, ValuedFiltration.IsSplitAlongFiltration (α ⊞₂ β) (α' ⊞₂ β') (ξ.evaluationFiber t)) (s : OnePoint K)
    (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) (hd : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β'))) (z : N.F)
    (hz : ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 (α ⊞₂ β)) (d.actOnFiltration2 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ cutoffThreshold : ℕ, ∀ ϱ ≥ cutoffThreshold, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p hβ j θ' ϱ))) z - ε ≤
        conePairing (d.actOnFiltration2 (ξ.gradedJetEvaluation j s (primePowerGridCell p H.first_pair_opposite j θ ϱ))) z := by
  obtain ⟨cutoffThreshold, main⟩ := exists_shift_reduced_pairing_le_add (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨cutoffThreshold, fun ϱ hShiftNonneg j ↦ (main ϱ hShiftNonneg j).imp fun θ ⟨hθ, le⟩ ↦ ⟨hθ, θ, hθ, le⟩⟩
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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
open ProjectiveDigitRealization
/-- Parametrizes the projective line spanned by the first basis vector and the shifted input vector. -/
def shiftedLineRepresentative (v : DigitVector p) : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => embedDigitVector succIndexEmbedding v
  | (s : ZMod p) => e p 0 + s • embedDigitVector succIndexEmbedding v
open Classical in
/-- Constructs the objective support for the full prime-field projective line. -/
def primeFieldFiltrationSupport (z : OnePoint (ZMod p) → M.F) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) fun v ↦ z (Function.invFun (primePointEmbedding p) v)
/-- Specializes the support of the shifted projective line in the chosen prime-power grid cell. -/
def ProjectiveDigitRealization.specializedShiftedLineSupport (X : ProjectiveDigitRealization a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : DigitVector p) : M.F :=
  (primeFieldFiltrationSupport fun s ↦ X.F (shiftedLineRepresentative v s)).gradedJetEvaluation j (0 : K) (primePowerGridCell p X.opposite_pairs j θ ϱ)

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The triples of natural exponents with the prescribed total degree. -/
abbrev TernaryDegreeIndices (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
/-- The coefficient matrix of the substitution by a three by three matrix on homogeneous ternary polynomials. -/
def ternarySymPowerMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (TernaryDegreeIndices n) (TernaryDegreeIndices n) K := fun m m' ↦
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
/-- Maps the product of filtration steps indexed by ternary exponents through the homogeneous substitution matrix. -/
def ternaryFilteredSubspace (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (TernaryDegreeIndices n) :=
  (coordinateProduct fun m : TernaryDegreeIndices n ↦ z.step (R - m.1 0)).map (ternarySymPowerMatrix g n)
/-- Subtracts the filtration mean from the cutoff times the ambient rank. -/
def totalRankDeficit (x : M.F) (c : ℝ) : ℝ := c * M.totalValuation - x.slopeMoment
/-- Computes the first weighted moment of the bounded filtration rank deficit from its mean and squared norm. -/
def weightedRankDeficit (x : M.F) (c : ℝ) : ℝ := (radialNorm x ^ 2 - (2 * c - 1) * x.slopeMoment + c * (c - 1) * M.totalValuation) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
/-- Constructs the three by three coordinate matrix for a prime-field direction and intercept. -/
def planeIncidenceMatrix (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s ↦ !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
/-- The finite set of projective points in the image of the prime-field embedding. -/
def primeFieldProjectivePoints (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (primePointEmbedding p)
/-- Assigns a test filtration to each projective point using a chosen inverse of the prime-field point embedding. -/
def extendPrimeFieldTests (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v ↦ y (Function.invFun (primePointEmbedding p) v)
variable {p}
/-- Combines the finite tests in a fixed direction with the designated filtration at infinity. -/
def directionLineTests (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  extendPrimeFieldTests p fun t ↦ t.elim z₀ (z j)
/-- Forms the test family indexed by a prime-field projective line using the affine incidence parameters. -/
def affineIncidenceTests (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  extendPrimeFieldTests p fun t ↦ t.elim (z OnePoint.infty b) fun s ↦ z s (a + s * b)

variable (p) in
structure ProjectivePlaneFiltrationData (M : RankedSubspaceSystem.{0} K) where
  c : IntegralOppositePair M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IsBoundedIntegralFiltration (z j a) c.R
namespace ProjectivePlaneFiltrationData
variable (P : ProjectivePlaneFiltrationData p M)
def E (n : ℕ) : M.Sub (TernaryDegreeIndices n) := ternaryFilteredSubspace 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, ternaryFilteredSubspace (planeIncidenceMatrix p j a) (P.z j a) P.c.R n
variable [Infinite K]
/-- Evaluates the section of the filtration line in a fixed direction at infinity. -/
def directionSectionAtInfinity (j : OnePoint (ZMod p)) : M.F := roundedConv (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R OnePoint.infty
/-- Evaluates the section of the affine incidence test family at infinity. -/
def affineIncidenceSection (a b : ZMod p) : M.F := roundedConv (primeFieldProjectivePoints p K) (affineIncidenceTests P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (nodeDivisorData (primeFieldProjectivePoints p K) (directionLineTests P.c.z P.z j) P.c.R).divisorFiltration.gradedJetEvaluation
  (projectiveChartMatrix OnePoint.infty) (by rw [projective_chart_det_eq_one]; exact one_ne_zero) P.c
/-- Combines the assembled filtration sections with the specified multiple of the opposite cell filtration. -/
def assembledFiltration : M.F := roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end ProjectivePlaneFiltrationData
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
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K}
namespace ProjectivePlaneEnergy

section NodeProfiles
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem standard_triple_card : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem sum_const_prime_field_projective_line (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, standard_triple_card, nsmul_eq_mul]; push_cast; ring
theorem extend_prime_field_tests_apply (z : OnePoint (ZMod p) → M.F) (s) : extendPrimeFieldTests p z (primePointEmbedding (K := K) p s) = z s := by
  simp only [extendPrimeFieldTests]; rw [Function.leftInverse_invFun (primePointEmbedding (K := K) p).injective s]
theorem sum_prime_field_image_eq {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ primeFieldProjectivePoints p K, F v = ∑ s, F (primePointEmbedding p s) :=
  Finset.sum_map _ _ _
theorem forall_prime_field_projective_points {P : OnePoint K → Prop} (h : ∀ s, P (primePointEmbedding p s)) : ∀ v ∈ primeFieldProjectivePoints p K, P v :=
  fun _ statusFlagWeight ↦ by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight; exact h s
theorem prime_point_zero : primePointEmbedding p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem prime_point_infty : primePointEmbedding p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem prime_field_point_map_gl_smul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    primePointEmbedding (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • primePointEmbedding (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem card_prime_field_projective_points : (primeFieldProjectivePoints p K).card = p + 1 := by
  simp only [primeFieldProjectivePoints, Finset.card_map, Finset.card_univ, standard_triple_card]
end NodeProfiles

variable (z z' : OnePoint (ZMod p) → M.F)
theorem prime_field_support_eq_projective : primeFieldFiltrationSupport z = complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) := rfl
theorem eval_prime_field_support_eq_section (t : OnePoint K) : (primeFieldFiltrationSupport z).evaluationFiber t = primeFieldSection z t := eval_projective_support_eq_section p _ _ t
theorem prime_field_support_is_objective_support : CompletedFamilyFiltration.IsDegreeRealizingFiltration (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) (primeFieldFiltrationSupport z) := projective_limit_is_objective_support p _ _
theorem norm_prime_field_support_eq_section : radialNorm (primeFieldFiltrationSupport z) = primeFieldSectionNorm z := norm_projective_support_eq_section_norm p _ _ OnePoint.infty
theorem dist_prime_field_support_le_sum_dist : dist (primeFieldFiltrationSupport z) (primeFieldFiltrationSupport z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sum_prime_field_image_eq, extend_prime_field_tests_apply] using (prime_field_support_is_objective_support z).dist_le_of_near_minimizers (prime_field_support_is_objective_support z')
theorem projective_line_norm_le_sum_norm : primeFieldSectionNorm z ≤ ∑ s, radialNorm (z s) := by
  have h := norm_projective_conv_le_sum p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) OnePoint.infty
  simp only [sum_prime_field_image_eq, extend_prime_field_tests_apply] at h; exact h
theorem section_norm_le_add_sum_test_dist : primeFieldSectionNorm z ≤ primeFieldSectionNorm z' + ∑ s, dist (z s) (z' s) := by
  rw [← norm_prime_field_support_eq_section z, ← norm_prime_field_support_eq_section z']; unfold radialNorm
  linarith [dist_triangle (primeFieldFiltrationSupport z) (primeFieldFiltrationSupport z') 0, dist_prime_field_support_le_sum_dist z z']
theorem mean_prime_field_section_eq_sum (t : OnePoint K) : (primeFieldSection z t).slopeMoment = ∑ s, (z s).slopeMoment := by
  have h := degree_projective_conv p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) t
  simp only [sum_prime_field_image_eq, extend_prime_field_tests_apply] at h; exact h
/-- The sum of pairings with the tests is bounded by the pairing with the prime-field support and a constant filtration. -/
theorem sum_inner_le_prime_support_inner (y : M.F) : ∑ s, conePairing (z s) y ≤ conePairing (primeFieldFiltrationSupport z) (CompletedFamilyFiltration.constantLift _ y) := by
  have h := (prime_field_support_is_objective_support z).le (CompletedFamilyFiltration.constantLift _ y) (by simp [CompletedFamilyFiltration.HasFiniteFiltrationDegree, CompletedFamilyFiltration.extended_degree_const_filtration])
  rw [CompletedFamilyFiltration.filtration_objective_const, sum_prime_field_image_eq] at h; simp only [extend_prime_field_tests_apply] at h
  exact h.trans_eq (cone_pairing_comm _ _)
theorem prime_field_support_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    primeFieldFiltrationSupport (fun s ↦ RankedSubspaceSystem.mapFiltration φ hφ (z s)) = (primeFieldFiltrationSupport z).hom φ hφ :=
  projective_support_hom p _ _ φ hφ
theorem prime_field_support_gl [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    primeFieldFiltrationSupport (fun s ↦ z (γ • s)) = (primeFieldFiltrationSupport z).changeProjectiveCoordinates (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun t ↦ ?_
  rw [CompletedFamilyFiltration.change_coordinates_evaluation_fiber, eval_prime_field_support_eq_section, eval_prime_field_support_eq_section]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • primePointEmbedding (K := K) p u = primePointEmbedding p (γ⁻¹ • u) := fun u ↦ by rw [prime_field_point_map_gl_smul, map_inv]
  have hImageSetIdentity : (primeFieldProjectivePoints p K).image (γ' • ·) = primeFieldProjectivePoints p K := by
    ext v
    simp only [primeFieldProjectivePoints, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, statusFlagWeight⟩ ↦ ⟨γ • u, by rw [prime_field_point_map_gl_smul, hu, statusFlagWeight]⟩,
      fun ⟨u, hu⟩ ↦ ⟨primePointEmbedding p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← prime_field_point_map_gl_smul, smul_inv_smul, hu]⟩⟩
  have h := projective_conv_gl_action p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun s ↦ z (γ • s)) t γ'
  rw [hImageSetIdentity] at h
  refine h.symm.trans (projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  rw [hinv, extend_prime_field_tests_apply, smul_inv_smul]; exact (extend_prime_field_tests_apply z u).symm
theorem prime_field_support_box_common_shift {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s)) (t : ℝ≥0) :
    primeFieldFiltrationSupport (fun s ↦ z s ⊞₂ t • n) = primeFieldFiltrationSupport z ⊞₂ CompletedFamilyFiltration.constantLift _ (((p + 1) * t) • n) := by
  have h := projective_support_box_common_direction p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) hn
    (forall_prime_field_projective_points fun s ↦ by rw [extend_prime_field_tests_apply]; exact hk s) (fun _ ↦ t)
  rw [Finset.sum_const, card_prime_field_projective_points, nsmul_eq_mul] at h; push_cast at h; exact h
theorem prime_field_section_box_common_shift {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    primeFieldSection (fun s ↦ z s ⊞₂ t • n) v = primeFieldSection z v ⊞₂ ((p + 1) * t) • n := by
  have h := projective_conv_box_smul_common p (primeFieldProjectivePoints p K) (extendPrimeFieldTests p z) v hn
    (forall_prime_field_projective_points fun s ↦ by rw [extend_prime_field_tests_apply]; exact hk s) (fun _ ↦ t)
  rw [Finset.sum_const, card_prime_field_projective_points, nsmul_eq_mul] at h; push_cast at h; exact h
theorem projective_line_norm_gl (γ : GL (Fin 2) (ZMod p)) : primeFieldSectionNorm (fun s ↦ z (γ • s)) = primeFieldSectionNorm z :=
  DigitFiltrations.projective_line_norm_gl γ z
theorem prime_field_section_norm_map (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    primeFieldSectionNorm (fun s ↦ RankedSubspaceSystem.mapFiltration φ hφ (z s)) = primeFieldSectionNorm z :=
  projective_line_norm_hom φ hφ z

omit [Infinite K] in
theorem cell_retract_compatible_eq_self (c : IntegralOppositePair M) {y : M.F} (h : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) : c.inducedRankedMorphism.actOnFiltration2 y = y :=
  ValuedFiltration.eq_of_step_eq_on_dense dense_univ fun a _ ↦ by rw [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]; exact c.associated_graded_eq_of_compatible (h a)
omit [Infinite K] in
theorem cell_retraction_map_compatible (c : IntegralOppositePair M) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) :
    ∃ c' : IntegralOppositePair N, c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z ∧ c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨RankedSubspaceSystem.mapFiltration φ hφ c.z, RankedSubspaceSystem.mapFiltration φ hφ c.z', c.R, RankedSubspaceSystem.opposite_map_filtration φ hφ c.opposite_pairs,
    ⟨fun a ↦ ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [RankedSubspaceSystem.map_filtration_step]
  · rw [h₁ a]
  · rw [h₂, SubspaceSystem.Hom.subspace_hom_app_top]
  · rw [h₃, SubspaceSystem.Hom.subspace_hom_app_bot]
theorem cell_retraction_image_eq_of_compatible (c : IntegralOppositePair M) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (c' : IntegralOppositePair N)
    (hz : c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z') (y : M.F) :
    RankedSubspaceSystem.mapFiltration φ hφ (c.inducedRankedMorphism.actOnFiltration2 y) = c'.inducedRankedMorphism.actOnFiltration2 (RankedSubspaceSystem.mapFiltration φ hφ y) := by
  have e : (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.trivialObject K) y).hom φ hφ = CompletedFamilyFiltration.constantLift _ (RankedSubspaceSystem.mapFiltration φ hφ y) :=
    ValuedFiltration.ext (funext fun _ ↦ rfl)
  have h := CompletedFamilyFiltration.cell_specialization_hom (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.trivialObject K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, CompletedFamilyFiltration.cell_specialization_const_filtration, CompletedFamilyFiltration.cell_specialization_const_filtration, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : IntegralOppositePair M)
theorem specialize_prime_field_support_gl (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (primeFieldFiltrationSupport fun s ↦ z (γ • s)).gradedJetEvaluation j (primePointEmbedding p u) c = (primeFieldFiltrationSupport z).gradedJetEvaluation j (primePointEmbedding p (γ • u)) c := by
  classical
  rw [prime_field_support_gl, CompletedFamilyFiltration.cell_specialization_gl_equivariant, prime_field_point_map_gl_smul]
theorem specialized_prime_field_support_hom (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
    (c' : IntegralOppositePair N) (hz : c'.z = RankedSubspaceSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = RankedSubspaceSystem.mapFiltration φ hφ c.z') :
    RankedSubspaceSystem.mapFiltration φ hφ ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) =
      (primeFieldFiltrationSupport fun s ↦ RankedSubspaceSystem.mapFiltration φ hφ (z s)).gradedJetEvaluation j s c' := by
  rw [prime_field_support_hom z φ hφ, CompletedFamilyFiltration.cell_specialization_hom _ _ _ _ φ hφ c' hz hz']
theorem law_specialized_prime_field_support : ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c).slopeMeasure = (primeFieldSection z OnePoint.infty).slopeMeasure := by
  rw [CompletedFamilyFiltration.law_cell_specialization_eq, ← eval_prime_field_support_eq_section, CompletedFamilyFiltration.law_completed_filtration_eval]
theorem norm_specialized_prime_field_support : radialNorm ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) = primeFieldSectionNorm z := by
  rw [CompletedFamilyFiltration.norm_cell_specialization_eq, norm_prime_field_support_eq_section]
variable {c}
omit [Algebra (ZMod p) K] in
theorem inner_const_le_specialization_inner (ξ : FrobeniusFamilyFiltration p M) {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) :
    conePairing ξ (CompletedFamilyFiltration.constantLift _ y) ≤ conePairing (ξ.gradedJetEvaluation j s c) y := by
  simpa only [CompletedFamilyFiltration.cell_specialization_const_filtration, cell_retract_compatible_eq_self c hy] using CompletedFamilyFiltration.inner_le_cell_specialization_inner ξ (CompletedFamilyFiltration.constantLift _ y) j s c
/-- Against a cell-compatible test, the specialized support pairs at least as strongly as the sum of the original projective tests. -/
theorem sum_inner_le_specialized_support_inner {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) :
    ∑ s, conePairing (z s) y ≤ conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) y :=
  (sum_inner_le_prime_support_inner z y).trans (inner_const_le_specialization_inner j s (primeFieldFiltrationSupport z) hy)
variable {z} {n n' : M.F}
/-- The specialized support and the support paired with a constant filtration both realize the sum of pairings in a common compatible direction. -/
theorem specialized_support_pairing_common (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s))
    (h₁ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n) (h₂ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n') :
    conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) n = ∑ s, conePairing (z s) n ∧
      conePairing (primeFieldFiltrationSupport z) (CompletedFamilyFiltration.constantLift _ n) = ∑ s, conePairing (z s) n ∧ FlatLocus n n' ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) := by
  have : ∑ s, conePairing (z s) n + ∑ s, conePairing (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ ↦ (hn.is_split_along_iff_pairing_sum_zero (z u)).1 (hk u)
  have := sum_inner_le_specialized_support_inner z j s h₁
  have := sum_inner_le_specialized_support_inner z j s h₂
  have := hn.pairing_opposite_add_nonpos ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c)
  have := inner_const_le_specialization_inner j s (primeFieldFiltrationSupport z) h₁
  have := sum_inner_le_prime_support_inner z n
  refine ⟨by linarith, by linarith, ?_⟩
  change conePairing _ n + conePairing _ n' = 0; linarith
/-- Convolving with a common compatible direction before specialization is cancelled by adding the corresponding multiple of its opposite afterward. -/
theorem specialized_support_shift_cancel (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ s, ValuedFiltration.IsSplitAlongFiltration n n' (z s))
    (h₁ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n) (h₂ : ValuedFiltration.IsSplitAlongFiltration c.z c.z' n') (t : ℝ≥0) :
    (primeFieldFiltrationSupport fun s ↦ z s ⊞₂ t • n).gradedJetEvaluation j s c ⊞₂ ((p + 1) * t) • n' =
      (primeFieldFiltrationSupport z).gradedJetEvaluation j s c := by
  obtain ⟨e₁, e₂, embedTransportSlot⟩ := specialized_support_pairing_common j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction K p) (m • n)).gradedJetEvaluation j s c = m • n := by
    rw [CompletedFamilyFiltration.cell_specialization_const_filtration, cell_retract_compatible_eq_self c (c.opposite_pairs.is_split_along_smul h₁ m)]
  have hip : conePairing ((primeFieldFiltrationSupport z).gradedJetEvaluation j s c) ((CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction K p) (m • n)).gradedJetEvaluation j s c) =
      conePairing (primeFieldFiltrationSupport z) (CompletedFamilyFiltration.constantLift _ (m • n)) := by
    rw [hc, CompletedFamilyFiltration.const_filtration_smul, cone_pairing_smul_right, cone_pairing_smul_right, e₁, e₂]
  have h := ValuedFiltration.map_box_of_pairing_eq (CompletedSubspaceFamily.cellSpecializationOrderMap j s c) (CompletedSubspaceFamily.val_cell_specialization_order_map j s c) (CompletedSubspaceFamily.cell_specialization_order_map_top j s c) _ _ hip
  change CompletedFamilyFiltration.gradedJetEvaluation _ j s c = CompletedFamilyFiltration.gradedJetEvaluation _ j s c ⊞₂ CompletedFamilyFiltration.gradedJetEvaluation _ j s c at h
  rw [prime_field_support_box_common_shift z hn hk t, h, hc]
  exact (hn.smul m).box_box_opposite_cancel (hn.is_split_along_scale_pair ((hn.is_split_along_iff_flat_locus).2 embedTransportSlot) m)

end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
end
end
end
