module

public import Shukta.DigitFiltration.ProjectiveKernelConvolutions

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators InnerProductSpace
noncomputable section
namespace Shukta.DigitFiltrations.ConfigurationSpectrum
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
variable {A B C W X Y Z : ProjectiveDigitRealization a}
theorem configuration_pairing_comm (A B : ProjectiveDigitRealization a) : basisVectorPairing A B = basisVectorPairing B A := cone_pairing_comm _ _
theorem configuration_pairing_self (A : ProjectiveDigitRealization a) : basisVectorPairing A A = radialNorm (A.f 0) ^ 2 := cone_pairing_self _
theorem configuration_pairing_smul_left (c : ℝ≥0) (A B : ProjectiveDigitRealization a) : basisVectorPairing (c • A) B = c * basisVectorPairing A B :=
  cone_pairing_smul_left c _ _
theorem configuration_pairing_smul_right (c : ℝ≥0) (A B : ProjectiveDigitRealization a) : basisVectorPairing A (c • B) = c * basisVectorPairing A B :=
  cone_pairing_smul_right c _ _
theorem configuration_eqv_refl (A : ProjectiveDigitRealization a) : Eqv A A := ⟨rfl, rfl⟩
theorem configuration_eqv_symm (h : Eqv A B) : Eqv B A := by grind [Eqv]
theorem configuration_eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := by grind [Eqv]
theorem configuration_eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  by simp_all [Eqv]
theorem configuration_sum_unique_up_to_eqv {Z' : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (h' : IsRealizationBox X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem compatible_smul_left (h : AreCompatibleRealizations A B) (c : ℝ≥0) : AreCompatibleRealizations (c • A) B := by
  simpa only [digit_realization_one_smul] using h.smul c 1
theorem compatible_smul_right (h : AreCompatibleRealizations A B) (c : ℝ≥0) : AreCompatibleRealizations A (c • B) := by
  simpa only [digit_realization_one_smul] using h.smul 1 c
theorem configuration_pairing_sum_right (h : IsRealizationBox X Y Z) (hX : AreCompatibleRealizations X W) (hY : AreCompatibleRealizations Y W) :
    basisVectorPairing W Z = basisVectorPairing W X + basisVectorPairing W Y := by
  rw [configuration_pairing_comm W Z, h.basisVectorPairing hX hY, configuration_pairing_comm X, configuration_pairing_comm Y]
theorem dist_sq_first_coord_eq_pairings (A B : ProjectiveDigitRealization a) :
    dist (A.f 0) (B.f 0) ^ 2 = basisVectorPairing A A + basisVectorPairing B B - 2 * basisVectorPairing A B := by
  rw [dist_sq_eq_norm_sq_sub_pairing, configuration_pairing_self, configuration_pairing_self]
theorem dist_basis_dual_eq_dist_basis_vector (h : AreCompatibleRealizations A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, A.covector_realization_norm_eq (coordinate_covector_is_finite 0), B.covector_realization_norm_eq (coordinate_covector_is_finite 0),
      h.dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0)])
theorem eqv_of_self_pairing_gap_nonpos (h : AreCompatibleRealizations A B) (h0 : basisVectorPairing A A + basisVectorPairing B B - 2 * basisVectorPairing A B ≤ 0) : Eqv A B := by
  have e := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (dist_sq_first_coord_eq_pairings A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [dist_basis_dual_eq_dist_basis_vector h, e, dist_self])⟩
theorem configuration_sum_congr_eqv {X' Y' Z' : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (integerNodeProjectiveConv : Eqv Z Z') : IsRealizationBox X' Y' Z' :=
  ⟨h.1.congr hX hY, by grind [Eqv, IsRealizationBox], by grind [Eqv, IsRealizationBox]⟩
theorem configuration_sum_zero_smul_right (h : AreCompatibleRealizations A B) : IsRealizationBox A ((0 : ℝ≥0) • B) A :=
  ⟨compatible_smul_right h 0, by simp, by simp⟩
/-- Cancels a common summand from two configurations related by addition of a third configuration. -/
theorem configuration_sum_cancel_common {P D D' V R R' : ProjectiveDigitRealization a} (h : IsRealizationBox P D R) (h' : IsRealizationBox P D' R')
    (hV : IsRealizationBox R V R') : IsRealizationBox D V D' := by
  have k := (hV.compatible_complement_of_box ((Le.compat_of_isDominated ⟨_, h⟩).symm) ((Le.compat_of_isDominated ⟨_, h'⟩).symm)).symm
  refine ⟨h.compatible_complement_of_box k hV.1, ?_, ?_⟩
  · rw [h'.box_complement_eq.1, hV.2.1, h.box_complement_eq.1, cone_box_comm _ (P.h 0),
      cone_box_comm (R.f 0) (P.h 0), V.opposite_pairs.box_assoc_of_split_along k.2.1 hV.1.1]
  · rw [h'.box_complement_eq.2, hV.2.2, h.box_complement_eq.2, cone_box_comm _ (P.f 0),
      cone_box_comm (R.h 0) (P.f 0), V.opposite_pairs.symm.box_assoc_of_split_along k.1.symm hV.1.2.1.symm]
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
end Shukta.DigitFiltrations.ConfigurationSpectrum
namespace Shukta.DigitFiltrations.IsQuadraticallyExposed
open MetricCone CompleteCAT0Space PolynomialFiltrations ProjectiveDigitRealization ConfigurationSpectrum CompletedFamilyFiltration
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {A B C A' B' G L P Q R T T' W X Y Z : ProjectiveDigitRealization a} {w η : FrobeniusFamilyFiltration p M}
theorem standard_triple_card : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  ProjectivePlaneEnergy.standard_triple_card
theorem exists_direction_ne_both (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_other_projective_points s
  by_cases h : t = u
  · exact ⟨v, hv, h ▸ huv⟩
  exact ⟨u, hu, h⟩
theorem midpoint_norm_sq (X : ProjectiveDigitRealization a) (s) : radialNorm (X.projectivePointFiltration s) ^ 2 = basisVectorPairing X X / 2 := by
  rw [ProjectiveDigitRealization.midpoint_norm_sq, configuration_pairing_self]
theorem dist_sq_projective_line_eq (h : AreCompatibleRealizations X Y) (s) :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) ^ 2 = (basisVectorPairing X X + basisVectorPairing Y Y - 2 * basisVectorPairing X Y) / 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, midpoint_norm_sq, midpoint_norm_sq, h.inner_midpoint_eq_half_of_compatible]
  ring
def indexedStep (X : ProjectiveDigitRealization a) (v : OnePoint K) : M.F := X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)
/-- Convolves the projective line family over the embedded prime field directions. -/
def projectiveConvolution (X : ProjectiveDigitRealization a) : FrobeniusFamilyFiltration p M := complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) (indexedStep X)
def degreeObjective (X : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : ℝ := divisorDegree (Finset.univ.map (primePointEmbedding p)) (indexedStep X) η
theorem projective_conv_fiber_eq_star (X : ProjectiveDigitRealization a) (t) : (projectiveConvolution X).evaluationFiber t = X.star 1 t := by
  simp [projectiveConvolution, eval_projective_support_eq_section, ProjectiveDigitRealization.star]
  rfl
theorem norm_projective_conv_eq_energy (X : ProjectiveDigitRealization a) : radialNorm (projectiveConvolution X) = X.S := by
  rw [S, ← projective_conv_fiber_eq_star, norm_completed_filtration_eval]
/-- Records a finite witness with the prescribed norm, full slopes for the target, constant slopes for the reference, and matching total degree. -/
structure IsFullSlopeWitness (L G : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : Prop where
  fin : η.HasFiniteFiltrationDegree
  radial_norm_sq_eq_weighted_rank_sum : radialNorm η ^ 2 = basisVectorPairing G G / 2
  full : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (G.projectivePointFiltration s) η = basisVectorPairing G G / 2
  con : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (L.projectivePointFiltration s) η = basisVectorPairing L G / 2
  dg : η.degreeDefect = basisVectorPairing L G
private theorem embedded_directions_ne {s t : OnePoint (ZMod p)} (h : s ≠ t) : primePointEmbedding (K := K) p s ≠ primePointEmbedding p t :=
  by simp_all
namespace IsFullSlopeWitness
theorem lineCoordinateMatrix (h : IsFullSlopeWitness L G η) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u) (htu : t ≠ u) :
    Frame η (primePointEmbedding p s) (primePointEmbedding p t) (primePointEmbedding p u) (L.projectivePointFiltration s) (L.projectivePointFiltration t) (G.projectivePointFiltration u) :=
  ⟨embedded_directions_ne hst, embedded_directions_ne hThirdDirectionNe, embedded_directions_ne htu, L.projective_point_filtrations_opposite hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [midpoint_norm_sq G u, h.radial_norm_sq_eq_weighted_rank_sum, h.full u]⟩
theorem projective_degree_eq_slope_sum (h : IsFullSlopeWitness L G η) (hz : AreCompatibleRealizations Z L) :
    degreeObjective Z η = (p - 1) * basisVectorPairing L G / 2 - (p + 1) * mixedLinePairing Z L G := by
  rw [degreeObjective, divisorDegree, Finset.sum_map]
  simp only [indexedStep, invFun_prime_field_point_apply]
  have k (s) : asymptoticJetPairing (primePointEmbedding p s) (Z.projectivePointFiltration s) η =
      basisVectorPairing L G / 2 - mixedLinePairing Z L G := by
    obtain ⟨t, u, a, b, c⟩ := exists_two_other_projective_points s
    rw [(h.lineCoordinateMatrix a b c).level_pairing_eq_scaled_value (ProjectiveComparison.line_compatible_with_first_of_ne hz a),
      h.con, mixed_line_pairing_eq_of_distinct Z L G a b c]
    ring
  simp_rw [k, ProjectivePlaneEnergy.sum_const_prime_field_projective_line, h.dg]
  ring
end IsFullSlopeWitness
open Finset in
/-- A flat configuration admits a full self witness whose scaling by p minus one recovers the projective convolution. -/
theorem exists_full_self_witness (hL : L.IsSharpStar) :
    ∃ w : FrobeniusFamilyFiltration p M, IsFullSlopeWitness L L w ∧ ((p : ℝ≥0) - 1) • w = projectiveConvolution L := by
  have H : IsEqualNormOppositeFamily (univ.map (primePointEmbedding p)) (indexedStep L)
      (radialNorm (L.projectivePointFiltration OnePoint.infty)) :=
    ⟨by simpa [indexedStep, invFun_prime_field_point_apply] using fun _ _ ↦ L.projective_point_filtrations_opposite,
     by simpa [indexedStep, invFun_prime_field_point_apply] using fun s ↦ L.norm_midpoint_eq_of_points s OnePoint.infty⟩
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨w, hw⟩ := H.exists_extremizer_of_support_bound (p := p)
    (by rw [map_univ_prime_field_points]; omega) (by
      rw [map_univ_prime_field_points]
      change _ ≤ radialNorm (projectiveConvolution L)
      rw [norm_projective_conv_eq_energy, (is_sharp_star_iff_star_norm_eq L).1 hL]
      push_cast
      linarith)
  have con s := hw.con (primePointEmbedding p s) (by simp)
  simp only [indexedStep, invFun_prime_field_point_apply, midpoint_norm_sq] at con
  refine ⟨w, ⟨hw.fin, by rw [hw.norm, midpoint_norm_sq], con, con, by rw [hw.dg, midpoint_norm_sq]; ring⟩, ?_⟩
  have e := hw.projective_support_eq_smul_extremizer H (by rw [map_univ_prime_field_points]; omega)
  rw [map_univ_prime_field_points, show p + 1 - 2 = p - 1 by omega, Nat.cast_tsub, Nat.cast_one] at e
  exact e.symm
section
variable (hw : IsFullSlopeWitness L L w) (h : IsRealizationBox G B L)
include h
/-- Expands the three pairings associated to a configuration and its two summands. -/
theorem pairing_decomposition_of_sum :
    basisVectorPairing L G = basisVectorPairing G G + basisVectorPairing B G ∧ basisVectorPairing L B = basisVectorPairing B G + basisVectorPairing B B ∧ basisVectorPairing L L = basisVectorPairing L G + basisVectorPairing L B := by
  refine ⟨h.basisVectorPairing G.realizations_compatible_self h.1.symm, ?_, ?_⟩
  · rw [h.basisVectorPairing h.1 B.realizations_compatible_self, configuration_pairing_comm G B]
  · rw [h.basisVectorPairing (Le.compat_of_isDominated ⟨B, h⟩) (Le.compat_of_isDominated ⟨G, h.symm⟩), configuration_pairing_comm G L, configuration_pairing_comm B L]
theorem summand_line_eq_sum_conv_other {c e} (hce : c ≠ e) : G.projectivePointFiltration c = L.projectivePointFiltration c ⊞₂ B.projectivePointFiltration e := by
  obtain ⟨q1, q2, q3⟩ := pairing_decomposition_of_sum h
  have hsq : radialNorm (L.projectivePointFiltration c ⊞₂ B.projectivePointFiltration e) ^ 2 = basisVectorPairing G G / 2 := by
    rw [radial_norm_sq_box, midpoint_norm_sq, midpoint_norm_sq, ProjectiveComparison.inner_prod_projective_lines_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩).symm hce]
    linarith
  refine eq_box_of_norm_and_pairing_bounds (le_of_eq ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
    (by rw [hsq, midpoint_norm_sq]))) ?_
  rw [hsq, AreCompatibleRealizations.inner_midpoint_eq_half_of_compatible (Le.compat_of_isDominated ⟨B, h⟩), ProjectiveComparison.inner_prod_projective_lines_of_ne h.1 hce, configuration_pairing_comm G L, configuration_pairing_comm G B]
  linarith
include hw
theorem witness_inner_prod_lifted_summand (e) : conePairing w (constantLift _ (B.projectivePointFiltration e)) = -basisVectorPairing L B / 2 := by
  obtain ⟨t, u, het, hThirdDirectionDistinct, htu⟩ := exists_two_other_projective_points e
  rw [(hw.lineCoordinateMatrix het hThirdDirectionDistinct htu).inner_const_filtration_eq (ProjectiveComparison.line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩) het),
    ProjectiveComparison.inner_prod_projective_lines_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩).symm hThirdDirectionDistinct.symm]
theorem norm_sq_witness_conv_lift (e) : radialNorm (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) ^ 2 = basisVectorPairing G G / 2 := by
  obtain ⟨q1, q2, q3⟩ := pairing_decomposition_of_sum h
  rw [radial_norm_sq_box, ← cone_pairing_self (constantLift _ _), inner_const_filtration_eq, cone_pairing_self, witness_inner_prod_lifted_summand hw h, hw.radial_norm_sq_eq_weighted_rank_sum,
    midpoint_norm_sq]
  linarith
theorem frame_of_witness_conv_lift {s e c} (hFirstSecondDirectionNe : s ≠ e) (hCardinalityPos : s ≠ c) (hSecondThirdDirectionNe : e ≠ c) :
    Frame (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) (primePointEmbedding p s) (primePointEmbedding p e) (primePointEmbedding p c) (L.projectivePointFiltration s) (L.projectivePointFiltration e)
      (G.projectivePointFiltration c) := by
  obtain ⟨q1, q2, q3⟩ := pairing_decomposition_of_sum h
  have hCompatibilityEstimate := (Le.compat_of_isDominated ⟨G, h.symm⟩).symm
  have hSymmetryIdentity := configuration_pairing_comm G B
  have hfin := hw.fin.box (lifted_point_is_finite (B.projectivePointFiltration e))
  have key := three_point_degree_add_pairing_le (embedded_directions_ne hFirstSecondDirectionNe) (embedded_directions_ne hCardinalityPos) (embedded_directions_ne hSecondThirdDirectionNe) (L.projectivePointFiltration s) (L.projectivePointFiltration e) (G.projectivePointFiltration c)
    (B.projectivePointFiltration e) hw.fin
  have hc := slope_pairing_add_le_box w (primePointEmbedding p c) (L.projectivePointFiltration c) (B.projectivePointFiltration e)
  rw [← summand_line_eq_sum_conv_other h hSecondThirdDirectionNe.symm, hw.con, cone_pairing_comm, witness_inner_prod_lifted_summand hw h] at hc
  rw [hw.con, hw.con, hw.dg, ProjectiveComparison.inner_prod_projective_lines_of_ne hCompatibilityEstimate hFirstSecondDirectionNe, AreCompatibleRealizations.inner_midpoint_eq_half_of_compatible hCompatibilityEstimate, ProjectiveComparison.inner_prod_projective_lines_of_ne h.1 hSecondThirdDirectionNe.symm] at key
  have two := two_opposite_slopes_le_degree (embedded_directions_ne hFirstSecondDirectionNe) (L.projective_point_filtrations_opposite hFirstSecondDirectionNe) hfin
  have up := twice_slope_le_add_norm_sq (primePointEmbedding p c) (G.projectivePointFiltration c) (w ⊞₂ constantLift _ (B.projectivePointFiltration e))
  rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h] at up
  refine ⟨embedded_directions_ne hFirstSecondDirectionNe, embedded_directions_ne hCardinalityPos, embedded_directions_ne hSecondThirdDirectionNe, L.projective_point_filtrations_opposite hFirstSecondDirectionNe, hfin, by linarith, ?_⟩
  rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h]
  linarith
theorem witness_conv_lift_independent_of_dir (s e) : w ⊞₂ constantLift _ (B.projectivePointFiltration s) = w ⊞₂ constantLift _ (B.projectivePointFiltration e) := by
  rcases eq_or_ne s e with rfl | hFirstSecondDirectionNe
  · rfl
  obtain ⟨c, hCardinalityPos, hSecondThirdDirectionNe⟩ := exists_direction_ne_both s e
  have hcst := (frame_of_witness_conv_lift hw h hFirstSecondDirectionNe hCardinalityPos hSecondThirdDirectionNe).inner_const_filtration_eq (ProjectiveComparison.line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩) hFirstSecondDirectionNe)
  rw [ProjectiveComparison.inner_prod_projective_lines_of_ne h.1 hCardinalityPos.symm] at hcst
  have := pairing_sum_le_pairing_box (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) w (constantLift _ (B.projectivePointFiltration s))
  refine eq_of_norm_sq_sum_le_pairing ?_
  rw [norm_sq_witness_conv_lift hw h, norm_sq_witness_conv_lift hw h, cone_pairing_comm]
  obtain ⟨i, j, k⟩ := pairing_decomposition_of_sum h
  linarith [pairing_sum_le_pairing_box w w (constantLift _ (B.projectivePointFiltration e)), cone_pairing_self w,
    hw.radial_norm_sq_eq_weighted_rank_sum, witness_inner_prod_lifted_summand hw h e,
    cone_pairing_comm w (w ⊞₂ constantLift _ (B.projectivePointFiltration e)), configuration_pairing_comm G B]
theorem is_full_witness_conv_lift (e) : IsFullSlopeWitness L G (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) := by
  set ξ := w ⊞₂ constantLift _ (B.projectivePointFiltration e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (primePointEmbedding p s) (primePointEmbedding p t) (primePointEmbedding p u) (L.projectivePointFiltration s) (L.projectivePointFiltration t) (G.projectivePointFiltration u) :=
    fun hst hThirdDirectionNe htu => by have := frame_of_witness_conv_lift hw h hst hThirdDirectionNe htu
                                        rwa [witness_conv_lift_independent_of_dir hw h _ e] at this
  have full : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (G.projectivePointFiltration s) ξ = basisVectorPairing G G / 2 := fun s ↦ by
    obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_two_other_projective_points s
    have := (fr htu hst.symm hThirdDirectionNe.symm).full
    have up := twice_slope_le_add_norm_sq (primePointEmbedding p s) (G.projectivePointFiltration s) ξ
    rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h] at this up
    linarith
  have con : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (L.projectivePointFiltration s) ξ = basisVectorPairing L G / 2 := fun s ↦ by
    obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_two_other_projective_points s
    have := (fr hst hThirdDirectionNe htu).level_pairing_eq_scaled_value (ProjectiveComparison.line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨B, h⟩) hst)
    rw [full, ← neg_neg (conePairing _ _), ← mixed_line_pairing_eq_of_distinct G L G hst hThirdDirectionNe htu, mixed_line_pairing_swap, mixed_line_pairing_of_sum h h.1.symm] at this
    linarith [(pairing_decomposition_of_sum h).1]
  obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_two_other_projective_points e
  exact ⟨(fr hst hThirdDirectionNe htu).fin, norm_sq_witness_conv_lift hw h e, full, con, by linarith [con e, con t, (fr hst hThirdDirectionNe htu).dg, two_opposite_slopes_le_degree (embedded_directions_ne hst) (L.projective_point_filtrations_opposite hst) (fr hst hThirdDirectionNe htu).fin]⟩
end
theorem compatible_of_smul_left_ne_zero {s : ℝ≥0} (hs : s ≠ 0) (h : AreCompatibleRealizations (s • A) B) : AreCompatibleRealizations A B := by
  simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hs, digit_realization_one_smul] using compatible_smul_left h s⁻¹
theorem compatible_of_le_scaled {c : ℝ≥0} (h : Le G (c • L)) : AreCompatibleRealizations G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have hComparisonCompatible := hD.1.symm
    have hsum := hD.basisVectorPairing G.realizations_compatible_self hComparisonCompatible
    rw [configuration_pairing_smul_left, NNReal.coe_zero, zero_mul, configuration_pairing_self] at hsum
    have hf : radialNorm (G.f 0) = 0 := by nlinarith [hComparisonCompatible.configuration_pairing_nonneg]
    exact (compatible_smul_left L.realizations_compatible_self 0).congr
      ⟨by simp [radial_norm_eq_zero_iff.1 hf], by simp [radial_norm_eq_zero_iff.1 ((G.covector_realization_norm_eq (coordinate_covector_is_finite 0)).trans hf)]⟩ ⟨rfl, rfl⟩
  · simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hc, digit_realization_one_smul] using compatible_smul_right h.compat_of_isDominated c⁻¹
theorem mixed_line_pairing_eq_sub_of_le (h : Le A B) (hA : AreCompatibleRealizations A Y) (hB : AreCompatibleRealizations B Y) :
    mixedLinePairing B A Y = (basisVectorPairing B Y - basisVectorPairing A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hDecompositionComponent := hD.compatible_complement_of_box hA hB
  rw [mixed_line_pairing_of_sum hD hDecompositionComponent, hD.basisVectorPairing hA hDecompositionComponent]
  ring
theorem mixed_line_pairing_smul_same (h : AreCompatibleRealizations L Y) (s t : ℝ≥0) :
    mixedLinePairing (s • L) (t • L) Y = |(s : ℝ) - t| * basisVectorPairing L Y / 2 := by
  wlog scalarExtensionGaloisAction : t ≤ s generalizing s t
  · rw [mixed_line_pairing_swap, this t s (le_of_not_ge scalarExtensionGaloisAction), abs_sub_comm]
  have hsum := is_box_of_scaled_copies L t (s - t)
  rw [add_tsub_cancel_of_le scalarExtensionGaloisAction] at hsum
  rw [mixed_line_pairing_of_sum hsum (compatible_smul_left h _), configuration_pairing_smul_left, NNReal.coe_sub scalarExtensionGaloisAction,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 scalarExtensionGaloisAction))]
theorem mixed_line_pairing_smul_inputs (s : ℝ≥0) (A B Y : ProjectiveDigitRealization a) : mixedLinePairing (s • A) (s • B) Y = s * mixedLinePairing A B Y := by
  simpa [digit_realization_one_smul] using mixed_line_pairing_smul_smul s 1 A B Y
theorem add_common_summand_preserves_bound (hA : IsRealizationBox A C A') (hB : IsRealizationBox B C B') (h : Le A B) : Le A' B' := by
  have hLeftRealizationsCompatible := (Le.compat_of_isDominated ⟨_, hA⟩)
  have hCommonSummandCompatible := (Le.compat_of_isDominated ⟨_, hA.symm⟩)
  have hCrossCompatibility := (hA.compat_of_isDominated h.compat_of_isDominated hB.1.symm).symm
  refine le_of_mixed_line_pairing_le (hB.compat_of_isDominated hCrossCompatibility hCommonSummandCompatible).symm ?_
  rw [mixed_line_pairing_add_common hB hA h.compat_of_isDominated.symm, mixed_line_pairing_eq_sub_of_le h hLeftRealizationsCompatible hCrossCompatibility, hB.basisVectorPairing hCrossCompatibility hCommonSummandCompatible, hA.basisVectorPairing hLeftRealizationsCompatible hCommonSummandCompatible]
  linarith
/-- A pairing inequality against a common upper reference implies the desired configuration order under the compatibility conditions. -/
theorem le_of_mixed_pairing_le_with_reference (hReferenceRelation : Le A L) (hAB : AreCompatibleRealizations A B) (hB : AreCompatibleRealizations B L)
    (h : mixedLinePairing B A L ≤ (basisVectorPairing B L - basisVectorPairing A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := hReferenceRelation
  have hDL := (Le.compat_of_isDominated ⟨_, hD.symm⟩)
  have hB' := is_box_of_box_realization (hD.compatible_complement_of_box hAB hB.symm).symm
  suffices Le L (B.box D hB'.1) by exact this.imp fun _ ↦ configuration_sum_cancel_common hD.symm hB'.symm
  refine le_of_mixed_line_pairing_le (hB'.compat_of_isDominated hB hDL).symm ?_
  rw [mixed_line_pairing_add_common hB' hD hAB.symm, hB'.basisVectorPairing hB hDL, hD.basisVectorPairing (Le.compat_of_isDominated ⟨_, hD⟩) hDL]
  linarith
structure IsOppositeFamilyExtremizer (L G : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : Prop where
  fin : η.HasFiniteFiltrationDegree
  radial_norm_sq_eq_weighted_rank_sum : radialNorm η ^ 2 = basisVectorPairing G G / 2
  fib : ∀ s, η.evaluationFiber (primePointEmbedding p s) = G.projectivePointFiltration s
  deg : ∀ Z, AreCompatibleRealizations Z L → degreeObjective Z η = (p - 1) * basisVectorPairing L G / 2 - (p + 1) * mixedLinePairing Z L G
theorem exists_extremizer_of_support_bound (hL : L.IsSharpStar) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer L G η := by
  obtain ⟨w, hw, -⟩ := exists_full_self_witness hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hc, digit_realization_one_smul] using
      (hG.trans (scaled_realization_le_of_le L (le_self_add : c ≤ c + 1)) (compatible_smul_right (compatible_of_le_scaled hG) _)).smul (c + 1)⁻¹
  have F := is_full_witness_conv_lift hw hB default
  set t := c + 1
  suffices ∃ η, IsOppositeFamilyExtremizer L (t • t⁻¹ • G) η by
    rwa [digit_realization_smul_smul, mul_inv_cancel₀ hc, digit_realization_one_smul] at this
  refine ⟨_, F.fin.smul t, ?_, fun s ↦ ?_, fun Z hz ↦ ?_⟩
  · rw [radial_norm_smul, configuration_pairing_smul_left, configuration_pairing_smul_right, mul_pow, F.radial_norm_sq_eq_weighted_rank_sum]
    ring
  · rw [evaluation_fiber_smul_of_ne_zero, projective_point_filtration_smul]
    congr 1
    exact fiber_eq_of_norm_sq_le_twice_slope (by linarith [midpoint_norm_sq (t⁻¹ • G) s, F.radial_norm_sq_eq_weighted_rank_sum, F.full s])
  · have k := mixed_line_pairing_smul_smul 1 t Z L (t⁻¹ • G)
    simp only [digit_realization_one_smul, NNReal.coe_one, one_mul] at k
    have hd := F.projective_degree_eq_slope_sum hz
    unfold degreeObjective at hd ⊢
    rw [filtration_objective_smul, hd, configuration_pairing_smul_right t, k]
    ring
/-- Bounds the squared energy by the reference energy minus the mixed pairing contribution plus a squared distance term. -/
theorem energy_sq_le_reference_sub_mixed (hR : R.IsSharpStar) (h : AreCompatibleRealizations X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * mixedLinePairing X R R +
      2 * ((p + 1) * dist (X.projectivePointFiltration default) (R.projectivePointFiltration default)) ^ 2 := by
  obtain ⟨w, hw, hSupportHomIdentity⟩ := exists_full_self_witness hR
  have hd : ∀ Z : ProjectiveDigitRealization a, degreeObjective Z (projectiveConvolution R) = ((p : ℝ) - 1) * degreeObjective Z w := fun Z ↦ by
    rw [← hSupportHomIdentity, show degreeObjective Z (((p : ℝ≥0) - 1) • w) = _ from filtration_objective_smul _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), degreeObjective]
  have h0 : mixedLinePairing R R R = 0 := by simpa [digit_realization_one_smul] using mixed_line_pairing_smul_same R.realizations_compatible_self 1 1
  have he := ((projective_limit_is_objective_support p (Finset.univ.map (primePointEmbedding p)) (indexedStep R)).objective_support_variation_bound
    (projective_limit_is_objective_support p _ (indexedStep X))).2
  have hs (s) := (R.dist_midpoint_eq_of_points X s default).trans (dist_comm _ _)
  simp only [Finset.sum_map, indexedStep, invFun_prime_field_point_apply, hs, ProjectivePlaneEnergy.sum_const_prime_field_projective_line] at he
  have a := hw.projective_degree_eq_slope_sum h
  have b := hw.projective_degree_eq_slope_sum R.realizations_compatible_self
  have m := norm_projective_conv_eq_energy R
  have n := norm_projective_conv_eq_energy X
  unfold degreeObjective at hd a b
  unfold projectiveConvolution at hd m n
  rw [m, n, hd, hd, a, b, h0] at he
  linarith
section GradeSubspaceJoins
variable (hc : AreCompatibleRealizations T T') (hW : IsRealizationBox (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : IsRealizationBox ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit hc in
/-- Equates weighted pairings obtained from two decompositions of the same configuration. -/
theorem pairing_balance_of_two_sum_forms {Z : ProjectiveDigitRealization a} (hG : AreCompatibleRealizations G Z) (hL : AreCompatibleRealizations L Z) (hT : AreCompatibleRealizations T Z)
    (hT' : AreCompatibleRealizations T' Z) :
    (p + 1) * basisVectorPairing G Z + basisVectorPairing T' Z = 2 * basisVectorPairing L Z + basisVectorPairing T Z := by
  have q1 := hW.basisVectorPairing (compatible_smul_left hG _) hT'
  have q2 := hW'.basisVectorPairing (compatible_smul_left hL _) hT
  push_cast [configuration_pairing_smul_left] at q1 q2
  linarith
end GradeSubspaceJoins
theorem exists_nnrat_between {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q (by exact_mod_cast x.2.trans q1.le)]
  bound
/-- Compares weighted pairings of two configurations against every compatible test bounded by a multiple of the reference. -/
def HasScaledPairingDomination (P R : ProjectiveDigitRealization a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : ProjectiveDigitRealization a) (c : ℝ≥0), Le G (c • R) → AreCompatibleRealizations P G → θ * basisVectorPairing P G ≤ σ * basisVectorPairing R G
def IsSaturated (P R : ProjectiveDigitRealization a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a,
    IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ HasSharpStarComparison Y Q ∧ AreCompatibleRealizations P Q ∧ AreCompatibleRealizations R Q
variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
/-- Derives weighted pairing domination for compatible flat configurations under the order and scalar bounds. -/
theorem has_pairing_domination_of_scale_bounds (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (q1 : θ ≤ σ) (q2 : 2 ≤ σ + p * θ) : HasScaledPairingDomination P R θ σ := by
  intro G c hG hPG
  have hReferenceComparison := (compatible_of_le_scaled hG).symm
  obtain ⟨η, heta⟩ := exists_extremizer_of_support_bound hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (abs_cone_pairing_le_mul_norm η (projectiveConvolution Q))).2
  rw [norm_projective_conv_eq_energy, hP.rescaled_sharp_star_norm_zero hM, mul_zero] at hip
  have ha : (p - 1) * basisVectorPairing R G / 2 ≤ mixedLinePairing ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
    rw [show (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q by rw [digit_realization_smul_smul, mul_div_cancel₀ _ (by positivity)], mixed_line_pairing_smul_inputs]
    push_cast
    linarith! [heta.deg Q (compatible_smul_left h _), (ProjectivePlaneEnergy.prime_field_support_is_objective_support Q.projectivePointFiltration).le η heta.fin]
  have x := h.smul (θ * 2) 2
  have y := R.realizations_compatible_self.smul 2 (θ * (p + 1))
  have z := h.smul (θ * 2) (θ * (p + 1))
  have a := is_box_of_box_realization x
  have b := is_box_of_box_realization y
  have hT := (mixed_line_pairing_add_common a b.symm z G).symm.trans_le
    (mixed_line_pairing_sum_le a b x z (realizations_compatible_self _) y G)
  have e : mixedLinePairing (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * mixedLinePairing (θ • P) R G := by
    rw [digit_realization_smul_smul, mul_comm, ← digit_realization_smul_smul, mixed_line_pairing_smul_inputs]
    norm_num
  rw [← digit_realization_smul_smul θ, ← digit_realization_smul_smul θ, mixed_line_pairing_smul_inputs, e, mixed_line_pairing_swap (θ • P),
    mixed_line_pairing_eq_sub_of_le hle (compatible_smul_left hPG θ) hReferenceComparison, configuration_pairing_smul_left,
    digit_realization_smul_smul θ, mixed_line_pairing_smul_same hReferenceComparison] at hT
  have hScaleLeComparison : (θ : ℝ) ≤ σ := q1
  have h2 : (2 : ℝ) ≤ σ + p * θ := by simpa
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  have hp := hReferenceComparison.configuration_pairing_nonneg
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith
/-- Bounds a scaled mixed line pairing by a difference of pairings against the reference and an explicit error proportional to the approximation parameter. -/
theorem mixed_pairing_le_scaled_gap_add_error {ε θ σ t : ℝ≥0} (hR : R.IsSharpStar) (h : AreCompatibleRealizations P R) (hle : Le (θ • P) R)
    (hd : HasScaledPairingDomination P R θ σ) (heps : 0 < ε) (ht : ε * σ + t = 1) (hY : IsRealizationBox ((ε * θ) • P) (t • R) Y)
    (hQ : HasSharpStarComparison Y Q) (hPQ : AreCompatibleRealizations P Q) (hReferenceStepCompatible : AreCompatibleRealizations R Q) :
    2 * (p - 1) * mixedLinePairing (θ • P) (σ • R) R ≤ (p - 1) * (σ * basisVectorPairing R R - θ * basisVectorPairing P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * basisVectorPairing R R - 2 * σ * θ * basisVectorPairing P R + θ ^ 2 * basisVectorPairing P P)) := by
  have hScaledFirstCompatible := compatible_smul_left h (ε * θ)
  have hScaledReferenceCompatible := compatible_smul_left R.realizations_compatible_self t
  have hPP' := compatible_smul_left P.realizations_compatible_self (ε * θ)
  have hReferenceScaledCompatible := compatible_smul_left h.symm t
  have hSumOrderOrCompatibility := hY.compat_of_isDominated hScaledFirstCompatible hScaledReferenceCompatible
  have hImageMonotone := hY.compat_of_isDominated hPP' hReferenceScaledCompatible
  have iR := hY.basisVectorPairing hScaledFirstCompatible hScaledReferenceCompatible
  have hDerivedPairingRelation := hY.basisVectorPairing hPP' hReferenceScaledCompatible
  have hAdditionalComparison := hY.basisVectorPairing (compatible_smul_left hPQ _) (compatible_smul_left hReferenceStepCompatible _)
  have iY := hY.basisVectorPairing (compatible_smul_left hImageMonotone.symm _) (compatible_smul_left hSumOrderOrCompatibility.symm _)
  simp only [configuration_pairing_smul_left] at iR hDerivedPairingRelation hAdditionalComparison iY
  rw [configuration_pairing_comm R P] at hDerivedPairingRelation
  rw [configuration_pairing_comm P Q, configuration_pairing_comm R Q] at hAdditionalComparison
  rw [configuration_pairing_comm P Y, hDerivedPairingRelation, configuration_pairing_comm R Y, iR] at iY
  have hy := add_common_summand_preserves_bound hY (is_box_of_scaled_copies R ε t) (by rw [← digit_realization_smul_smul]; exact hle.smul ε)
  obtain ⟨⟨G, hG⟩, hStepLePrimeSmul⟩ := HasSharpStarComparison.le hM hQ
  have hSecondComplementCompatible := hG.compatible_complement_of_box hSumOrderOrCompatibility hReferenceStepCompatible.symm
  have hComplementTargetCompatible := hG.compatible_complement_of_box hImageMonotone hPQ.symm
  have gain := hd G (p * (ε + t)) (by
    rw [← digit_realization_smul_smul]
    exact (Le.trans ⟨_, hG.symm⟩ hStepLePrimeSmul (compatible_smul_right hG.1.symm _)).trans (hy.smul _)
      (compatible_smul_right (compatible_smul_right hSecondComplementCompatible _) _)) hComplementTargetCompatible.symm
  have qP := hG.basisVectorPairing hImageMonotone hComplementTargetCompatible
  have qR := hG.basisVectorPairing hSumOrderOrCompatibility hSecondComplementCompatible
  rw [configuration_pairing_comm P G, configuration_pairing_comm R G, eq_sub_of_add_eq' qP.symm, eq_sub_of_add_eq' qR.symm] at gain
  have hb := energy_sq_le_reference_sub_mixed hR hSumOrderOrCompatibility
  rw [mul_pow, dist_sq_projective_line_eq hSumOrderOrCompatibility, hQ.eq, scaled_midpoint_dist_sq_eq hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ scaledMidpointDistance R Q ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM R hQ.conv_triple_eq_self) 2
  rw [scaled_midpoint_dist_sq_eq hReferenceStepCompatible, configuration_pairing_comm R Q] at hRS
  simp [← configuration_pairing_self] at hb hRS
  have hReferenceSumDecomposition : IsRealizationBox ((ε * σ) • R) (t • R) R := by
    simpa only [ht, digit_realization_one_smul] using is_box_of_scaled_copies R (ε * σ) t
  rw [mixed_line_pairing_add_common hY hReferenceSumDecomposition (h.smul _ _), ← digit_realization_smul_smul,
    ← digit_realization_smul_smul, mixed_line_pairing_smul_inputs] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by linarith
  push_cast at iR hDerivedPairingRelation hAdditionalComparison iY gain hb
  rw [ht'] at iR hDerivedPairingRelation hAdditionalComparison iY
  rw [iR, hDerivedPairingRelation] at gain
  rw [iR, hAdditionalComparison, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left gain (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
open NNRat in
/-- Converts weighted pairing domination to an order relation for rational scales using compatible approximating projective steps. -/
theorem scaled_le_of_rational_pairing_domination {θ σ : ℚ≥0} (hR : R.IsSharpStar) (h : AreCompatibleRealizations P R) (sat : IsSaturated P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : HasScaledPairingDomination P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  have lim {x y C : ℝ} (hk : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → x ≤ y + (ε : ℝ≥0) * C) : x ≤ y := by
    have ht := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const C
    have hn := ht.const_add y
    simp only [zero_mul, add_zero] at hn
    apply ge_of_tendsto hn
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop σ)] with n h
    have hn := lt_of_le_of_lt (by positivity) h
    simpa [Function.comp_def] using hk (n : ℚ≥0)⁻¹ (inv_pos.2 hn) (by rw [inv_mul_le_iff₀ hn, mul_one] <;> exact h.le)
  unfold IsSaturated at sat
  choose Y Q hY hQ hP hR' using sat
  have hS ε := hY (ε * θ) (1 - ε * σ)
  simp only [cast_mul] at hS
  have hlim := lim fun ε he hσ ↦ mixed_pairing_le_scaled_gap_add_error hM hR h hle hd
    (by simpa using he : (0 : ℝ≥0) < ε) (by rw [← cast_mul, ← cast_add, add_tsub_cancel_of_le hσ, cast_one])
    (hS ε) (hQ _ _) (hP _ _) (hR' _ _)
  have hp : (1 : ℝ) ≤ p - 1 := by linarith [(show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le)]
  refine le_of_mixed_pairing_le_with_reference hle (h.smul _ _) (compatible_smul_left R.realizations_compatible_self _) ?_
  rw [mixed_line_pairing_swap, configuration_pairing_smul_left, configuration_pairing_smul_left]
  nlinarith
/-- Finds a strictly larger admissible scale for the order bound when the initial scale lies between the reciprocal of p and one. -/
theorem exists_scale_gt_of_scaled_le (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hth0 : 1 < p * θ) (hShiftUpper : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  obtain ⟨σ, hSigmaPreservesFirst, hUpperScaleCondition⟩ := exists_nnrat_between (max_lt hShiftUpper (by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]
      exact add_lt_add_right hth0 1
    · rw [tsub_eq_zero_of_le h']
      exact zero_lt_one))
  have hParameterPositive : 0 < θ := by nlinarith
  obtain ⟨τ, hq1, hq2⟩ := exists_nnrat_between (mul_lt_of_lt_one_left hParameterPositive hUpperScaleCondition)
  have hScaleLeComparison := (le_max_left _ _).trans hSigmaPreservesFirst.le
  have hImprovedScaledOrder := scaled_le_of_rational_pairing_domination hM hR h sat ((scaled_realization_le_of_le P hq2.le).trans hle (compatible_smul_left h _)) fun G c hG hPG ↦ (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hq2.le) hPG.configuration_pairing_nonneg).trans ((has_pairing_domination_of_scale_bounds hM hR hP h hle hScaleLeComparison
    (tsub_le_iff_right.1 ((le_max_right _ _).trans hSigmaPreservesFirst.le))) G c hG hPG)
  have hScalePositive := (hParameterPositive.trans_le hScaleLeComparison).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 hScalePositive)]
  · simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hScalePositive, digit_realization_one_smul] using hImprovedScaledOrder.smul (σ : ℝ≥0)⁻¹
end Shukta.DigitFiltrations.IsQuadraticallyExposed
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
/-- A measurable nonnegative function with bounded image on the fundamental interval from one to p. -/
def BoundedMeasurableProfile {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace BoundedMeasurableProfile
variable {p : ℕ}
open Set in
theorem measurable_bdd_const_profile (c : ℝ≥0) :
    Measurable (fun _ : ℝ ↦ c) ∧ BddAbove ((fun _ : ℝ ↦ c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, forall_mem_image.2 fun _ _ ↦ le_rfl⟩
def const (c : ℝ≥0) : BoundedMeasurableProfile (p := p) := ⟨fun _ ↦ c, measurable_bdd_const_profile c⟩
theorem measurable_bdd_add_profile (γ γ' : BoundedMeasurableProfile (p := p)) : Measurable (fun μ ↦ γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ ↦ γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, h⟩ := γ.2.2
  obtain ⟨D, k⟩ := γ'.2.2
  exact ⟨γ.2.1.add γ'.2.1, C + D, Set.forall_mem_image.2 fun x hx ↦
    add_le_add (h ⟨x, hx, rfl⟩) (k ⟨x, hx, rfl⟩)⟩
def add (γ γ' : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_add_profile γ γ'⟩
theorem measurable_bdd_smul_profile (c : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) : Measurable (fun μ ↦ c * γ.1 μ) ∧
    BddAbove ((fun μ ↦ c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, h⟩ := γ.2.2
  exact ⟨γ.2.1.const_mul c, c * C, Set.forall_mem_image.2 fun x hx ↦
    mul_le_mul_of_nonneg_left (h ⟨x, hx, rfl⟩) (by positivity)⟩
def smul (c : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_smul_profile c γ⟩
theorem measurable_bdd_sub_profile (γ γ' : BoundedMeasurableProfile (p := p)) : Measurable (fun μ ↦ γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ ↦ γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, h⟩ := γ.2.2
  exact ⟨γ.2.1.sub γ'.2.1, C, Set.forall_mem_image.2 fun x hx ↦ tsub_le_self.trans (h ⟨x, hx, rfl⟩)⟩
/-- Takes the pointwise truncated difference of two nonnegative profiles. -/
def subNonnegativeProfile (γ γ' : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_sub_profile γ γ'⟩
/-- Rounds a nonzero value upward using a ceiling logarithm in the geometric grid based at the given parameter and sends zero to zero. -/
def roundUpGeometric (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_bdd_rounded_profile [Fact p.Prime] (γ : BoundedMeasurableProfile (p := p)) :
    Measurable (fun μ ↦ (roundUpGeometric p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ ↦ (roundUpGeometric p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨Measurable.real_toNNReal ?_, p * C, Set.forall_mem_image.2 fun μ hzm ↦ Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · have hzc := γ.2.1.coe_nnreal_real
    unfold roundUpGeometric Real.logb
    exact Measurable.ite (hzc (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold roundUpGeometric
  split_ifs with h0
  · positivity
  exact (GeometricRounding.stepBoxUnion_mem_sublattice (μ := μ) (by grind) ((NNReal.coe_nonneg _).lt_of_ne' h0) (by grind)).2.le.trans (mul_le_mul_of_nonneg_left (hC ⟨μ, hzm, rfl⟩) (by positivity))
/-- Rounds each profile value upward in the geometric progression determined by its argument. -/
def roundProfileUp [Fact p.Prime] (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_rounded_profile γ⟩
/-- Takes the positive part of the rounded profile value minus its midpoint level. -/
def roundingExcess [Fact p.Prime] (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := γ.roundProfileUp.subNonnegativeProfile (γ.smul ((p + 1) / 2))
/-- Takes the positive part of the midpoint level minus the rounded profile value. -/
def roundingShortfall [Fact p.Prime] (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := (γ.smul ((p + 1) / 2)).subNonnegativeProfile γ.roundProfileUp
/-- Integrates twice the squared difference between the midpoint level and the geometrically rounded value. -/
def profileRoundingEnergy (γ : BoundedMeasurableProfile (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - roundUpGeometric p (γ.1 μ) μ) ^ 2 ∂m
end BoundedMeasurableProfile
/-- A positive level is regular when its equality set under geometric rounding has measure zero. -/
def IsRegularRoundingLevel (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | BoundedMeasurableProfile.roundUpGeometric p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
namespace ProjectiveDigitRealization
open IsQuadraticallyExposed ConfigurationSpectrum PolynomialFiltrations CompletedFamilyFiltration
variable [IsAlgClosed K] (hM : M.totalValuation = 1) {X G L P R T T' W : ProjectiveDigitRealization a}
include hM
theorem star_eq_conv_of_orthogonal_sums (hL : L.IsSharpStar) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : AreCompatibleRealizations T T') (h0 : basisVectorPairing T T' = 0)
    (hW : IsRealizationBox (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsRealizationBox ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (primePointEmbedding p s) = T.projectivePointFiltration s ⊞₂ T'.projectivePointFiltration s := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have hFirstTermCompatible := compatible_of_smul_left_ne_zero hp (hW.symm.compatible_complement_of_box hc.symm ((Le.compat_of_isDominated ⟨_, hW'.symm⟩).symm))
  have hSecondTermCompatible := compatible_of_smul_left_ne_zero hp hW.1
  have hReferenceCompatible := h₁.compat_of_isDominated
  have hReferenceFirstTermCompatible := compatible_of_le_scaled hT
  have hReferenceSecondTermCompatible := compatible_of_le_scaled hT'
  have hResultingRelation := pairing_balance_of_two_sum_forms hW hW' G.realizations_compatible_self hReferenceCompatible.symm hFirstTermCompatible.symm hSecondTermCompatible.symm
  have eL := pairing_balance_of_two_sum_forms hW hW' hReferenceCompatible L.realizations_compatible_self hReferenceFirstTermCompatible hReferenceSecondTermCompatible
  have eT := pairing_balance_of_two_sum_forms hW hW' hFirstTermCompatible hReferenceFirstTermCompatible.symm T.realizations_compatible_self hc.symm
  have hSecondTermPairingBalance := pairing_balance_of_two_sum_forms hW hW' hSecondTermCompatible hReferenceSecondTermCompatible.symm hc T'.realizations_compatible_self
  rw [configuration_pairing_comm T' G, configuration_pairing_comm L G, configuration_pairing_comm T G] at hResultingRelation
  rw [configuration_pairing_comm T' L, configuration_pairing_comm T L] at eL
  rw [configuration_pairing_comm T' T, h0] at eT
  obtain ⟨ξ, hX⟩ := exists_extremizer_of_support_bound hL hT
  have hFiltrationDistTendstoZero : degreeObjective G ξ = basisVectorPairing T T / 2 := by
    rw [hX.deg G hReferenceCompatible, mixed_line_pairing_swap, mixed_line_pairing_eq_sub_of_le h₁ hFirstTermCompatible hReferenceFirstTermCompatible.symm]
    linarith
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hp0, digit_realization_one_smul] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨scaleFactorAlt, hRatePos⟩ := exists_extremizer_of_support_bound (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa using hL.is_sharp_star_prime_zpow_smul hM (-1)) (c := C * p)
    (by rwa [digit_realization_smul_smul, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : basisVectorPairing L T' = p * basisVectorPairing ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [configuration_pairing_smul_left, ← mul_assoc]
    simp
  have hDegreeEqHalfPairing : degreeObjective G scaleFactorAlt = basisVectorPairing T' T' / 2 := by
    rw [hRatePos.deg G hL'.compat_of_isDominated.symm, mixed_line_pairing_eq_sub_of_le hL' (compatible_smul_left hReferenceSecondTermCompatible.symm _) hSecondTermCompatible]
    linarith
  have hf := hc.cross_pairing_eq_zero_of_orthogonal h0 s s
  rw [← hX.fib, ← hRatePos.fib] at hf
  have hS : radialNorm (projectiveConvolution G) ^ 2 ≤ scaledMidpointDistance G L ^ 2 := by
    rw [norm_projective_conv_eq_energy]
    exact pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM G hL) 2
  have hg := scaled_midpoint_dist_sq_eq hReferenceCompatible
  rw [← configuration_pairing_self, ← configuration_pairing_self] at hg
  have hg' : scaledMidpointDistance G L ^ 2 = basisVectorPairing T T / 2 + basisVectorPairing T' T' / 2 := by
    grind
  have hn := radial_norm_sq_box ξ scaleFactorAlt
  rw [hX.radial_norm_sq_eq_weighted_rank_sum, hRatePos.radial_norm_sq_eq_weighted_rank_sum] at hn
  have hD : degreeObjective G ξ + degreeObjective G scaleFactorAlt ≤ degreeObjective G (ξ ⊞₂ scaleFactorAlt) :=
    objective_add_le_box _ _ hX.fin hRatePos.fin
  have hi := inner_le_eval_inner ξ scaleFactorAlt (primePointEmbedding p s)
  have heq : ξ ⊞₂ scaleFactorAlt = projectiveConvolution G := (ProjectivePlaneEnergy.prime_field_support_is_objective_support G.projectivePointFiltration).saturated_eq_of_le_of_rank_le (hX.fin.box hRatePos.fin) (by
    unfold degreeObjective at hD hFiltrationDistTendstoZero hDegreeEqHalfPairing
    linarith!)
  have hd : degreeObjective G (projectiveConvolution G) = radialNorm (projectiveConvolution G) ^ 2 :=
    (ProjectivePlaneEnergy.prime_field_support_is_objective_support G.projectivePointFiltration).eq
  rw [← heq] at hd
  rw [← projective_conv_fiber_eq_star, ← heq, eval_box_of_inner_le ξ scaleFactorAlt (primePointEmbedding p s) (by linarith), hX.fib, hRatePos.fib]
theorem le_of_scaled_le_of_one_lt_prime_mul (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a, IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ HasSharpStarComparison Y Q ∧
      AreCompatibleRealizations P Q ∧ AreCompatibleRealizations R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [digit_realization_one_smul] using scaled_realization_le_of_le P h1 : Le P (θ • P)).trans hle h
  set S := {x : ℝ≥0 | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx ↦
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n ↦ (hu n).2.1,
      Le.realization_le_of_tendsto (fun n ↦ (hu n).2.2) (fun _ _ ↦ P.realizations_compatible_self.smul _ _)
        (fun _ _ ↦ compatible_smul_left h _) (fun _ _ ↦ R.realizations_compatible_self)
        ⟨(continuous_cone_smul.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds),
          (continuous_cone_smul.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds)⟩
        ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩
  have hbdd : BddAbove S := ⟨1, fun x hx ↦ hx.2.1⟩
  obtain ⟨hA, hB, hC⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hB.lt_or_eq with hT | hT
  · obtain ⟨_, hShiftUpper, hle'⟩ := exists_scale_gt_of_scaled_le hM hR hP h sat (hθ.trans_le (by gcongr)) hT hC
    exact absurd (le_csSup hbdd ⟨le_min (hA.trans hShiftUpper.le) h1.le, min_le_right _ _,
      (scaled_realization_le_of_le P (min_le_left _ _)).trans hle' (compatible_smul_left h _)⟩) (lt_min hShiftUpper hT).not_ge
  · simpa only [hT, digit_realization_one_smul] using hC
end ProjectiveDigitRealization
/-- Represents a configuration by measurable profiles with pairings given by integration against a finite measure on the fundamental interval. -/
structure ProfileRepresentation (X : ProjectiveDigitRealization a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  filtrationEntropyProfile : BoundedMeasurableProfile (p := p) → ProjectiveDigitRealization a
  add : ∀ γ γ' sumProfile : BoundedMeasurableProfile, (∀ μ, sumProfile.1 μ = γ.1 μ + γ'.1 μ) → (filtrationEntropyProfile γ).IsRealizationBox (filtrationEntropyProfile γ') (filtrationEntropyProfile sumProfile)
  smul : ∀ (c : ℝ≥0) (γ γ' : BoundedMeasurableProfile), (∀ μ, γ'.1 μ = c * γ.1 μ) → (filtrationEntropyProfile γ').Eqv (c • filtrationEntropyProfile γ)
  cone_pairing_eq_joint_moment : ∀ γ γ', (filtrationEntropyProfile γ).basisVectorPairing (filtrationEntropyProfile γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (filtrationEntropyProfile (.const 1)).Eqv X
  indicator_profile_is_flat : ∀ (I : Set ℝ) (γ : BoundedMeasurableProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (filtrationEntropyProfile γ).IsSharpStar
namespace ProfileRepresentation
open ProjectiveDigitRealization ConfigurationSpectrum
variable {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)
theorem compat_of_isDominated (γ γ') : AreCompatibleRealizations (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := (B.add γ γ' (.add γ γ') fun _ ↦ rfl).1
theorem profile_image_const_eqv_smul (l : ℝ≥0) : (B.filtrationEntropyProfile (.const l)).Eqv (l • X) :=
  configuration_eqv_trans (B.smul l (.const 1) (.const l) fun _ ↦ (mul_one l).symm) (configuration_eqv_smul B.one l)
theorem ae_mem_fundamental_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem profile_integral_congr_on_interval {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem_fundamental_interval.mono h)
theorem profile_value_bound (γ : BoundedMeasurableProfile (p := p)) : MemLp (fun μ ↦ (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem_fundamental_interval.mono fun μ hzm ↦ ?_)
  aesop
theorem integrable_slope_product (γ γ' : BoundedMeasurableProfile (p := p)) :
    Integrable (fun μ ↦ (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.profile_value_bound γ).integrable_mul (B.profile_value_bound γ')
theorem profile_integral_comparison (s t : ℝ) (γ γ' : BoundedMeasurableProfile (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ) + t ^ 2 * basisVectorPairing (B.filtrationEntropyProfile γ') (B.filtrationEntropyProfile γ') -
      2 * s * t * basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := by
  have i := fun γ γ' ↦ (B.integrable_slope_product γ γ').const_mul
  simp [B.cone_pairing_eq_joint_moment, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · grind
  simp_all
theorem quantile_linear_comb_normSq (γ γ' : BoundedMeasurableProfile (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ) + basisVectorPairing (B.filtrationEntropyProfile γ') (B.filtrationEntropyProfile γ') - 2 * basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := by
  simpa using B.profile_integral_comparison 1 1 γ γ'
theorem dist_sq_eq_slope_difference_moment (γ γ') :
    dist ((B.filtrationEntropyProfile γ).f 0) ((B.filtrationEntropyProfile γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.filtrationEntropyProfile γ).h 0) ((B.filtrationEntropyProfile γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_basis_dual_eq_dist_basis_vector (B.compat_of_isDominated γ γ'), and_self, dist_sq_first_coord_eq_pairings, B.quantile_linear_comb_normSq]
theorem profile_image_eqv_of_ae_eq {γ γ' : BoundedMeasurableProfile} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := by
  refine eqv_of_self_pairing_gap_nonpos (B.compat_of_isDominated γ γ') (le_of_eq ?_)
  rw [← B.quantile_linear_comb_normSq]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ ↦ by simp_all)
theorem is_profile_sum_of_eq_add_on {γ γ' sumProfile : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, sumProfile.1 μ = γ.1 μ + γ'.1 μ) :
    IsRealizationBox (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') (B.filtrationEntropyProfile sumProfile) :=
  configuration_sum_congr_eqv (B.add γ γ' (.add γ γ') fun _ ↦ rfl) (configuration_eqv_refl _) (configuration_eqv_refl _)
    (B.profile_image_eqv_of_ae_eq (B.ae_mem_fundamental_interval.mono fun μ hμ ↦ (h μ hμ).symm))
theorem profile_image_eqv_of_eq_smul_on {c : ℝ≥0} {γ γ' : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.filtrationEntropyProfile γ') (c • B.filtrationEntropyProfile γ) :=
  configuration_eqv_trans (B.profile_image_eqv_of_ae_eq (γ' := γ.smul c) (B.ae_mem_fundamental_interval.mono h)) (B.smul c γ _ fun _ ↦ rfl)
theorem profile_image_le_of_pointwise_le {γ γ' : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') :=
  ⟨B.filtrationEntropyProfile (γ'.subNonnegativeProfile γ), B.is_profile_sum_of_eq_add_on fun μ hμ ↦ (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def realizeFiltration (γ γ' : BoundedMeasurableProfile (p := p)) (i : ℕ) : M.F := (B.filtrationEntropyProfile γ).f i ⊞₂ (B.filtrationEntropyProfile γ').h i
theorem mixed_profile_coords_are_opposite (γ γ' i) : ValuedFiltration.IsOppositeFiltration (B.realizeFiltration γ γ' i) (B.realizeFiltration γ' γ i) := by
  have c := B.compat_of_isDominated γ γ'
  have o := (DigitRealizationLemmas.is_opposite_basis_filtrations (B.filtrationEntropyProfile γ') i).symm
  rw [realizeFiltration, realizeFiltration, cone_box_comm ((B.filtrationEntropyProfile γ').f i)]
  exact (box_opposite_pairs_in_common_flat o (DigitRealizationLemmas.is_opposite_basis_filtrations _ i)
    (o.is_split_along_iff_flat_locus.1 (DigitRealizationLemmas.basis_vector_mem_other_parallel_set c i i).symm)
    (o.is_split_along_iff_flat_locus.1 (DigitRealizationLemmas.basis_dual_mem_other_parallel_set c i i).symm)).1
theorem norm_sq_mixed_coords_eq_integral (γ γ' i) : radialNorm (B.realizeFiltration γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [realizeFiltration, radial_norm_sq_box, (B.filtrationEntropyProfile γ).vector_realization_norm_eq (digit_basis_vector_ne_zero i), (B.filtrationEntropyProfile γ').covector_realization_norm_eq (coordinate_covector_is_finite i), (B.compat_of_isDominated γ γ').vector_dual_pairing_eq_if (coordinate_covector_is_finite i) (digit_basis_vector_ne_zero i), ← configuration_pairing_self, ← configuration_pairing_self, B.quantile_linear_comb_normSq]
  simp
  ring
variable [IsAlgClosed K] (hM : M.totalValuation = 1)
private def transportByMap {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (Φ : ProjectiveDigitRealization a → ProjectiveDigitRealization b)
    (sum : ∀ {A C D}, IsRealizationBox A C D → IsRealizationBox (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (represented_pairing_eq_inner : ∀ {A C}, AreCompatibleRealizations A C → basisVectorPairing (Φ A) (Φ C) = basisVectorPairing A C)
    (conv_triple_eq_self : ∀ {A}, A.IsSharpStar → (Φ A).IsSharpStar) : ProfileRepresentation (Φ X) := by
  have eq {A C} (h : Eqv A C) : Eqv (Φ A) (Φ C) :=
    configuration_sum_unique_up_to_eqv (sum (configuration_sum_zero_smul_right (realizations_compatible_self A)))
      (sum (configuration_sum_congr_eqv (configuration_sum_zero_smul_right (realizations_compatible_self _))
        (configuration_eqv_refl _) (configuration_eqv_refl _) h))
  exact {
    m := B.m
    fin := B.fin
    supp := B.supp
    filtrationEntropyProfile γ := Φ (B.filtrationEntropyProfile γ)
    add γ γ' sumProfile h := sum (B.add γ γ' sumProfile h)
    smul c γ γ' h := smul c _ ▸ eq (B.smul c γ γ' h)
    cone_pairing_eq_joint_moment γ γ' := (represented_pairing_eq_inner (B.compat_of_isDominated γ γ')).trans (B.cone_pairing_eq_joint_moment γ γ')
    one := eq B.one
    indicator_profile_is_flat I γ h := conv_triple_eq_self (B.indicator_profile_is_flat I γ h) }
include hM in
theorem ultralimit_order_comparison (i : EquivariantRankEmbedding a b) :
    ∃ B' : ProfileRepresentation (X.mapAlongEmbedding i), B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).mapAlongEmbedding i :=
  ⟨B.transportByMap (·.mapAlongEmbedding i)
    (fun h ↦ ⟨(map_embedding_compatible_iff i).2 h.1, (congrArg i.actOnFiltration2 h.2.1).trans (map_filtration_convolution _ _ _ _),
      (congrArg i.actOnFiltration2 h.2.2).trans (map_filtration_convolution _ _ _ _)⟩)
    (map_embedding_smul i) (fun _ ↦ isometric_hom_map_innerProd_eq i.hom (i.subspaceRank Unit) _ _) (is_sharp_star_embedding_iff hM i).2,
    rfl, fun _ ↦ rfl⟩
include hM in
theorem exists_dual_profile_representation :
    ∃ B' : ProfileRepresentation X.dual_isDominated, B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).dual_isDominated :=
  ⟨B.transportByMap (·.dual_isDominated)
    (fun h ↦ ⟨h.1.dual_isDominated, by simp [h.2.2],
      by simp [h.2.1]⟩)
    dual_realization_smul (fun h => by simp [basisVectorPairing]
                                       exact h.dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0))
    (IsSharpStar.dual_isDominated hM), rfl, fun _ ↦ rfl⟩
include hM in
theorem exists_interval_subspace_order_map (ι) :
    ∃ B' : ProfileRepresentation (X.transportData ι), B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).transportData ι :=
  ⟨B.transportByMap (·.transportData ι)
    (fun h => ⟨h.1.transportData ι, by simp 
                                       exact h.F (digit_basis_vector_ne_zero (ι 0)),
      h.H (coordinate_covector_is_finite (ι 0))⟩)
    (fun c A ↦ reindex_realization_smul c A ι)
    (fun h => by simp [basisVectorPairing]
                 exact h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero (ι 0)))
    (IsSharpStar.transportData hM · ι), rfl, fun _ ↦ rfl⟩
def map (i : EquivariantRankEmbedding a b) : ProfileRepresentation (X.mapAlongEmbedding i) := (B.ultralimit_order_comparison hM i).choose
def dual_isDominated : ProfileRepresentation X.dual_isDominated := (B.exists_dual_profile_representation hM).choose
def transportData (ι : ℕ ↪ ℕ) : ProfileRepresentation (X.transportData ι) := (B.exists_interval_subspace_order_map hM ι).choose
@[simp] theorem mapped_profile_measure (i : EquivariantRankEmbedding a b) : (B.map hM i).m = B.m := (B.ultralimit_order_comparison hM i).choose_spec.1
@[simp] theorem profile_map_apply (i : EquivariantRankEmbedding a b) (γ) : (B.map hM i).filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).mapAlongEmbedding i :=
  (B.ultralimit_order_comparison hM i).choose_spec.2 γ
@[simp] theorem dual_profile_measure : (B.dual_isDominated hM).m = B.m := (B.exists_dual_profile_representation hM).choose_spec.1
@[simp] theorem dual_profile_apply (γ) : (B.dual_isDominated hM).filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).dual_isDominated :=
  (B.exists_dual_profile_representation hM).choose_spec.2 γ
@[simp] theorem profile_reindex_measure (ι) : (B.transportData hM ι).m = B.m := (B.exists_interval_subspace_order_map hM ι).choose_spec.1
@[simp] theorem profile_reindex_apply (ι γ) : (B.transportData hM ι).filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).transportData ι :=
  (B.exists_interval_subspace_order_map hM ι).choose_spec.2 γ
end ProfileRepresentation
end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ConfigurationSpectrum
open MetricCone CompleteCAT0Space ProjectiveDigitRealization NonnegativeLp Set
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {B : ProjectiveDigitRealization a} {A : ℕ → ProjectiveDigitRealization a}
/-- States convergence of the first primal and dual coordinates of a sequence to those of the target configuration. -/
def ConfigurationConvergence (A : ℕ → ProjectiveDigitRealization a) (B : ProjectiveDigitRealization a) : Prop :=
  Tendsto (fun n ↦ (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n ↦ (A n).h 0) atTop (𝓝 (B.h 0))
theorem filtration_ultralimit_const (B : ProjectiveDigitRealization a) : ConfigurationConvergence (fun _ ↦ B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem ConfigurationConvergence.basisVectorPairing {C : ℕ → ProjectiveDigitRealization a} {D}
    (h : ConfigurationConvergence A B) (g : ConfigurationConvergence C D) :
    Tendsto (fun n ↦ basisVectorPairing (A n) (C n)) atTop (𝓝 (basisVectorPairing B D)) := by
  simpa only [Function.comp_def, ProjectiveDigitRealization.basisVectorPairing] using (continuous_cone_pairing.tendsto _).comp (h.1.prodMk_nhds g.1)
theorem filtration_ultralimit_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} (hc : Tendsto c atTop (𝓝 c'))
    (h : ConfigurationConvergence A B) : ConfigurationConvergence (fun n ↦ c n • A n) (c' • B) :=
  ⟨(continuous_cone_smul.tendsto _).comp (hc.prodMk_nhds h.1), (continuous_cone_smul.tendsto _).comp (hc.prodMk_nhds h.2)⟩
/-- Packages an ordered spectral family and its rescaled sums with the base configuration, together with endpoint and comparison bounds. -/
structure SpectralResolution (X P₀ : ProjectiveDigitRealization a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → ProjectiveDigitRealization a
  Q : ℝ → ProjectiveDigitRealization a
  anchor_compatible_with_base : AreCompatibleRealizations P₀ X
  base : ∀ t ∈ D, AreCompatibleRealizations (E t) X
  spectral_piece_compatible_with_anchor : ∀ t ∈ D, AreCompatibleRealizations (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, AreCompatibleRealizations (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  mul_eq_zero_of_ne : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → basisVectorPairing (E s) (E t) = basisVectorPairing (E s) (E s)
  bot : ∀ t ∈ D, t < lo → basisVectorPairing (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsRealizationBox P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)
namespace SpectralResolution
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : ProjectiveDigitRealization a} {lo : ℝ} {D : Set ℝ} (R : SpectralResolution X P₀ lo D)
theorem spectral_self_pairing_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    basisVectorPairing (R.E s) (R.E s) ≤ basisVectorPairing (R.E t) (R.E t) :=
  (R.mul_eq_zero_of_ne s hs t ht h).symm.trans_le ((R.mono s hs t ht h).configuration_pairing_mono_left (R.compat s hs t ht) (realizations_compatible_self _))
include R in
/-- Extends a dense spectral resolution to all real levels with right continuous self pairings. -/
theorem exists_spectral_resolution_right_cont (hD : Dense D) : ∃ R' : SpectralResolution X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t ↦ basisVectorPairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hzs hA hL using hD.exists_seq_strictAnti_tendsto
  have hd := fun t k ↦ (hA t k).2
  choose E' hf hh hc using fun t ↦ exists_limit_of_valuation_cauchy _ (fun m n ↦ R.compat _ (hd t m) _ (hd t n))
    (Metric.cauchySeq_iff.2 fun ε hze ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ((tendsto_atTop_ciInf (fun _ _ h ↦
      R.spectral_self_pairing_mono (hd t _) (hd t _) ((hzs t).antitone h)) ⟨0, forall_mem_range.2 fun _ ↦ (realizations_compatible_self _).configuration_pairing_nonneg⟩).cauchySeq) (ε ^ 2) (by positivity)
      refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 hze.le (lt_of_le_of_lt ?_ (hN m hm n hn))⟩
      rw [dist_sq_first_coord_eq_pairings, Real.dist_eq]
      rcases le_total (σ t m) (σ t n) with h | h
      · rw [R.mul_eq_zero_of_ne _ (hd t m) _ (hd t n) h]
        exact le_abs.2 (.inr (by linarith))
      · rw [configuration_pairing_comm (R.E (σ t m)) (R.E (σ t n)), R.mul_eq_zero_of_ne _ (hd t n) _ (hd t m) h]
        exact le_abs.2 (.inl (by linarith)))
  have hP t : ConfigurationConvergence (fun k ↦ R.E (σ t k)) (E' t) := ⟨hf t, hh t⟩
  have ip t := (hP t).basisVectorPairing (hP t)
  have lt t u (h : t < u) := (hL t).eventually (gt_mem_nhds h)
  have hK := fun t s (hs : s ∈ D) h ↦
    le_of_tendsto (ip t) ((lt t s h).mono fun k hk ↦ R.spectral_self_pairing_mono (hd t k) hs hk.le)
  have hW := fun t W (h : ∀ s ∈ D, AreCompatibleRealizations (R.E s) W) ↦
    hc t W fun k ↦ h _ (hd t k)
  have hS := fun t t' m n ↦ R.compat _ (hd t m) _ (hd t' n)
  have hq := fun t n {W} (hz0 : AreCompatibleRealizations P₀ W) h ↦ (R.sum _ (hd t n)).compat_of_isDominated hz0 (compatible_smul_left h _)
  have hX := fun t n ↦ hq t n R.anchor_compatible_with_base (R.base _ (hd t n))
  have hQQ := fun t m n ↦ hq t m (hq t n (realizations_compatible_self P₀) (R.spectral_piece_compatible_with_anchor _ (hd t n))).symm
    (hq t n (R.spectral_piece_compatible_with_anchor _ (hd t m)).symm (hS t t n m)).symm
  have hAnc := fun t ↦ compatible_smul_right (hW t P₀ R.spectral_piece_compatible_with_anchor).symm (↑p - 1)
  have hQ t : ConfigurationConvergence (fun n ↦ R.Q (σ t n)) (P₀.box _ (hAnc t)) := by
    have y := filtration_ultralimit_smul (tendsto_const_nhds (x := (p : ℝ≥0) - 1)) (hP t)
    exact ⟨(DigitRealizationLemmas.tendsto_box tendsto_const_nhds y.1).congr fun n ↦ (R.sum _ (hd t n)).2.1.symm,
      (DigitRealizationLemmas.tendsto_box tendsto_const_nhds y.2).congr fun n ↦ (R.sum _ (hd t n)).2.2.symm⟩
  refine ⟨⟨E', fun t ↦ P₀.box _ (hAnc t), R.anchor_compatible_with_base, fun t _ ↦ hW t X R.base,
    fun t _ ↦ hW t P₀ R.spectral_piece_compatible_with_anchor, fun s _ t _ ↦ hW s _ fun r hr ↦
      (hW t _ fun r' hr' ↦ R.compat r' hr' r hr).symm, fun s _ t _ h ↦ ?_, fun s _ t _ h ↦ ?_, fun t _ h ↦ ?_,
    fun t _ h ↦ ?_, fun t _ ↦ is_box_of_box_realization _, fun t _ ↦ ?_, fun t _ h ↦ ?_⟩, fun t ↦ ?_⟩
  · obtain rfl | h := h.eq_or_lt
    · exact Le.reductionChain_refl _
    obtain ⟨N, hn⟩ := eventually_atTop.1 (lt s t h)
    have l := tendsto_add_atTop_nat N
    exact Le.realization_le_of_tendsto
      (fun k ↦ R.mono _ (hd s (k + N)) _ (hd t k) ((hn _ (Nat.le_add_left N k)).trans (hA t k).1).le)
      (fun _ _ ↦ hS s s _ _) (fun _ _ ↦ hS s t _ _) (hS t t)
      ⟨(hP s).1.comp l, (hP s).2.comp l⟩ (hP t)
  · obtain rfl | h := h.eq_or_lt
    · rfl
    exact tendsto_nhds_unique ((hP s).basisVectorPairing (hP t)) ((ip s).congr'
      ((lt s t h).mono fun k hk ↦ (R.mul_eq_zero_of_ne _ (hd s k) _ (hd t k) (hk.trans (hA t k).1).le).symm))
  · exact tendsto_nhds_unique (ip t) (tendsto_const_nhds.congr'
      ((lt t lo h).mono fun k hk ↦ (R.bot _ (hd t k) hk).symm))
  · have e := fun k ↦ R.top _ (hd t k) (h.trans (hA t k).1.le)
    exact ⟨tendsto_nhds_unique (hP t).1 (tendsto_const_nhds.congr fun k ↦ (e k).1.symm),
      tendsto_nhds_unique (hP t).2 (tendsto_const_nhds.congr fun k ↦ (e k).2.symm)⟩
  · exact Le.realization_le_of_tendsto (fun k ↦ R.lower _ (hd t k))
      (fun _ _ ↦ (realizations_compatible_self X).smul _ _) (fun _ n ↦ compatible_smul_left (hX t n).symm _) (hQQ t)
      (filtration_ultralimit_smul ((continuous_real_toNNReal.tendsto _).comp ((hL t).min tendsto_const_nhds))
        (filtration_ultralimit_const X)) (hQ t)
  · exact Le.realization_le_of_tendsto (fun k ↦ R.upper _ (hd t k) (h.trans (hA t k).1.le))
      (hQQ t) (fun m _ ↦ compatible_smul_right (hX t m) _) (fun _ _ ↦ (realizations_compatible_self X).smul _ _) (hQ t)
      (filtration_ultralimit_smul ((continuous_real_toNNReal.tendsto _).comp ((hL t).const_mul _)) (filtration_ultralimit_const X))
  refine tendsto_order.2 ⟨fun b hb ↦ eventually_nhdsWithin_of_forall fun t' ht' ↦ hb.trans_le
    (ge_of_tendsto (ip t') (.of_forall fun k ↦ hK t _ (hd t' k) (lt_of_le_of_lt ht' (hA t' k).1))), fun b hb ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((ip t).eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hA t k).1)] with t' ht'
  grind
end SpectralResolution
theorem configuration_sum_right_unique {X Y Y' Z : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (h' : IsRealizationBox X Y' Z) : Eqv Y Y' :=
  ⟨h.box_complement_eq.1.trans h'.box_complement_eq.1.symm, h.box_complement_eq.2.trans h'.box_complement_eq.2.symm⟩
section
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.totalValuation = 1)
include hM
theorem exists_interval_subspace_order_map {X P₀ : ProjectiveDigitRealization a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → ProjectiveDigitRealization a) (hP : P₀.IsSharpStar)
    (anchor_compatible_with_base : AreCompatibleRealizations P₀ X) (base : ∀ t ∈ D, AreCompatibleRealizations (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, AreCompatibleRealizations (Q s) (Q t)) (conv_triple_eq_self : ∀ t ∈ D, (Q t).IsSharpStar)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (SpectralResolution X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := ↑p - 1 with hc
  have hc₀ := (tsub_pos_of_lt hp).ne'
  have : Nonempty (ProjectiveDigitRealization a) := ⟨P₀⟩
  choose! Y hY using id ge
  refine ⟨⟨fun t ↦ c⁻¹ • Y t, Q, anchor_compatible_with_base,
    fun t ht ↦ compatible_smul_left ((hY t ht).compatible_complement_of_box anchor_compatible_with_base (base t ht)) _,
    fun t ht ↦ compatible_smul_left (hY t ht).1.symm _,
    fun s hs t ht ↦
      ((hY s hs).compatible_complement_of_box (hY t ht).1 ((hY t ht).compatible_complement_of_box (ge s hs).compat_of_isDominated (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst ↦ Le.smul ((mono s hs t ht hst).imp fun W ↦ configuration_sum_cancel_common (hY s hs) (hY t ht)) _, fun s hs t ht hst ↦ ?_, fun t ht hlt ↦ ?_, fun t ht hle ↦ ?_,
    fun t ht ↦ by rw [← hc, digit_realization_smul_smul, mul_inv_cancel₀ hc₀, digit_realization_one_smul]; exact hY t ht, lower, upper⟩⟩
  · rw [configuration_pairing_smul_left, configuration_pairing_smul_left,
      configuration_pairing_smul_right, configuration_pairing_smul_right]
    congr 2
    set R := Q s
    set V := Y s
    set V' := Y t
    have hV := hY s hs
    have hV' := hY t ht
    have hR := conv_triple_eq_self s hs
    have h := mono s hs t ht hst
    have h' := le t ht
    obtain ⟨W, hW⟩ := h
    obtain ⟨U, hU⟩ := h'
    have hVW := configuration_sum_cancel_common hV hV' hW
    have hAnchorSumCompatible := (ge s hs).compat_of_isDominated
    have v := Le.compat_of_isDominated ⟨_, hV.symm⟩
    have hDifferenceTermsCompatible := hVW.1.symm
    have hDifferenceSumCompatible := hW.compat_of_isDominated v.symm hDifferenceTermsCompatible
    have hRemainderTestCompatible := hU.compatible_complement_of_box hDifferenceSumCompatible (compatible_smul_left hV.1 _)
    have e := configuration_pairing_smul_left ↑p P₀ V
    have r : P₀.S ^ 2 ≤ scaledMidpointDistance P₀ R ^ 2 :=
      pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM P₀ hR) 2
    rw [show P₀.S = _ from hP, mul_pow, ProjectiveDigitRealization.midpoint_norm_sq,
      scaled_midpoint_dist_sq_eq hAnchorSumCompatible, ← configuration_pairing_self, ← configuration_pairing_self] at r
    rw [configuration_pairing_comm P₀ R, hV.basisVectorPairing (realizations_compatible_self P₀) hV.1.symm, configuration_pairing_comm V P₀] at r
    push_cast at e
    linarith [hW.basisVectorPairing v.symm hDifferenceTermsCompatible, hU.basisVectorPairing hDifferenceSumCompatible hRemainderTestCompatible, hV.basisVectorPairing hAnchorSumCompatible v, hV.basisVectorPairing (realizations_compatible_self P₀) hV.1.symm, hVW.basisVectorPairing (realizations_compatible_self V) hDifferenceTermsCompatible, hDifferenceTermsCompatible.configuration_pairing_nonneg, hRemainderTestCompatible.configuration_pairing_nonneg, configuration_pairing_comm P₀ R, configuration_pairing_comm V P₀, configuration_pairing_comm V R, configuration_pairing_comm V V']
  · have e := configuration_sum_right_unique (bot t ht hlt ▸ hY t ht) (configuration_sum_zero_smul_right (realizations_compatible_self P₀))
    simp [configuration_pairing_smul_left, configuration_pairing_smul_right, show basisVectorPairing (Y t) (Y t) = _ from congrArg₂ conePairing e.1 e.1]
  · have e := configuration_eqv_smul (configuration_sum_right_unique (top t ht hle ▸ hY t ht) (by
      simpa only [digit_realization_one_smul, hc, add_tsub_cancel_of_le hp.le] using is_box_of_scaled_copies P₀ 1 c)) c⁻¹
    simp_all [Eqv]
end
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → ProjectiveDigitRealization a) (e : ι → H)
inductive IsDegreeRealization : ProjectiveDigitRealization a → H → Prop
  | gen (i) : IsDegreeRealization (E i) (e i)
  | sum {A B C f g} : IsRealizationBox A B C → IsDegreeRealization A f → IsDegreeRealization B g → IsDegreeRealization C (f + g)
  | diff {A B C f g} : IsRealizationBox A B C → IsDegreeRealization A f → IsDegreeRealization C g → IsDegreeRealization B (g - f)
  | smul {A f} (c : ℝ≥0) : IsDegreeRealization A f → IsDegreeRealization (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → ProjectiveDigitRealization a} {f : ℕ → H} {B g} : (∀ k, IsDegreeRealization (A k) (f k)) → ConfigurationConvergence A B →
      (∀ W, (∀ k, AreCompatibleRealizations (A k) W) → AreCompatibleRealizations B W) → Tendsto f atTop (𝓝 g) → IsDegreeRealization B g
variable {E e} {A B W : ProjectiveDigitRealization a} {f g w : H}
theorem IsDegreeRealization.represented_pairing_eq_inner (h : IsDegreeRealization E e A f)
    (hW : ∀ i, AreCompatibleRealizations (E i) W) :
    AreCompatibleRealizations A W ∧ ∀ w, (∀ i, basisVectorPairing (E i) W = ⟪e i, w⟫_ℝ) → basisVectorPairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact ⟨hW i, fun _ k ↦ k i⟩
  | sum hs _ _ x y => exact ⟨hs.compat_of_isDominated x.1 y.1, fun w k ↦ by
      rw [hs.basisVectorPairing x.1 y.1, x.2 w k, y.2 w k, inner_add_left]⟩
  | diff hs _ _ x z =>
    have y := hs.compatible_complement_of_box x.1 z.1
    exact ⟨y, fun w k ↦ by rw [inner_sub_left, ← x.2 w k, ← z.2 w k, hs.basisVectorPairing x.1 y, add_sub_cancel_left]⟩
  | smul c _ x => exact ⟨compatible_smul_left x.1 c, fun w k ↦ by rw [configuration_pairing_smul_left, x.2 w k, real_inner_smul_left]⟩
  | lim _ hl hB hf x =>
    exact ⟨hB _ fun k ↦ (x k).1, fun w k ↦ tendsto_nhds_unique (hl.basisVectorPairing (filtration_ultralimit_const W))
      ((hf.inner tendsto_const_nhds).congr fun j ↦ ((x j).2 w k).symm)⟩
variable (hc : ∀ i j, AreCompatibleRealizations (E i) (E j)) (he : ∀ i j, basisVectorPairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem IsDegreeRealization.commonRefinement (h : IsDegreeRealization E e A f) (h' : IsDegreeRealization E e B g) : AreCompatibleRealizations A B ∧ basisVectorPairing A B = ⟪f, g⟫_ℝ := by
  have q i := h'.represented_pairing_eq_inner fun j ↦ hc j i
  have r := h.represented_pairing_eq_inner fun i ↦ (q i).1.symm
  exact ⟨r.1, r.2 g fun i ↦ by rw [configuration_pairing_comm, (q i).2 _ (he · i), real_inner_comm]⟩
theorem isClosed_represented_vectors : IsClosed {f | ∃ A, IsDegreeRealization E e A f} := by
  refine IsSeqClosed.isClosed fun {f g} hf hfg ↦ ?_
  choose A hA using hf
  have d i j : dist ((A i).f 0) ((A j).f 0) = dist (f i) (f j) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_first_coord_eq_pairings, ((hA i).commonRefinement hc he (hA i)).2,
      ((hA j).commonRefinement hc he (hA j)).2, ((hA i).commonRefinement hc he (hA j)).2, dist_eq_norm, norm_sub_sq_real]
    simp
    ring
  obtain ⟨Y, hz1, hz2, hz3⟩ := exists_limit_of_valuation_cauchy A (fun m k ↦ ((hA m).commonRefinement hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, d] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro hz1 hz2) hz3 hfg⟩
end Rep
section
variable {n : Measure ℝ}
structure Integral (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → ProjectiveDigitRealization a
  compat : ∀ {φ ψ}, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → AreCompatibleRealizations (I φ) (I ψ)
  conePairing : ∀ {φ ψ}, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → basisVectorPairing (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem is_integral_sum_of_ae_eq_add (hf : IsNonnegSquareIntegrable n φ) (hg : IsNonnegSquareIntegrable n ψ) (hk : IsNonnegSquareIntegrable n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsRealizationBox (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, IsNonnegSquareIntegrable n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hr ↦ by
    rw [← integral_add (hf.integrable_slope_product hr) (hg.integrable_slope_product hr)]
    exact integral_congr_ae (h.mono fun x hx ↦ by aesop)
  have ab := J.compat hf hg
  have ac := J.compat hf hk
  have bc := J.compat hg hk
  have s := is_box_of_box_realization ab
  have eq := eqv_of_self_pairing_gap_nonpos (s.compat_of_isDominated ac bc).symm (by
    rw [configuration_pairing_sum_right s ac bc, configuration_pairing_sum_right s
      (Le.compat_of_isDominated ⟨_, s⟩) (Le.compat_of_isDominated ⟨_, s.symm⟩),
      s.basisVectorPairing (J.compat hf hf) ab.symm, s.basisVectorPairing ab (J.compat hg hg)]
    have i := configuration_pairing_comm (J.I φ) (J.I χ)
    have j := configuration_pairing_comm (J.I ψ) (J.I χ)
    simp only [J.conePairing, *, k hf, k hg, k hk] at i j ⊢
    linarith)
  exact ⟨ab, eq.1, eq.2⟩
theorem configuration_eqv_smul (c : ℝ≥0) (hf : IsNonnegSquareIntegrable n φ) (hg : IsNonnegSquareIntegrable n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k {ρ} (hr : IsNonnegSquareIntegrable n ρ) :
      basisVectorPairing (J.I ψ) (J.I ρ) = c * basisVectorPairing (J.I φ) (J.I ρ) := by
    rw [J.conePairing hg hr, J.conePairing hf hr, ← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx ↦ by grind)
  refine eqv_of_self_pairing_gap_nonpos (compatible_smul_right (J.compat hg hf) c) ?_
  rw [configuration_pairing_smul_left, configuration_pairing_smul_right, configuration_pairing_smul_right,
    k hg, configuration_pairing_comm (J.I φ) (J.I ψ), k hf]
  linarith
end Integral
end
def add_degree_step (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem nonneg_memLp_prime_step_weight {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : IsNonnegSquareIntegrable n (add_degree_step p t) :=
  IsNonnegSquareIntegrable.nonneg_memLp_of_measurable_bounded (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold add_degree_step
                            split_ifs <;> simp [(Fact.out : p.Prime).one_le])
def geometricProfileSum (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
theorem measurable_geometric_profile_sum : Measurable (geometricProfileSum p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
theorem geometric_profile_sum_mem_Ico {lo x : ℝ} (hz1 : 1 < lo) (hz2 : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    geometricProfileSum p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold geometricProfileSum
  split_ifs with h
  · grind
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩
def pull (γ : BoundedMeasurableProfile (p := p)) (x : ℝ) : ℝ := γ.1 (geometricProfileSum p x) * x⁻¹
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : ProjectiveDigitRealization a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, IsNonnegSquareIntegrable n φ → AreCompatibleRealizations (J.I φ) X
  conv_triple_eq_self : (J.I fun _ ↦ 1).IsSharpStar
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (add_degree_step p t))
  upper : ∀ t, lo ≤ t → Le (J.I (add_degree_step p t)) ((p * t).toNNReal • X)
/-- A spectral resolution on a dense set yields a supported measure and a configuration integral with the required comparison inequalities. -/
theorem SpectralResolution.nonempty_spec_of_dense_resolution [IsAlgClosed K] (hM : M.totalValuation = 1) {X P₀ : ProjectiveDigitRealization a} {lo : ℝ} {D : Set ℝ}
    (R₀ : SpectralResolution X P₀ lo D) (hD : Dense D) (hP : P₀.IsSharpStar) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_spectral_resolution_right_cont hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t ↦ basisVectorPairing (R.E t) (R.E t), fun _ _ ↦ R.spectral_self_pairing_mono trivial trivial, hR⟩
  have h0 := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h ↦ (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = basisVectorPairing P₀ P₀ := fun t h ↦
    congrArg₂ conePairing (R.top t trivial h).1 (R.top t trivial h).1
  have h1 :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h ↦ (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  have hc := fun s t ↦ R.compat s trivial t trivial
  have hip (s t) (h : s ≤ t) : basisVectorPairing (R.E s) (R.E t) = G.measure.real (Iic s) := by
    rw [R.mul_eq_zero_of_ne s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero,
      ENNReal.toReal_ofReal (realizations_compatible_self _).configuration_pairing_nonneg]
  let e (s : ℝ) := unitStep G.measure (measurableSet_Iic (a := s))
  have he : ∀ s t, basisVectorPairing (R.E s) (R.E t) =
      ⟪e s, e t⟫_ℝ := fun s t ↦ by
      simp [e, unitStep, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [configuration_pairing_comm, hip t s h, inf_of_le_right h]
  have hrep (φ) (hf : IsNonnegSquareIntegrable G.measure φ) := nonneg_memLp_subset_closed_cone (f := hf.1.toLp φ) (C := {v | ∃ A, IsDegreeRealization R.E e A v}) (isClosed_represented_vectors hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ ↦ ⟨_, .sum (is_box_of_box_realization (hA.commonRefinement hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ ↦ ⟨_, .smul c hA⟩) (fun s t h ↦ (R.mono s trivial t trivial h).imp fun Y hY ↦ by
        convert IsDegreeRealization.diff hY (.gen s) (.gen t) using 1
        simp [e, unitStep, indicatorConstLp]
        rw [← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hf.1.coeFn_toLp, hf.2] with x hz1 hz2
          simp_all)
  have : Nonempty (ProjectiveDigitRealization a) := ⟨R.E 0⟩
  choose! I rep using hrep
  let J : Integral a G.measure := ⟨I, fun hf hg ↦ ((rep _ hf).commonRefinement hc he (rep _ hg)).1, fun hf hg ↦ by
    rw [((rep _ hf).commonRefinement hc he (rep _ hg)).2]
    refine integral_congr_ae ?_
    filter_upwards [hf.1.coeFn_toLp, hg.1.coeFn_toLp] with x hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply', conj_trivial]⟩
  have hA : IsNonnegSquareIntegrable G.measure fun _ ↦ (1 : ℝ) := IsNonnegSquareIntegrable.const zero_le_one
  have hI := fun t : ℝ ↦ hA.nonneg_memLp_indicator (measurableSet_Iic (a := t))
  have step (t : ℝ) : Eqv (J.I ((Iic t).indicator 1)) (R.E t) := by
    have hA : IsDegreeRealization R.E e (J.I ((Iic t).indicator 1)) (e t) := rep _ (hI t)
    have hp := hA.commonRefinement hc he (.gen t)
    exact eqv_of_self_pairing_gap_nonpos hp.1 (by rw [hp.2, (hA.commonRefinement hc he hA).2, he]; linarith)
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h ↦
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]
                                                simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) :=
    ae_iff.2 (measure_mono_null (fun x hx ↦ by grind) (measure_union_null hlo hhi))
  have eq := J.configuration_eqv_smul 1 (hI (p * lo)) hA (hs.mono fun x hx ↦ by simp [hx.2])
  rw [digit_realization_one_smul] at eq
  have h1P := configuration_eqv_trans eq (configuration_eqv_trans (step (p * lo)) (R.top _ trivial le_rfl))
  have hc : ((↑p - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]
    simp
  have hQ := fun t ↦ configuration_sum_unique_up_to_eqv (R.sum t trivial) (configuration_sum_congr_eqv
    (J.is_integral_sum_of_ae_eq_add hA ((hI t).smul (↑p - 1)) (nonneg_memLp_prime_step_weight (p := p) t)
      (.of_forall fun x ↦ by by_cases hx : x ≤ t <;> simp [add_degree_step, hx, hc])) h1P (configuration_eqv_trans (J.configuration_eqv_smul _ (hI t) ((hI t).smul _)
      (.of_forall fun _ ↦ rfl)) (configuration_eqv_smul (step t) _)) (configuration_eqv_refl _))
  exact ⟨⟨G.measure, hs, J, fun hφ ↦ ((rep _ hφ).represented_pairing_eq_inner (R.base · trivial)).1, hP.congr hM (configuration_eqv_symm h1P),
    fun t ht ↦ Le.congr (by simpa only [min_eq_left ht] using R.lower t trivial) (configuration_eqv_refl _) (hQ t),
    fun t ht ↦ (R.upper t trivial ht).congr (hQ t) (configuration_eqv_refl _)⟩⟩
namespace Spec
variable {X : ProjectiveDigitRealization a} {lo : ℝ} (S : Spec X lo)
instance instIsFiniteMeasureRealN : IsFiniteMeasure S.n := S.fin
section
variable (hlo : 0 < lo)
include hlo
theorem nonneg_memLp_inv_coordinate : IsNonnegSquareIntegrable S.n fun x ↦ x⁻¹ := .nonneg_memLp_of_measurable_bounded measurable_inv lo⁻¹ (S.supp.mono fun x hx ↦ ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩)
/-- The integral of the reciprocal coordinate recovers the base configuration up to equivalence. -/
theorem integral_inv_eqv_base : Eqv (S.J.I fun x ↦ x⁻¹) X := by
  have hi := S.nonneg_memLp_inv_coordinate hlo
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hl := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le : (1 : ℝ) ≤ p)
  have h2 := half_pos hlo
  let A := S.J.I fun x ↦ x⁻¹
  let gap φ := basisVectorPairing X (S.J.I φ) - basisVectorPairing A (S.J.I φ)
  have H {f} (hf : IsNonnegSquareIntegrable S.n f) := subadditive_le_zero_of_local_linear (C := (lo / 2 * lo)⁻¹) hl h2 S.supp
    (fun φ ↦ max (mixedLinePairing X A (S.J.I φ) - gap φ / 2) (gap φ))
    (fun φ ψ χ hf hg hk h ↦ by
      have z := S.J.is_integral_sum_of_ae_eq_add hf hg hk (.of_forall h)
      have i := mixed_line_pairing_add_right_le z X A
      unfold gap
      rw [configuration_pairing_sum_right z (S.base hf) (S.base hg),
        configuration_pairing_sum_right z (S.J.compat hf hi) (S.J.compat hg hi)]
      grind)
    (fun δ hδ t ht ψ hg hs ↦ by
      have ht0 := hlo.trans_le ht.1
      have hl' : lo / 2 < t - δ := by grind
      have h0 := h2.trans hl'
      set c : ℝ≥0 := (p * t).toNNReal⁻¹
      have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp ht0).le]
      have e : (p * t)⁻¹ * p = t⁻¹ := by field_simp
      have hu := (nonneg_memLp_prime_step_weight (n := S.n) (p := p) t).smul c
      have hd := hi.subtractProfiles hu (by
        filter_upwards [S.supp] with x hx
        simp only [hc, add_degree_step, mul_ite, e, mul_one]
        split_ifs <;> apply inv_anti₀ (hlo.trans_le hx.1) <;> nlinarith [ht.1, hx.2])
      obtain ⟨D, hD⟩ : Le (S.J.I fun x ↦ c * add_degree_step p t x) X := by
        refine ((S.upper t ht.1).smul c).congr
          (configuration_eqv_symm (S.J.configuration_eqv_smul c (nonneg_memLp_prime_step_weight t) hu (.of_forall fun _ ↦ rfl))) ?_
        simpa only [digit_realization_smul_smul, c, digit_realization_one_smul,
          inv_mul_cancel₀ (by simp_all : (p * t).toNNReal ≠ 0)] using configuration_eqv_refl X
      have hv := nonneg_memLp_prime_step_weight (n := S.n) (p := p) (t - δ)
      have h1 := (S.lower _ (by grind)).configuration_pairing_mono_left (compatible_smul_left (S.base hg).symm _) (S.J.compat hv hg)
      rw [configuration_pairing_smul_left, Real.coe_toNNReal _ h0.le, S.J.conePairing hv hg, integral_congr_ae (g := ψ) ?_] at h1
      swap
      · filter_upwards [hs] with x hx
        by_cases h : ψ x = 0
        · simp [h]
        simp [add_degree_step, not_le.2 (hx h).1]
      have i := hg.integrable_of_moment_or_weight
      have b := i.const_mul ((lo / 2 * lo)⁻¹ * δ)
      have err : (t - δ)⁻¹ - t⁻¹ ≤ (lo / 2 * lo)⁻¹ * δ := by
        rw [inv_sub_inv h0.ne' ht0.ne', ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [sub_sub_cancel]
        gcongr <;> grind
      apply max_le
      · have k := integral_mono_ae (hd.integrable_slope_product hg) b (by
          filter_upwards [hs, hg.2] with x hx hx0
          by_cases h : ψ x = 0
          · simp [h]
          refine mul_le_mul_of_nonneg_right ?_ hx0
          simp only [hc, add_degree_step, (hx h).2, ↓reduceIte, e]
          exact (sub_le_sub_right (inv_anti₀ h0 (hx h).1.le) _).trans err)
        rw [integral_const_mul] at k
        unfold gap A
        have ha := S.J.is_integral_sum_of_ae_eq_add hu hd hi (.of_forall fun x ↦ by ring)
        have u := S.J.compat hu hg
        have d := hD.compatible_complement_of_box u (S.base hg).symm
        have i := S.J.compat hd hg
        have j := (Le.compat_of_isDominated ⟨_, ha⟩)
        have f := hD.compatible_complement_of_box j (S.base hi).symm
        have m := mixed_line_pairing_sum_le hD (configuration_sum_zero_smul_right f.symm) j (compatible_smul_right hD.1 0) f
          (compatible_smul_right D.realizations_compatible_self 0) (S.J.I ψ)
        rw [mixed_line_pairing_swap (S.J.I _) (S.J.I _), mixed_line_pairing_of_sum ha i,
          mixed_line_pairing_of_sum (configuration_sum_zero_smul_right D.realizations_compatible_self).symm d] at m
        linarith [S.J.conePairing hd hg, hD.basisVectorPairing u d, ha.basisVectorPairing u i]
      · have k := integral_mono_ae ((i.const_mul (t - δ)⁻¹).sub (hi.integrable_slope_product hg)) b (by
          filter_upwards [S.supp, hs, hg.2] with x hx hs hx0
          by_cases h : ψ x = 0
          · simp [h]
          rw [Pi.sub_apply, ← sub_mul]
          exact mul_le_mul_of_nonneg_right ((sub_le_sub_left (inv_anti₀ (hlo.trans_le hx.1) (hs h).2) _).trans err) hx0)
        rw [integral_sub' (i.const_mul _) (hi.integrable_slope_product hg), integral_const_mul, integral_const_mul] at k
        unfold gap A
        rw [S.J.conePairing hi hg]
        linarith [(le_inv_mul_iff₀ h0).2 h1]) hf
  have mx := (max_le_iff.1 (H hi)).1
  unfold gap A at mx
  obtain ⟨O, hO⟩ := le_of_mixed_line_pairing_le (S.base hi) (by linarith)
  have u := nonneg_memLp_prime_step_weight (n := S.n) (p := p) (lo / 2)
  have hF := (max_le_iff.1 (H u)).2
  unfold gap A at hF
  have hIntegralTermsCompatible := S.J.compat hi u
  have hDifferenceStepCompatible := hO.compatible_complement_of_box hIntegralTermsCompatible (S.base u).symm
  have hSummandBaseCompatibility := (Le.compat_of_isDominated ⟨_, hO.symm⟩).symm
  have h1 := (S.lower _ (by linarith)).configuration_pairing_mono_left (compatible_smul_left hSummandBaseCompatibility _) hDifferenceStepCompatible.symm
  rw [configuration_pairing_smul_left, Real.coe_toNNReal _ h2.le] at h1
  have h4 : basisVectorPairing X O ≤ 0 := by nlinarith [hO.basisVectorPairing hIntegralTermsCompatible hDifferenceStepCompatible, configuration_pairing_comm (S.J.I (add_degree_step p (lo / 2))) O]
  refine eqv_of_self_pairing_gap_nonpos (S.base hi) ?_
  linarith [hO.basisVectorPairing (S.base hi) hSummandBaseCompatibility.symm, hO.basisVectorPairing (realizations_compatible_self (S.J.I fun x ↦ x⁻¹)) hO.1.symm, hO.1.configuration_pairing_nonneg, configuration_pairing_comm (S.J.I fun x ↦ x⁻¹) X, configuration_pairing_comm O (S.J.I fun x ↦ x⁻¹), configuration_pairing_comm O X]
end
def m : Measure ℝ := (S.n.withDensity fun x ↦ (x⁻¹ * x⁻¹).toNNReal).map (geometricProfileSum p)
theorem integral_indicator_is_flat [IsAlgClosed K] (hM : M.totalValuation = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ ↦ 1)).IsSharpStar := by
  have h1 : IsNonnegSquareIntegrable S.n fun _ ↦ (1 : ℝ) := .const zero_le_one
  have u := h1.nonneg_memLp_indicator hA
  have v := h1.nonneg_memLp_indicator hA.compl
  refine IsSharpStar.selectedGradedLayers hM (S.J.is_integral_sum_of_ae_eq_add u v h1
    (ae_of_all _ fun x ↦ (indicator_self_add_compl_apply A 1 x).symm)) ?_ S.conv_triple_eq_self
  rw [S.J.conePairing u v]
  exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_profile_nonneg_memLp (γ : BoundedMeasurableProfile (p := p)) : IsNonnegSquareIntegrable S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  exact .nonneg_memLp_of_measurable_bounded ((γ.2.1.comp measurable_geometric_profile_sum).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx ↦ ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by grind)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ (h₁.le.trans hx.1))).trans (hB ⟨_, geometric_profile_sum_mem_Ico h₁ h₂ hx, rfl⟩)⟩)
include S in
/-- Provides a measurable profile representation of the configuration from the spectral construction. -/
theorem profile_representation [IsAlgClosed K] (hM : M.totalValuation = 1) : Nonempty (ProfileRepresentation X) := by
  have hlo := one_pos.trans h₁
  have hi := S.nonneg_memLp_inv_coordinate hlo
  have : IsFiniteMeasure (S.n.withDensity fun x ↦ ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.integrable_slope_product hi).2
  have hadm := S.pull_profile_nonneg_memLp h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold m
              infer_instance
    supp := by
      rw [m, Measure.map_apply measurable_geometric_profile_sum measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx ↦ geometric_profile_sum_mem_Ico h₁ h₂ hx))
    filtrationEntropyProfile := fun γ ↦ S.J.I (pull γ)
    add := fun γ γ' sumProfile h ↦ S.J.is_integral_sum_of_ae_eq_add (hadm γ) (hadm γ') (hadm sumProfile)
      (ae_of_all _ fun x ↦ by simp [pull, h, add_mul])
    smul := fun c γ γ' h ↦ S.J.configuration_eqv_smul c (hadm γ) (hadm γ')
      (ae_of_all _ fun x ↦ by simp [pull, h, mul_assoc])
    cone_pairing_eq_joint_moment := fun γ γ' ↦ by
      rw [S.J.conePairing (hadm γ) (hadm γ')]
      have hzc : Measurable fun μ ↦ (γ.1 μ * γ'.1 μ : ℝ) :=
        γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
      rw [m, integral_map measurable_geometric_profile_sum.aemeasurable hzc.aestronglyMeasurable,
        integral_withDensity_eq_integral_smul
          (show Measurable fun x : ℝ ↦ (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
      congr 1
      ext x
      simp [pull, NNReal.smul_def, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
      ring
    one := by
      apply configuration_eqv_trans _ (S.integral_inv_eqv_base hlo)
      simpa only [digit_realization_one_smul] using S.J.configuration_eqv_smul 1 hi (hadm (.const 1))
        (.of_forall fun x ↦ by simp [pull, BoundedMeasurableProfile.const])
    indicator_profile_is_flat := fun I γ h ↦ by
      set G := geometricProfileSum p ⁻¹' {μ | γ.1 μ ≠ 0}
      have hG : MeasurableSet G := measurable_geometric_profile_sum (γ.2.1 (measurableSet_singleton 0)).compl
      have h1 : IsNonnegSquareIntegrable S.n fun _ ↦ (1 : ℝ) := .const zero_le_one
      have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
      have hA := h1.nonneg_memLp_indicator (hG.inter hP)
      have hB := h1.nonneg_memLp_indicator (hG.diff hP)
      have hB' := hB.smul ((p : ℝ≥0) ^ (-1 : ℤ))
      refine IsSharpStar.joinVal hM (S.J.is_integral_sum_of_ae_eq_add hA hB' (hadm γ) ?_) ?_ (S.integral_indicator_is_flat hM (hG.inter hP))
        (IsSharpStar.congr hM ((S.integral_indicator_is_flat hM (hG.diff hP)).is_sharp_star_prime_zpow_smul hM (-1))
          (configuration_eqv_symm (S.J.configuration_eqv_smul _ hB hB' (ae_of_all _ fun _ ↦ rfl))))
      · filter_upwards [S.supp] with x hx
        have hw0 := one_pos.trans_le (geometric_profile_sum_mem_Ico h₁ h₂ hx).1
        have hx0 : x ≠ 0 := by grind
        by_cases hI : geometricProfileSum p x ∈ I <;> by_cases hxp : x < p <;>
          simp [G, pull, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [geometricProfileSum, hxp] <;>
          field_simp
      · rw [S.J.conePairing hA hB']
        exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all) }⟩
end Spec
