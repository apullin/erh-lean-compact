module

public import DigitFiltration.Projective.CommonSlopeWitnesses
public import DigitFiltration.Projective.StarNormBounds
public import PolynomialFiltration.CellSpecialization

/-! Develops full slope witnesses and turns scaled pairing domination into order relations between compatible flat configurations. -/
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
theorem configuration_self_pairing_nonneg (A : ProjectiveDigitRealization a) : 0 ≤ basisVectorPairing A A := by rw [configuration_pairing_self]; positivity
theorem configuration_pairing_smul_left (c : ℝ≥0) (A B : ProjectiveDigitRealization a) : basisVectorPairing (c • A) B = c * basisVectorPairing A B :=
  cone_pairing_smul_left c _ _
theorem configuration_pairing_smul_right (c : ℝ≥0) (A B : ProjectiveDigitRealization a) : basisVectorPairing A (c • B) = c * basisVectorPairing A B :=
  cone_pairing_smul_right c _ _
theorem configuration_pairing_congr_eqv {A' B' : ProjectiveDigitRealization a} (h : Eqv A A') (h' : Eqv B B') : basisVectorPairing A B = basisVectorPairing A' B' :=
  congrArg₂ conePairing h.1 h'.1
theorem configuration_eqv_refl (A : ProjectiveDigitRealization a) : Eqv A A := ⟨rfl, rfl⟩
theorem configuration_eqv_symm (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem configuration_eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem configuration_eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem configuration_sum_unique_up_to_eqv {Z' : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (h' : IsRealizationBox X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem compatible_smul_left (h : AreCompatibleRealizations A B) (c : ℝ≥0) : AreCompatibleRealizations (c • A) B := by
  simpa only [digit_realization_one_smul] using h.smul c 1
theorem compatible_smul_right (h : AreCompatibleRealizations A B) (c : ℝ≥0) : AreCompatibleRealizations A (c • B) := by
  simpa only [digit_realization_one_smul] using h.smul 1 c
theorem configuration_pairing_sum_right (h : IsRealizationBox X Y Z) (hX : AreCompatibleRealizations X W) (hY : AreCompatibleRealizations Y W) :
    basisVectorPairing W Z = basisVectorPairing W X + basisVectorPairing W Y := by
  rw [configuration_pairing_comm W Z, h.basisVectorPairing hX hY, configuration_pairing_comm X, configuration_pairing_comm Y]
theorem configuration_sum_compatible_left (h : IsRealizationBox X Y Z) : AreCompatibleRealizations Z X := (Le.compat_of_isDominated ⟨Y, h⟩).symm
theorem configuration_sum_compatible_right (h : IsRealizationBox X Y Z) : AreCompatibleRealizations Z Y := configuration_sum_compatible_left h.symm
theorem dist_sq_first_coord_eq_pairings (A B : ProjectiveDigitRealization a) :
    dist (A.f 0) (B.f 0) ^ 2 = basisVectorPairing A A + basisVectorPairing B B - 2 * basisVectorPairing A B := by
  rw [dist_sq_eq_norm_sq_sub_pairing, configuration_pairing_self, configuration_pairing_self]
theorem dist_basis_dual_eq_dist_basis_vector (h : AreCompatibleRealizations A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, A.covector_realization_norm_eq (coordinate_covector_is_finite 0), B.covector_realization_norm_eq (coordinate_covector_is_finite 0),
      h.dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0)])
theorem eqv_of_self_pairing_gap_nonpos (h : AreCompatibleRealizations A B) (h0 : basisVectorPairing A A + basisVectorPairing B B - 2 * basisVectorPairing A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (dist_sq_first_coord_eq_pairings A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [dist_basis_dual_eq_dist_basis_vector h, e, dist_self])⟩
theorem configuration_sum_congr_eqv {X' Y' Z' : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (integerNodeProjectiveConv : Eqv Z Z') : IsRealizationBox X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← integerNodeProjectiveConv.1, ← hX.1, ← hY.1, h.2.1], by rw [← integerNodeProjectiveConv.2, ← hX.2, ← hY.2, h.2.2]⟩
/-- Identifies a compatible configuration as a sum from three identities for its pairings. -/
theorem is_configuration_sum_of_pairings (hAB : AreCompatibleRealizations A B) (hAC : AreCompatibleRealizations A C) (hBC : AreCompatibleRealizations B C)
    (hz1 : basisVectorPairing C A = basisVectorPairing A A + basisVectorPairing B A) (hz2 : basisVectorPairing C B = basisVectorPairing A B + basisVectorPairing B B)
    (hz3 : basisVectorPairing C C = basisVectorPairing A C + basisVectorPairing B C) : IsRealizationBox A B C := by
  have s := is_box_of_box_realization hAB
  have e := eqv_of_self_pairing_gap_nonpos (s.compat_of_isDominated hAC hBC).symm (by
    linarith [configuration_pairing_sum_right s hAC hBC, s.basisVectorPairing A.realizations_compatible_self hAB.symm, s.basisVectorPairing hAB B.realizations_compatible_self,
      configuration_pairing_sum_right s (configuration_sum_compatible_left s).symm (configuration_sum_compatible_right s).symm, configuration_pairing_comm A C,
      configuration_pairing_comm B C])
  exact ⟨hAB, e.1, e.2⟩
theorem configuration_sum_zero_smul_right (h : AreCompatibleRealizations A B) : IsRealizationBox A ((0 : ℝ≥0) • B) A :=
  ⟨compatible_smul_right h 0, by simp, by simp⟩
/-- Cancels a common summand from two configurations related by addition of a third configuration. -/
theorem configuration_sum_cancel_common {P D D' V R R' : ProjectiveDigitRealization a} (h : IsRealizationBox P D R) (h' : IsRealizationBox P D' R')
    (hV : IsRealizationBox R V R') : IsRealizationBox D V D' := by
  have hSumResultsCompatible := (hV.compatible_complement_of_box (configuration_sum_compatible_left h) (configuration_sum_compatible_left h')).symm
  have hFirstDifferenceCompatible := h.compatible_complement_of_box hSumResultsCompatible hV.1
  have hDifferenceTermCompatible := (h'.compatible_complement_of_box h.1 (h.compatible_complement_of_box (configuration_sum_compatible_left h').symm
    (configuration_sum_compatible_left hV).symm).symm).symm
  have hSecondDifferenceCompatible := (h'.compatible_complement_of_box hSumResultsCompatible (configuration_sum_compatible_right hV)).symm
  have lin : ∀ U, AreCompatibleRealizations P U → AreCompatibleRealizations D U → AreCompatibleRealizations V U → AreCompatibleRealizations D' U →
      basisVectorPairing D' U = basisVectorPairing D U + basisVectorPairing V U := fun U hP hD hV' hD' => by
    have hR := h.compat_of_isDominated hP hD
    linarith [hV.basisVectorPairing hR hV', h.basisVectorPairing hP hD, h'.basisVectorPairing hP hD']
  exact is_configuration_sum_of_pairings hFirstDifferenceCompatible hDifferenceTermCompatible hSecondDifferenceCompatible (lin D h.1 D.realizations_compatible_self hFirstDifferenceCompatible.symm hDifferenceTermCompatible.symm)
    (lin V hSumResultsCompatible hFirstDifferenceCompatible V.realizations_compatible_self hSecondDifferenceCompatible.symm)
    (lin D' h'.1 hDifferenceTermCompatible hSecondDifferenceCompatible D'.realizations_compatible_self)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- Bounds a mixed line pairing by half the pairing difference plus the pairing contribution of the other summand. -/
theorem mixed_pairing_le_sub_add_summand {R D π : ProjectiveDigitRealization a} (hX : IsRealizationBox R D X) (hA : IsRealizationBox R C A) (hCrossComparison : AreCompatibleRealizations X A)
    (hR : AreCompatibleRealizations R π) (hFirstSumTestCompatible : AreCompatibleRealizations X π) (hSecondSumTestCompatible : AreCompatibleRealizations A π) :
    mixedLinePairing X A π ≤ (basisVectorPairing X π - basisVectorPairing A π) / 2 + basisVectorPairing C π := by
  have hRA := (configuration_sum_compatible_left hA).symm
  have hDA := hX.compatible_complement_of_box hRA hCrossComparison
  have hFirstComplementTestCompatible := hX.compatible_complement_of_box hR hFirstSumTestCompatible; have hSecondComplementTestCompatible := hA.compatible_complement_of_box hR hSecondSumTestCompatible
  have sub := mixed_line_pairing_sum_le hX (configuration_sum_zero_smul_right hDA.symm) hRA (compatible_smul_right hX.1 0) hDA
    (compatible_smul_right D.realizations_compatible_self 0) π
  rw [mixed_line_pairing_swap R A, mixed_line_pairing_of_sum hA hSecondComplementTestCompatible, mixed_line_pairing_of_sum (configuration_sum_zero_smul_right D.realizations_compatible_self).symm hFirstComplementTestCompatible] at sub
  linarith [hX.basisVectorPairing hR hFirstComplementTestCompatible, hA.basisVectorPairing hR hSecondComplementTestCompatible]
theorem energy_sq_of_flat_configuration (h : A.IsSharpStar) : A.S ^ 2 = (p - 1) ^ 2 * basisVectorPairing A A / 2 := by
  classical
  have e := A.realizations_compatible_self.projective_pairing_eq_if OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, cone_pairing_self] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
/-- Bounds the pairing of compatible flat configurations, multiplied by p plus one, by the weighted sum of their self pairings. -/
theorem scaled_pairing_le_flat_self_pairings [IsAlgClosed K] (hM : M.totalValuation = 1) {P R : ProjectiveDigitRealization a} (hP : P.IsSharpStar)
    (hR : R.IsSharpStar) (h : AreCompatibleRealizations P R) : (p + 1) * basisVectorPairing P R ≤ p * basisVectorPairing P P + basisVectorPairing R R := by
  have le : P.S ^ 2 ≤ scaledMidpointDistance P R ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM P hR) 2
  rw [energy_sq_of_flat_configuration hP, scaled_midpoint_dist_sq_eq h, ← configuration_pairing_self, ← configuration_pairing_self] at le
  linear_combination (1 / 2 : ℝ) * le
end Shukta.DigitFiltrations.ConfigurationSpectrum
namespace Shukta.DigitFiltrations.IsQuadraticallyExposed
open MetricCone CompleteCAT0Space PolynomialFiltrations ProjectiveDigitRealization ConfigurationSpectrum CompletedFamilyFiltration
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {A B C A' B' G L P Q R T T' W X Y Z : ProjectiveDigitRealization a} {w η : FrobeniusFamilyFiltration p M}
theorem standard_triple_card : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem two_le_prime_real : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem exists_direction_ne_both (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, standard_triple_card]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  exact ⟨u, by aesop⟩
theorem exists_three_distinct_directions (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, h, -⟩ := exists_direction_ne_both s s
  obtain ⟨u, h'⟩ := exists_direction_ne_both s t
  exact ⟨t, u, h, h'⟩
theorem sum_const_eq_card_mul (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [standard_triple_card]
theorem inner_prod_projective_lines_same (h : AreCompatibleRealizations X Y) (s) : conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration s) = basisVectorPairing X Y / 2 := by
  classical
  rw [h.projective_pairing_eq_if, if_pos rfl]
theorem inner_prod_projective_lines_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) :
    conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = -basisVectorPairing X Y / 2 := by
  classical
  rw [h.projective_pairing_eq_if, if_neg hst]
theorem midpoint_norm_sq (X : ProjectiveDigitRealization a) (s) : radialNorm (X.projectivePointFiltration s) ^ 2 = basisVectorPairing X X / 2 := by
  rw [← cone_pairing_self]
  exact inner_prod_projective_lines_same X.realizations_compatible_self s
theorem line_compatible_with_first_of_ne (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) : FlatLocus (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) := by
  rw [FlatLocus, inner_prod_projective_lines_same h, inner_prod_projective_lines_of_ne h hst]
  ring
theorem dist_sq_projective_line_eq (h : AreCompatibleRealizations X Y) (s) :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) ^ 2 = (basisVectorPairing X X + basisVectorPairing Y Y - 2 * basisVectorPairing X Y) / 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, midpoint_norm_sq, midpoint_norm_sq, inner_prod_projective_lines_same h]
  ring
theorem dist_midpoint_eq_of_points (h : AreCompatibleRealizations X Y) (s t) :
    dist (X.projectivePointFiltration s) (Y.projectivePointFiltration s) = dist (X.projectivePointFiltration t) (Y.projectivePointFiltration t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_projective_line_eq h, dist_sq_projective_line_eq h])
def indexedStep (X : ProjectiveDigitRealization a) (v : OnePoint K) : M.F := X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)
theorem extended_line_apply_embedded_direction (X : ProjectiveDigitRealization a) (s) : indexedStep X (primePointEmbedding p s) = X.projectivePointFiltration s := by
  rw [indexedStep, Function.leftInverse_invFun (primePointEmbedding p).injective]
/-- Convolves the projective line family over the embedded prime field directions. -/
def projectiveConvolution (X : ProjectiveDigitRealization a) : FrobeniusFamilyFiltration p M := complexPlaceFourierKernel p (Finset.univ.map (primePointEmbedding p)) (indexedStep X)
def degreeObjective (X : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : ℝ := divisorDegree (Finset.univ.map (primePointEmbedding p)) (indexedStep X) η
theorem projective_degree_eq_slope_sum (X : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) :
    degreeObjective X η = ∑ s, asymptoticJetPairing (primePointEmbedding p s) (X.projectivePointFiltration s) η - η.degreeDefect := by
  rw [degreeObjective, divisorDegree, Finset.sum_map]
  simp only [extended_line_apply_embedded_direction]
theorem projective_conv_fiber_eq_star (X : ProjectiveDigitRealization a) (t) : (projectiveConvolution X).evaluationFiber t = X.star 1 t := by
  simp [projectiveConvolution, eval_projective_support_eq_section, ProjectiveDigitRealization.star, primeFieldSection]
  rfl
theorem norm_projective_conv_eq_energy (X : ProjectiveDigitRealization a) : radialNorm (projectiveConvolution X) = X.S := by
  rw [ProjectiveDigitRealization.S, ← projective_conv_fiber_eq_star, norm_completed_filtration_eval]
theorem projective_conv_is_slope_witness (X : ProjectiveDigitRealization a) : IsDegreeRealizingFiltration (Finset.univ.map (primePointEmbedding p)) (indexedStep X) (projectiveConvolution X) :=
  projective_limit_is_objective_support p _ _
theorem generated_integral_le_generic_pairing (X : ProjectiveDigitRealization a) {η : FrobeniusFamilyFiltration p M} (h : η.HasFiniteFiltrationDegree) : degreeObjective X η ≤ conePairing η (projectiveConvolution X) :=
  (projective_conv_is_slope_witness X).le η h
theorem projective_degree_self_eq_energy_sq (X : ProjectiveDigitRealization a) : degreeObjective X (projectiveConvolution X) = X.S ^ 2 :=
  norm_projective_conv_eq_energy X ▸ (projective_conv_is_slope_witness X).eq
theorem objective_support_variation_bound {R : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (degreeObjective X (projectiveConvolution R) - degreeObjective R (projectiveConvolution R)) ≤
      2 * ((p + 1) * dist (X.projectivePointFiltration default) (R.projectivePointFiltration default)) ^ 2 := by
  have e := ((projective_conv_is_slope_witness R).objective_support_variation_bound (projective_conv_is_slope_witness X)).2
  have hs : ∑ s, dist (indexedStep R (primePointEmbedding p s)) (indexedStep X (primePointEmbedding p s)) =
      (p + 1) * dist (X.projectivePointFiltration default) (R.projectivePointFiltration default) := by
    rw [← sum_const_eq_card_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [extended_line_apply_embedded_direction, extended_line_apply_embedded_direction, dist_comm, dist_midpoint_eq_of_points h]
  rwa [Finset.sum_map, hs, norm_projective_conv_eq_energy, norm_projective_conv_eq_energy] at e
/-- Records a finite witness with the prescribed norm, full slopes for the target, constant slopes for the reference, and matching total degree. -/
structure IsFullSlopeWitness (L G : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : Prop where
  fin : η.HasFiniteFiltrationDegree
  radial_norm_sq_eq_weighted_rank_sum : radialNorm η ^ 2 = basisVectorPairing G G / 2
  full : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (G.projectivePointFiltration s) η = basisVectorPairing G G / 2
  con : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (L.projectivePointFiltration s) η = basisVectorPairing L G / 2
  dg : η.degreeDefect = basisVectorPairing L G
private theorem embedded_directions_ne {s t : OnePoint (ZMod p)} (h : s ≠ t) : primePointEmbedding (K := K) p s ≠ primePointEmbedding p t :=
  (primePointEmbedding p).injective.ne h
namespace IsFullSlopeWitness
theorem lineCoordinateMatrix (h : IsFullSlopeWitness L G η) {s t u} (hst : s ≠ t) (hThirdDirectionNe : s ≠ u) (htu : t ≠ u) :
    Frame η (primePointEmbedding p s) (primePointEmbedding p t) (primePointEmbedding p u) (L.projectivePointFiltration s) (L.projectivePointFiltration t) (G.projectivePointFiltration u) :=
  ⟨embedded_directions_ne hst, embedded_directions_ne hThirdDirectionNe, embedded_directions_ne htu, L.projective_point_filtrations_opposite hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [midpoint_norm_sq G u, h.radial_norm_sq_eq_weighted_rank_sum, h.full u]⟩
theorem evaluationFiber (h : IsFullSlopeWitness L G η) (s) : η.evaluationFiber (primePointEmbedding p s) = G.projectivePointFiltration s :=
  fiber_eq_of_norm_sq_le_twice_slope (by linarith [midpoint_norm_sq G s, h.radial_norm_sq_eq_weighted_rank_sum, h.full s])
theorem level_pairing_eq_scaled_value (h : IsFullSlopeWitness L G η) (integerNodeProjectiveConv : AreCompatibleRealizations Z L) (s) :
    asymptoticJetPairing (primePointEmbedding p s) (Z.projectivePointFiltration s) η = basisVectorPairing L G / 2 - mixedLinePairing Z L G := by
  obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_three_distinct_directions s
  rw [(h.lineCoordinateMatrix hst hThirdDirectionNe htu).level_pairing_eq_scaled_value (line_compatible_with_first_of_ne integerNodeProjectiveConv hst), h.con, mixed_line_pairing_eq_of_distinct Z L G hst hThirdDirectionNe htu]
  ring
theorem projective_degree_eq_slope_sum (h : IsFullSlopeWitness L G η) (integerNodeProjectiveConv : AreCompatibleRealizations Z L) :
    degreeObjective Z η = (p - 1) * basisVectorPairing L G / 2 - (p + 1) * mixedLinePairing Z L G := by
  rw [IsQuadraticallyExposed.projective_degree_eq_slope_sum, Finset.sum_congr rfl fun s _ => h.level_pairing_eq_scaled_value integerNodeProjectiveConv s, sum_const_eq_card_mul, h.dg]
  ring
end IsFullSlopeWitness
/-- Upper bounds on individual values and pair sums force every value to reach its bound when the total satisfies the reverse estimate. -/
theorem all_eq_of_sum_sub_pair_bound {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have hPointwiseSquaredBound : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, hOtherIndexRelation, hst⟩ := exists_three_distinct_directions r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, hOtherIndexRelation]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, standard_triple_card, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := exists_three_distinct_directions (p := p) default
  rw [Finset.sum_congr rfl fun s _ => hPointwiseSquaredBound s, sum_const_eq_card_mul] at h
  exact ⟨hPointwiseSquaredBound, by linarith [hD s t hst, hPointwiseSquaredBound s, hPointwiseSquaredBound t]⟩
/-- A flat configuration admits a full self witness whose scaling by p minus one recovers the projective convolution. -/
theorem exists_full_self_witness (hL : L.IsSharpStar) :
    ∃ w : FrobeniusFamilyFiltration p M, IsFullSlopeWitness L L w ∧ ((p : ℝ≥0) - 1) • w = projectiveConvolution L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  set w := ((p : ℝ≥0) - 1)⁻¹ • projectiveConvolution L
  have hU := (is_sharp_star_iff_star_norm_eq L).1 hL
  have hfin : w.HasFiniteFiltrationDegree := (projective_conv_is_slope_witness L).fin.smul _
  have hWitnessNormIdentity : radialNorm w ^ 2 = basisVectorPairing L L / 2 := by
    rw [radial_norm_smul, norm_projective_conv_eq_energy, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [two_le_prime_real (p := p)]), one_mul, midpoint_norm_sq]
  have hd : w.degreeDefect = ((p : ℝ≥0) - 1)⁻¹ * (projectiveConvolution L).degreeDefect := by
    simp only [w, degreeDefect, extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hWitnessQuantitativeBound := projective_degree_self_eq_energy_sq L
  rw [projective_degree_eq_slope_sum, hU, mul_pow, midpoint_norm_sq] at hWitnessQuantitativeBound
  have hx : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (L.projectivePointFiltration s) w ≤ basisVectorPairing L L / 2 := fun s => by
    linarith [twice_slope_le_add_norm_sq (primePointEmbedding p s) (L.projectivePointFiltration s) w, midpoint_norm_sq L s]
  obtain ⟨hPointwiseSquaredBound, hD⟩ := all_eq_of_sum_sub_pair_bound hx
    (fun s t hst => two_opposite_slopes_le_degree (embedded_directions_ne hst) (L.projective_point_filtrations_opposite hst) hfin) (by
    simp only [w, completed_filtration_pairing_smul, ← Finset.mul_sum, hd, ← mul_sub, hWitnessQuantitativeBound, NNReal.coe_inv, hc]
    field_simp
    rfl)
  exact ⟨w, ⟨hfin, hWitnessNormIdentity, hPointwiseSquaredBound, hPointwiseSquaredBound, by linarith⟩, smul_inv_smul₀ (tsub_pos_of_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne' _⟩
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
    rw [radial_norm_sq_box, midpoint_norm_sq, midpoint_norm_sq, inner_prod_projective_lines_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩).symm hce]
    linarith
  refine eq_box_of_norm_and_pairing_bounds (le_of_eq ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
    (by rw [hsq, midpoint_norm_sq]))) ?_
  rw [hsq, inner_prod_projective_lines_same (Le.compat_of_isDominated ⟨B, h⟩), inner_prod_projective_lines_of_ne h.1 hce, configuration_pairing_comm G L, configuration_pairing_comm G B]
  linarith
include hw
theorem witness_inner_prod_lifted_summand (e) : conePairing w (constantLift _ (B.projectivePointFiltration e)) = -basisVectorPairing L B / 2 := by
  obtain ⟨t, u, het, hThirdDirectionDistinct, htu⟩ := exists_three_distinct_directions e
  rw [(hw.lineCoordinateMatrix het hThirdDirectionDistinct htu).inner_const_filtration_eq (line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩) het),
    inner_prod_projective_lines_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩).symm hThirdDirectionDistinct.symm]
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
  rw [hw.con, hw.con, hw.dg, inner_prod_projective_lines_of_ne hCompatibilityEstimate hFirstSecondDirectionNe, inner_prod_projective_lines_same hCompatibilityEstimate, inner_prod_projective_lines_of_ne h.1 hSecondThirdDirectionNe.symm] at key
  have two := two_opposite_slopes_le_degree (embedded_directions_ne hFirstSecondDirectionNe) (L.projective_point_filtrations_opposite hFirstSecondDirectionNe) hfin
  have up := twice_slope_le_add_norm_sq (primePointEmbedding p c) (G.projectivePointFiltration c) (w ⊞₂ constantLift _ (B.projectivePointFiltration e))
  rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h] at up
  refine ⟨embedded_directions_ne hFirstSecondDirectionNe, embedded_directions_ne hCardinalityPos, embedded_directions_ne hSecondThirdDirectionNe, L.projective_point_filtrations_opposite hFirstSecondDirectionNe, hfin, by linarith, ?_⟩
  rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h]
  linarith
theorem half_pairing_le_witness_conv_pairing (e) : basisVectorPairing L G / 2 ≤ conePairing w (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) := by
  obtain ⟨q1, q2, q3⟩ := pairing_decomposition_of_sum h
  linarith [pairing_sum_le_pairing_box w w (constantLift _ (B.projectivePointFiltration e)), cone_pairing_self w, hw.radial_norm_sq_eq_weighted_rank_sum, witness_inner_prod_lifted_summand hw h e]
theorem witness_conv_lift_independent_of_dir (s e) : w ⊞₂ constantLift _ (B.projectivePointFiltration s) = w ⊞₂ constantLift _ (B.projectivePointFiltration e) := by
  rcases eq_or_ne s e with rfl | hFirstSecondDirectionNe
  · rfl
  obtain ⟨c, hCardinalityPos, hSecondThirdDirectionNe⟩ := exists_direction_ne_both s e
  have hcst := (frame_of_witness_conv_lift hw h hFirstSecondDirectionNe hCardinalityPos hSecondThirdDirectionNe).inner_const_filtration_eq (line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨G, h.symm⟩) hFirstSecondDirectionNe)
  rw [inner_prod_projective_lines_of_ne h.1 hCardinalityPos.symm] at hcst
  have := pairing_sum_le_pairing_box (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) w (constantLift _ (B.projectivePointFiltration s))
  refine eq_of_norm_sq_sum_le_pairing ?_
  rw [norm_sq_witness_conv_lift hw h, norm_sq_witness_conv_lift hw h, cone_pairing_comm]
  linarith [half_pairing_le_witness_conv_pairing hw h e, cone_pairing_comm w (w ⊞₂ constantLift _ (B.projectivePointFiltration e)), (pairing_decomposition_of_sum h).1,
    configuration_pairing_comm G B]
theorem is_full_witness_conv_lift (e) : IsFullSlopeWitness L G (w ⊞₂ constantLift _ (B.projectivePointFiltration e)) := by
  set ξ := w ⊞₂ constantLift _ (B.projectivePointFiltration e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (primePointEmbedding p s) (primePointEmbedding p t) (primePointEmbedding p u) (L.projectivePointFiltration s) (L.projectivePointFiltration t) (G.projectivePointFiltration u) :=
    fun hst hThirdDirectionNe htu => by have := frame_of_witness_conv_lift hw h hst hThirdDirectionNe htu; rwa [witness_conv_lift_independent_of_dir hw h _ e] at this
  have full : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (G.projectivePointFiltration s) ξ = basisVectorPairing G G / 2 := fun s => by
    obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_three_distinct_directions s
    have := (fr htu hst.symm hThirdDirectionNe.symm).full
    have up := twice_slope_le_add_norm_sq (primePointEmbedding p s) (G.projectivePointFiltration s) ξ
    rw [midpoint_norm_sq, norm_sq_witness_conv_lift hw h] at this up
    linarith
  have con : ∀ s, asymptoticJetPairing (primePointEmbedding p s) (L.projectivePointFiltration s) ξ = basisVectorPairing L G / 2 := fun s => by
    obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_three_distinct_directions s
    have := (fr hst hThirdDirectionNe htu).level_pairing_eq_scaled_value (line_compatible_with_first_of_ne (Le.compat_of_isDominated ⟨B, h⟩) hst)
    rw [full, ← neg_neg (conePairing _ _), ← mixed_line_pairing_eq_of_distinct G L G hst hThirdDirectionNe htu, mixed_line_pairing_swap, mixed_line_pairing_of_sum h h.1.symm] at this
    linarith [(pairing_decomposition_of_sum h).1]
  obtain ⟨t, u, hst, hThirdDirectionNe, htu⟩ := exists_three_distinct_directions e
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
    have hf : radialNorm (G.f 0) = 0 := by nlinarith [radial_norm_nonneg (G.f 0), hComparisonCompatible.configuration_pairing_nonneg]
    have hh := (G.covector_realization_norm_eq (coordinate_covector_is_finite 0)).trans hf
    exact (compatible_smul_left L.realizations_compatible_self 0).congr
      ⟨by simp [radial_norm_eq_zero_iff.1 hf], by simp [radial_norm_eq_zero_iff.1 hh]⟩ ⟨rfl, rfl⟩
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
theorem mixed_line_pairing_smul_test (t : ℝ≥0) (A B Y : ProjectiveDigitRealization a) : mixedLinePairing A B (t • Y) = t * mixedLinePairing A B Y := by
  simpa [digit_realization_one_smul] using mixed_line_pairing_smul_smul 1 t A B Y
theorem mixed_line_pairing_triangle (hAB : AreCompatibleRealizations A B) (hBC : AreCompatibleRealizations B C) (hAC : AreCompatibleRealizations A C) (Y : ProjectiveDigitRealization a) :
    mixedLinePairing A C Y ≤ mixedLinePairing A B Y + mixedLinePairing B C Y :=
  (mixed_line_pairing_add_common (is_box_of_box_realization hAB) (is_box_of_box_realization hBC).symm hAC Y).symm.trans_le
    (mixed_line_pairing_sum_le (is_box_of_box_realization hAB) (is_box_of_box_realization hBC) hAB hAC B.realizations_compatible_self hBC Y)
theorem add_common_summand_preserves_bound (hA : IsRealizationBox A C A') (hB : IsRealizationBox B C B') (h : Le A B) : Le A' B' := by
  have hLeftRealizationsCompatible := (configuration_sum_compatible_left hA).symm; have hCommonSummandCompatible := (configuration_sum_compatible_right hA).symm
  have hCrossCompatibility : AreCompatibleRealizations B A' := (hA.compat_of_isDominated h.compat_of_isDominated hB.1.symm).symm
  refine le_of_mixed_line_pairing_le (hB.compat_of_isDominated hCrossCompatibility hCommonSummandCompatible).symm ?_
  rw [mixed_line_pairing_add_common hB hA h.compat_of_isDominated.symm, mixed_line_pairing_eq_sub_of_le h hLeftRealizationsCompatible hCrossCompatibility, hB.basisVectorPairing hCrossCompatibility hCommonSummandCompatible, hA.basisVectorPairing hLeftRealizationsCompatible hCommonSummandCompatible]
  linarith
theorem le_of_add_common_summand_le (hA : IsRealizationBox A C A') (hB : IsRealizationBox B C B') (hAB : AreCompatibleRealizations A B) (h : Le A' B') :
    Le A B := by
  have hCA := hA.1.symm
  refine le_of_mixed_line_pairing_le hAB ?_
  rw [← mixed_line_pairing_add_common hB hA hAB.symm, mixed_line_pairing_eq_sub_of_le h (configuration_sum_compatible_left hA) (hB.compat_of_isDominated hAB.symm hCA),
    hB.basisVectorPairing hAB.symm hCA, hA.basisVectorPairing A.realizations_compatible_self hCA]
  linarith
/-- A pairing inequality against a common upper reference implies the desired configuration order under the compatibility conditions. -/
theorem le_of_mixed_pairing_le_with_reference (hReferenceRelation : Le A L) (hAB : AreCompatibleRealizations A B) (hB : AreCompatibleRealizations B L)
    (h : mixedLinePairing B A L ≤ (basisVectorPairing B L - basisVectorPairing A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := hReferenceRelation
  have hDL := (configuration_sum_compatible_right hD).symm
  have hB' := is_box_of_box_realization (hD.compatible_complement_of_box hAB hB.symm).symm
  refine le_of_add_common_summand_le hD hB' hAB (le_of_mixed_line_pairing_le (hB'.compat_of_isDominated hB hDL).symm ?_)
  rw [mixed_line_pairing_add_common hB' hD hAB.symm, hB'.basisVectorPairing hB hDL, hD.basisVectorPairing (configuration_sum_compatible_left hD).symm hDL]
  linarith
structure IsOppositeFamilyExtremizer (L G : ProjectiveDigitRealization a) (η : FrobeniusFamilyFiltration p M) : Prop where
  fin : η.HasFiniteFiltrationDegree
  radial_norm_sq_eq_weighted_rank_sum : radialNorm η ^ 2 = basisVectorPairing G G / 2
  fib : ∀ s, η.evaluationFiber (primePointEmbedding p s) = G.projectivePointFiltration s
  deg : ∀ Z, AreCompatibleRealizations Z L → degreeObjective Z η = (p - 1) * basisVectorPairing L G / 2 - (p + 1) * mixedLinePairing Z L G
theorem IsFullSlopeWitness.is_slope_witness_of_full (h : IsFullSlopeWitness L G η) : IsOppositeFamilyExtremizer L G η :=
  ⟨h.fin, h.radial_norm_sq_eq_weighted_rank_sum, h.evaluationFiber, fun _ => h.projective_degree_eq_slope_sum⟩
theorem IsOppositeFamilyExtremizer.smul (h : IsOppositeFamilyExtremizer L G η) (t : ℝ≥0) : IsOppositeFamilyExtremizer L (t • G) (t • η) where
  fin := h.fin.smul t
  radial_norm_sq_eq_weighted_rank_sum := by rw [radial_norm_smul, configuration_pairing_smul_left, configuration_pairing_smul_right, mul_pow, h.radial_norm_sq_eq_weighted_rank_sum]; ring
  fib s := by rw [evaluation_fiber_smul_of_ne_zero, h.fib, projective_point_filtration_smul]
  deg Z integerNodeProjectiveConv := by
    rw [show degreeObjective Z (t • η) = t * degreeObjective Z η from filtration_objective_smul _ _ _ _, h.deg Z integerNodeProjectiveConv,
      configuration_pairing_smul_right, mixed_line_pairing_smul_test]
    ring
theorem exists_extremizer_of_support_bound (hL : L.IsSharpStar) {c : ℝ≥0} (hG : Le G (c • L)) :
    ∃ η : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer L G η := by
  obtain ⟨w, hw, -⟩ := exists_full_self_witness hL
  have hc : c + 1 ≠ 0 := by positivity
  obtain ⟨B, hB⟩ : Le ((c + 1)⁻¹ • G) L := by
    simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hc, digit_realization_one_smul] using
      (hG.trans (scaled_realization_le_of_le L (le_self_add : c ≤ c + 1)) (compatible_smul_right (compatible_of_le_scaled hG) _)).smul (c + 1)⁻¹
  exact ⟨_, by simpa only [digit_realization_smul_smul, mul_inv_cancel₀ hc, digit_realization_one_smul] using (is_full_witness_conv_lift hw hB default).is_slope_witness_of_full.smul (c + 1)⟩
/-- Bounds the squared energy by the reference energy minus the mixed pairing contribution plus a squared distance term. -/
theorem energy_sq_le_reference_sub_mixed (hR : R.IsSharpStar) (h : AreCompatibleRealizations X R) :
    X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * mixedLinePairing X R R +
      2 * ((p + 1) * dist (X.projectivePointFiltration default) (R.projectivePointFiltration default)) ^ 2 := by
  obtain ⟨w, hw, hSupportHomIdentity⟩ := exists_full_self_witness hR
  have hd : ∀ Z : ProjectiveDigitRealization a, degreeObjective Z (projectiveConvolution R) = ((p : ℝ) - 1) * degreeObjective Z w := fun Z => by
    rw [← hSupportHomIdentity, show degreeObjective Z (((p : ℝ≥0) - 1) • w) = _ from filtration_objective_smul _ _ _ _]
    simp [NNReal.coe_sub (Nat.one_le_cast.2 (Fact.out : p.Prime).pos), degreeObjective]
  have h0 : mixedLinePairing R R R = 0 := by simpa [digit_realization_one_smul] using mixed_line_pairing_smul_same R.realizations_compatible_self 1 1
  have he := objective_support_variation_bound h
  rw [hd, hd, hw.projective_degree_eq_slope_sum h, hw.projective_degree_eq_slope_sum R.realizations_compatible_self, h0] at he
  linear_combination he
section GradeSubspaceJoins
variable (hc : AreCompatibleRealizations T T') (hW : IsRealizationBox (((p : ℝ≥0) + 1) • G) T' W)
  (hW' : IsRealizationBox ((2 : ℝ≥0) • L) T W)
include hc hW hW'
theorem compatible_terms_of_two_sum_forms : AreCompatibleRealizations G T ∧ AreCompatibleRealizations G T' := by
  have hp : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨compatible_of_smul_left_ne_zero hp (hW.symm.compatible_complement_of_box hc.symm (configuration_sum_compatible_right hW')),
    compatible_of_smul_left_ne_zero hp hW.1⟩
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
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans q1.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
/-- Compares weighted pairings of two configurations against every compatible test bounded by a multiple of the reference. -/
def HasScaledPairingDomination (P R : ProjectiveDigitRealization a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : ProjectiveDigitRealization a) (c : ℝ≥0), Le G (c • R) → AreCompatibleRealizations P G → θ * basisVectorPairing P G ≤ σ * basisVectorPairing R G
def IsSaturated (P R : ProjectiveDigitRealization a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a,
    IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ HasSharpStarComparison Y Q ∧ AreCompatibleRealizations P Q ∧ AreCompatibleRealizations R Q
/-- The order relation for scalar multiples of a compatible configuration passes to the limit of the scalars. -/
theorem le_of_tendsto_scaled_configurations (h : AreCompatibleRealizations P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.realization_le_of_tendsto hle (fun _ _ => P.realizations_compatible_self.smul _ _) (fun _ _ => compatible_smul_left h _)
    (fun _ _ => R.realizations_compatible_self)
    ⟨(MetricCone.continuous_cone_smul.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (MetricCone.continuous_cone_smul.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
/-- Compares the witness pairing against the reference with the mixed line pairing of differently scaled compatible flat configurations. -/
theorem half_scaled_pairing_le_mixed_pairing (hR : R.IsSharpStar) (hP : P.IsSharpStar) (hPR : AreCompatibleRealizations P R) {c : ℝ≥0}
    (hG : Le G (c • R)) :
    (p - 1) * basisVectorPairing R G / 2 ≤ mixedLinePairing ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, heta⟩ := exists_extremizer_of_support_bound hR hG
  set Q := (2 / ((p : ℝ≥0) + 1)) • P
  have hip := (abs_le.mp (abs_cone_pairing_le_mul_norm η (projectiveConvolution Q))).2
  rw [norm_projective_conv_eq_energy, hP.rescaled_sharp_star_norm_zero hM, mul_zero] at hip
  rw [show (2 : ℝ≥0) • P = ((p : ℝ≥0) + 1) • Q by rw [digit_realization_smul_smul, mul_div_cancel₀ _ (by positivity)], mixed_line_pairing_smul_inputs]
  push_cast
  linarith [heta.deg Q (compatible_smul_left hPR _), generated_integral_le_generic_pairing Q heta.fin]
/-- Derives weighted pairing domination for compatible flat configurations under the order and scalar bounds. -/
theorem has_pairing_domination_of_scale_bounds (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (q1 : θ ≤ σ) (q2 : 2 ≤ σ + p * θ) : HasScaledPairingDomination P R θ σ := by
  intro G c hG hPG
  have hReferenceComparison := (compatible_of_le_scaled hG).symm
  have ha := half_scaled_pairing_le_mixed_pairing hM hR hP h hG
  have hT := mixed_line_pairing_triangle (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * (p + 1)) • R)
    (h.smul _ _) (R.realizations_compatible_self.smul _ _) (h.smul _ _) G
  have e : mixedLinePairing (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * mixedLinePairing (θ • P) R G := by
    rw [digit_realization_smul_smul, mul_comm, ← digit_realization_smul_smul, mixed_line_pairing_smul_inputs]; norm_num
  rw [← digit_realization_smul_smul θ, ← digit_realization_smul_smul θ, mixed_line_pairing_smul_inputs, e, mixed_line_pairing_swap (θ • P),
    mixed_line_pairing_eq_sub_of_le hle (compatible_smul_left hPG θ) hReferenceComparison, configuration_pairing_smul_left,
    digit_realization_smul_smul θ, mixed_line_pairing_smul_same hReferenceComparison] at hT
  have hScaleLeComparison : (θ : ℝ) ≤ σ := q1
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast q2
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right hScaleLeComparison hReferenceComparison.configuration_pairing_nonneg, hPG.configuration_pairing_nonneg]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 hReferenceComparison.configuration_pairing_nonneg, hPG.configuration_pairing_nonneg]
/-- Transfers weighted pairing domination to the gains produced by a compatible projective step. -/
theorem projective_step_pairing_gain_le {ε θ σ t : ℝ≥0} (h : AreCompatibleRealizations P R) (hle : Le (θ • P) R) (hd : HasScaledPairingDomination P R θ σ)
    (hY : IsRealizationBox ((ε * θ) • P) (t • R) Y) (hQ : HasSharpStarComparison Y Q) (hPQ : AreCompatibleRealizations P Q) (hReferenceStepCompatible : AreCompatibleRealizations R Q) :
    θ * (basisVectorPairing Q P - basisVectorPairing Y P) ≤ σ * (basisVectorPairing Q R - basisVectorPairing Y R) := by
  have hSumOrderOrCompatibility := add_common_summand_preserves_bound hY (is_box_of_scaled_copies R ε t) (by rw [← digit_realization_smul_smul]; exact hle.smul ε)
  have hImageMonotone := hY.compat_of_isDominated (compatible_smul_left P.realizations_compatible_self _) (compatible_smul_left h.symm _)
  have hSumReferenceCompatible := compatible_of_le_scaled hSumOrderOrCompatibility
  obtain ⟨⟨G, hG⟩, hStepLePrimeSmul⟩ := HasSharpStarComparison.le hM hQ
  have hSecondComplementCompatible := hG.compatible_complement_of_box hSumReferenceCompatible hReferenceStepCompatible.symm
  have hComplementTargetCompatible := hG.compatible_complement_of_box hImageMonotone hPQ.symm
  have hD := hd G (p * (ε + t)) (by
    rw [← digit_realization_smul_smul]
    exact (Le.trans ⟨_, hG.symm⟩ hStepLePrimeSmul (compatible_smul_right hG.1.symm _)).trans (hSumOrderOrCompatibility.smul _)
      (compatible_smul_right (compatible_smul_right hSecondComplementCompatible _) _)) hComplementTargetCompatible.symm
  rw [hG.basisVectorPairing hImageMonotone hComplementTargetCompatible, hG.basisVectorPairing hSumReferenceCompatible hSecondComplementCompatible, configuration_pairing_comm G P, configuration_pairing_comm G R]
  simpa using hD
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
  have hD := projective_step_pairing_gain_le hM h hle hd hY hQ hPQ hReferenceStepCompatible
  have hb := energy_sq_le_reference_sub_mixed hR hSumOrderOrCompatibility
  rw [mul_pow, dist_sq_projective_line_eq hSumOrderOrCompatibility, hQ.eq, scaled_midpoint_dist_sq_eq hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ scaledMidpointDistance R Q ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM R hQ.conv_triple_eq_self) 2
  rw [scaled_midpoint_dist_sq_eq hReferenceStepCompatible, configuration_pairing_comm R Q] at hRS
  simp only [← configuration_pairing_self] at hb hRS
  have hReferenceSumDecomposition : IsRealizationBox ((ε * σ) • R) (t • R) R := by
    simpa only [ht, digit_realization_one_smul] using is_box_of_scaled_copies R (ε * σ) t
  have hN : mixedLinePairing Y R R = ε * mixedLinePairing (θ • P) (σ • R) R := by
    rw [mixed_line_pairing_add_common hY hReferenceSumDecomposition (h.smul _ _), ← digit_realization_smul_smul, ← digit_realization_smul_smul, mixed_line_pairing_smul_inputs]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := eq_sub_of_add_eq' (mod_cast ht)
  push_cast at iR hDerivedPairingRelation hAdditionalComparison iY hD hb
  rw [ht'] at iR hDerivedPairingRelation hAdditionalComparison iY
  rw [iR, hDerivedPairingRelation] at hD
  rw [iR, hAdditionalComparison, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
/-- Converts weighted pairing domination to an order relation for rational scales using compatible approximating projective steps. -/
theorem scaled_le_of_rational_pairing_domination {θ σ : ℚ≥0} (hR : R.IsSharpStar) (h : AreCompatibleRealizations P R) (sat : IsSaturated P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : HasScaledPairingDomination P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * basisVectorPairing R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * basisVectorPairing P R +
    (θ : ℝ≥0) ^ 2 * basisVectorPairing P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * mixedLinePairing ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * basisVectorPairing R R - (θ : ℝ≥0) * basisVectorPairing P R) + (ε : ℝ≥0) * C := by
    intro ε heps hSubtractionCoefficientLe
    obtain ⟨Y, Q, hY, hQ, hPQ, hReferenceStepCompatible⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine mixed_pairing_le_scaled_gap_add_error hM hR h hle hd (by exact_mod_cast heps) ?_ hY hQ hPQ hReferenceStepCompatible
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le hSubtractionCoefficientLe, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by linarith [two_le_prime_real (p := p)]
  have hlim : 2 * (p - 1) * mixedLinePairing ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * basisVectorPairing R R - (θ : ℝ≥0) * basisVectorPairing P R) := by
    refine le_of_forall_pos_le_add fun δ hdel => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have hUpperThresholdRelation := (le_max_left _ _).trans_lt hn
    have hCardNatPos := (σ.cast_nonneg).trans_lt hUpperThresholdRelation
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast hCardNatPos)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast hCardNatPos), mul_one]; exact_mod_cast hUpperThresholdRelation.le)
    have : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C < δ := by
      push_cast; rw [one_div_mul_eq_div, div_lt_iff₀ hCardNatPos]; linarith [le_abs_self C, (div_lt_iff₀ hdel).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine le_of_mixed_pairing_le_with_reference hle (h.smul _ _) (compatible_smul_left R.realizations_compatible_self _) ?_
  rw [mixed_line_pairing_swap, configuration_pairing_smul_left, configuration_pairing_smul_left]
  nlinarith
/-- Finds a strictly larger admissible scale for the order bound when the initial scale lies between the reciprocal of p and one. -/
theorem exists_scale_gt_of_scaled_le (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hth0 : 1 < p * θ) (hShiftUpper : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hth0 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, hSigmaPreservesFirst, hUpperScaleCondition⟩ := exists_nnrat_between (max_lt hShiftUpper h2)
  have hParameterPositive : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hth0
  obtain ⟨τ, hq1, hq2⟩ := exists_nnrat_between (mul_lt_of_lt_one_left hParameterPositive hUpperScaleCondition)
  have hScaleLeComparison := (le_max_left _ _).trans hSigmaPreservesFirst.le
  have hd := has_pairing_domination_of_scale_bounds hM hR hP h hle hScaleLeComparison
    (tsub_le_iff_right.1 ((le_max_right _ _).trans hSigmaPreservesFirst.le))
  have hImprovedScaledOrder := scaled_le_of_rational_pairing_domination hM hR h sat ((scaled_realization_le_of_le P hq2.le).trans hle (compatible_smul_left h _)) fun G c hG hPG => (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hq2.le) hPG.configuration_pairing_nonneg).trans (hd G c hG hPG)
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
private theorem bddAbove_image_of_pointwise_bound {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, Set.forall_mem_image.2 h⟩
private theorem bound (γ : BoundedMeasurableProfile (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ => Set.forall_mem_image.1
theorem measurable_bdd_const_profile (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, bddAbove_image_of_pointwise_bound c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : BoundedMeasurableProfile (p := p) := ⟨fun _ => c, measurable_bdd_const_profile c⟩
theorem measurable_bdd_add_profile (γ γ' : BoundedMeasurableProfile (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, bddAbove_image_of_pointwise_bound (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_add_profile γ γ'⟩
theorem measurable_bdd_smul_profile (c : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, bddAbove_image_of_pointwise_bound (c * C) fun μ hzm =>
    mul_le_mul_of_nonneg_left (hC μ hzm) (by positivity)⟩
def smul (c : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_smul_profile c γ⟩
theorem measurable_bdd_sub_profile (γ γ' : BoundedMeasurableProfile (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, bddAbove_image_of_pointwise_bound C fun μ hzm => tsub_le_self.trans (hC μ hzm)⟩
/-- Takes the pointwise truncated difference of two nonnegative profiles. -/
def subNonnegativeProfile (γ γ' : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) := ⟨_, measurable_bdd_sub_profile γ γ'⟩
/-- Rounds a nonzero value upward using a ceiling logarithm in the geometric grid based at the given parameter and sends zero to zero. -/
def roundUpGeometric (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_bdd_rounded_profile [Fact p.Prime] (γ : BoundedMeasurableProfile (p := p)) :
    Measurable (fun μ => (roundUpGeometric p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (roundUpGeometric p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  refine ⟨Measurable.real_toNNReal ?_, bddAbove_image_of_pointwise_bound (p * C) fun μ hzm => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · have hzc := γ.2.1.coe_nnreal_real
    unfold roundUpGeometric Real.logb
    exact Measurable.ite (hzc (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold roundUpGeometric
  split_ifs with h0
  · positivity
  push_cast
  exact (GeometricRounding.stepBoxUnion_mem_sublattice (μ := μ) (by exact_mod_cast (Fact.out : p.Prime).one_lt) ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hzm.1])).2.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hzm) (by positivity))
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
  obtain ⟨hFirstTermCompatible, hSecondTermCompatible⟩ := compatible_terms_of_two_sum_forms hc hW hW'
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
  rw [h0] at hSecondTermPairingBalance
  obtain ⟨ξ, hX⟩ := exists_extremizer_of_support_bound hL hT
  have hFiltrationDistTendstoZero : degreeObjective G ξ = basisVectorPairing T T / 2 := by
    rw [hX.deg G hReferenceCompatible, mixed_line_pairing_swap, mixed_line_pairing_eq_sub_of_le h₁ hFirstTermCompatible hReferenceFirstTermCompatible.symm]
    linear_combination eT / 2
  have hL' : Le ((p : ℝ≥0)⁻¹ • L) G := by
    simpa only [digit_realization_smul_smul, inv_mul_cancel₀ hp0, digit_realization_one_smul] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨scaleFactorAlt, hRatePos⟩ := exists_extremizer_of_support_bound (L := (p : ℝ≥0)⁻¹ • L)
    (by simpa [zpow_neg_one] using hL.is_sharp_star_prime_zpow_smul hM (-1)) (c := C * p)
    (by rwa [digit_realization_smul_smul, mul_assoc, mul_inv_cancel₀ hp0, mul_one])
  have iL : basisVectorPairing L T' = p * basisVectorPairing ((p : ℝ≥0)⁻¹ • L) T' := by
    rw [configuration_pairing_smul_left, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hp0), one_mul]
  have hDegreeEqHalfPairing : degreeObjective G scaleFactorAlt = basisVectorPairing T' T' / 2 := by
    rw [hRatePos.deg G hL'.compat_of_isDominated.symm, mixed_line_pairing_eq_sub_of_le hL' (compatible_smul_left hReferenceSecondTermCompatible.symm _) hSecondTermCompatible]
    linear_combination -hSecondTermPairingBalance / 2 - iL
  have hf := inner_prod_projective_lines_same hc s
  rw [h0, zero_div, ← hX.fib, ← hRatePos.fib] at hf
  have hS : radialNorm (projectiveConvolution G) ^ 2 ≤ scaledMidpointDistance G L ^ 2 := by
    rw [norm_projective_conv_eq_energy]; exact pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_scaled_midpoint_dist hM G hL) 2
  have hg := scaled_midpoint_dist_sq_eq hReferenceCompatible
  rw [← configuration_pairing_self, ← configuration_pairing_self] at hg
  have hg' : scaledMidpointDistance G L ^ 2 = basisVectorPairing T T / 2 + basisVectorPairing T' T' / 2 := by
    linear_combination hg + ((p + 1) * hResultingRelation - 2 * eL + eT - hSecondTermPairingBalance) / 2
  have hn := radial_norm_sq_box ξ scaleFactorAlt
  rw [hX.radial_norm_sq_eq_weighted_rank_sum, hRatePos.radial_norm_sq_eq_weighted_rank_sum] at hn
  have hD : degreeObjective G ξ + degreeObjective G scaleFactorAlt ≤ degreeObjective G (ξ ⊞₂ scaleFactorAlt) :=
    objective_add_le_box _ _ hX.fin hRatePos.fin
  have hi := inner_le_eval_inner ξ scaleFactorAlt (primePointEmbedding p s)
  have heq := (projective_conv_is_slope_witness G).saturated_eq_of_le_of_rank_le (hX.fin.box hRatePos.fin) (by
    unfold degreeObjective at hD hFiltrationDistTendstoZero hDegreeEqHalfPairing
    linarith)
  have hd := projective_degree_self_eq_energy_sq G
  rw [← norm_projective_conv_eq_energy, ← heq] at hd
  rw [← projective_conv_fiber_eq_star, ← heq, eval_box_of_inner_le ξ scaleFactorAlt (primePointEmbedding p s) (by linarith), hX.fib, hRatePos.fib]
theorem le_of_scaled_le_of_one_lt_prime_mul (hR : R.IsSharpStar) (hP : P.IsSharpStar) (h : AreCompatibleRealizations P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ProjectiveDigitRealization a, IsRealizationBox ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ HasSharpStarComparison Y Q ∧
      AreCompatibleRealizations P Q ∧ AreCompatibleRealizations R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [digit_realization_one_smul] using scaled_realization_le_of_le P h1 : Le P (θ • P)).trans hle h
  set S := {x : ℝ≥0 | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      le_of_tendsto_scaled_configurations h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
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
theorem compat_of_isDominated (γ γ') : AreCompatibleRealizations (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem profile_image_const_eqv_smul (l : ℝ≥0) : (B.filtrationEntropyProfile (.const l)).Eqv (l • X) :=
  configuration_eqv_trans (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (configuration_eqv_smul B.one l)
theorem ae_mem_fundamental_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem profile_integral_congr_on_interval {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem_fundamental_interval.mono h)
theorem profile_value_bound (γ : BoundedMeasurableProfile (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem_fundamental_interval.mono fun μ hzm => ?_)
  simpa using hC ⟨μ, hzm, rfl⟩
theorem integrable_slope_product (γ γ' : BoundedMeasurableProfile (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.profile_value_bound γ).integrable_mul (B.profile_value_bound γ')
theorem profile_integral_comparison (s t : ℝ) (γ γ' : BoundedMeasurableProfile (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ) + t ^ 2 * basisVectorPairing (B.filtrationEntropyProfile γ') (B.filtrationEntropyProfile γ') -
      2 * s * t * basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') := by
  have i := fun γ γ' => (B.integrable_slope_product γ γ').const_mul
  simp only [B.cone_pairing_eq_joint_moment, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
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
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem is_profile_sum_of_eq_add_on {γ γ' sumProfile : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, sumProfile.1 μ = γ.1 μ + γ'.1 μ) :
    IsRealizationBox (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') (B.filtrationEntropyProfile sumProfile) :=
  configuration_sum_congr_eqv (B.add γ γ' (.add γ γ') fun _ => rfl) (configuration_eqv_refl _) (configuration_eqv_refl _)
    (B.profile_image_eqv_of_ae_eq (B.ae_mem_fundamental_interval.mono fun μ hμ => (h μ hμ).symm))
theorem profile_image_eqv_of_eq_smul_on {c : ℝ≥0} {γ γ' : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.filtrationEntropyProfile γ') (c • B.filtrationEntropyProfile γ) :=
  configuration_eqv_trans (B.profile_image_eqv_of_ae_eq (γ' := γ.smul c) (B.ae_mem_fundamental_interval.mono h)) (B.smul c γ _ fun _ => rfl)
theorem profile_image_le_of_pointwise_le {γ γ' : BoundedMeasurableProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ') :=
  ⟨B.filtrationEntropyProfile (γ'.subNonnegativeProfile γ), B.is_profile_sum_of_eq_add_on fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def realizeFiltration (γ γ' : BoundedMeasurableProfile (p := p)) (i : ℕ) : M.F := (B.filtrationEntropyProfile γ).f i ⊞₂ (B.filtrationEntropyProfile γ').h i
private theorem inner_prod_primal_dual_coords {A C : ProjectiveDigitRealization a} (h : AreCompatibleRealizations A C) (i : ℕ) :
    conePairing (A.f i) (C.h i) = -basisVectorPairing A C := by rw [h.vector_dual_pairing_eq_if (coordinate_covector_is_finite i) (digit_basis_vector_ne_zero i)]; simp
theorem mixed_profile_coords_are_opposite (γ γ' i) : ValuedFiltration.IsOppositeFiltration (B.realizeFiltration γ γ' i) (B.realizeFiltration γ' γ i) := by
  have c := B.compat_of_isDominated γ γ'
  have o := fun γ => (B.filtrationEntropyProfile γ).reversed_directions_are_opposite (coordinate_covector_is_finite i) (d := e p i) (by simp)
  rw [realizeFiltration, realizeFiltration, cone_box_comm ((B.filtrationEntropyProfile γ').f i)]
  have k := c.vector_parallel_of_kernel_or_line (d := e p i) (coordinate_covector_is_finite i) (by simp) (digit_basis_vector_ne_zero i) (.inr ⟨1, by simp⟩)
  have k' := c.dual_parallel_of_kernel_or_line (d := e p i) (coordinate_covector_is_finite i) (by simp) (coordinate_covector_is_finite i) (.inr ⟨1, by simp⟩)
  exact (box_opposite_pairs_in_common_flat (o γ').symm (o γ) ((o γ').symm.is_split_along_iff_flat_locus.1 k.symm)
    ((o γ').symm.is_split_along_iff_flat_locus.1 k'.symm)).1
theorem norm_sq_mixed_coords_eq_integral (γ γ' i) : radialNorm (B.realizeFiltration γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [realizeFiltration, radial_norm_sq_box, (B.filtrationEntropyProfile γ).vector_realization_norm_eq (digit_basis_vector_ne_zero i), (B.filtrationEntropyProfile γ').covector_realization_norm_eq (coordinate_covector_is_finite i), inner_prod_primal_dual_coords (B.compat_of_isDominated γ γ'), ← configuration_pairing_self, ← configuration_pairing_self, B.quantile_linear_comb_normSq]
  ring
variable [IsAlgClosed K] (hM : M.totalValuation = 1)
private def transportByMap {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (Φ : ProjectiveDigitRealization a → ProjectiveDigitRealization b)
    (sum : ∀ {A C D}, IsRealizationBox A C D → IsRealizationBox (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (represented_pairing_eq_inner : ∀ {A C}, AreCompatibleRealizations A C → basisVectorPairing (Φ A) (Φ C) = basisVectorPairing A C)
    (conv_triple_eq_self : ∀ {A}, A.IsSharpStar → (Φ A).IsSharpStar) : ProfileRepresentation (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  filtrationEntropyProfile γ := Φ (B.filtrationEntropyProfile γ)
  add γ γ' sumProfile h := sum (B.add γ γ' sumProfile h)
  smul c γ γ' h := smul c _ ▸ configuration_sum_unique_up_to_eqv (sum (configuration_sum_zero_smul_right (realizations_compatible_self _))) (sum (configuration_sum_congr_eqv (configuration_sum_zero_smul_right (realizations_compatible_self _)) (configuration_eqv_refl _) (configuration_eqv_refl _) (B.smul c γ γ' h)))
  cone_pairing_eq_joint_moment γ γ' := (represented_pairing_eq_inner (B.compat_of_isDominated γ γ')).trans (B.cone_pairing_eq_joint_moment γ γ')
  one := configuration_sum_unique_up_to_eqv (sum (configuration_sum_zero_smul_right (realizations_compatible_self _))) (sum (configuration_sum_congr_eqv (configuration_sum_zero_smul_right (realizations_compatible_self _)) (configuration_eqv_refl _) (configuration_eqv_refl _) B.one))
  indicator_profile_is_flat I γ h := conv_triple_eq_self (B.indicator_profile_is_flat I γ h)
include hM in
theorem ultralimit_order_comparison (i : EquivariantRankEmbedding a b) :
    ∃ B' : ProfileRepresentation (X.mapAlongEmbedding i), B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).mapAlongEmbedding i :=
  ⟨B.transportByMap (·.mapAlongEmbedding i)
    (fun h => ⟨(map_embedding_compatible_iff i).2 h.1, (congrArg i.actOnFiltration2 h.2.1).trans (map_filtration_convolution _ _ _ _),
      (congrArg i.actOnFiltration2 h.2.2).trans (map_filtration_convolution _ _ _ _)⟩)
    (map_embedding_smul i) (fun _ => isometric_hom_map_innerProd_eq i.hom (i.subspaceRank Unit) _ _) (is_sharp_star_embedding_iff hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem exists_dual_profile_representation :
    ∃ B' : ProfileRepresentation X.dual_isDominated, B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).dual_isDominated :=
  ⟨B.transportByMap (·.dual_isDominated)
    (fun h => ⟨h.1.dual_isDominated, by simp only [dual_realization_vector_basis, h.2.2],
      by simp only [dual_realization_dual_basis, h.2.1]⟩)
    dual_realization_smul (fun h => by simp only [basisVectorPairing, dual_realization_vector_basis]; exact h.dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0))
    (IsSharpStar.dual_isDominated hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_interval_subspace_order_map (ι) :
    ∃ B' : ProfileRepresentation (X.transportData ι), B'.m = B.m ∧ ∀ γ, B'.filtrationEntropyProfile γ = (B.filtrationEntropyProfile γ).transportData ι :=
  ⟨B.transportByMap (·.transportData ι)
    (fun h => ⟨h.1.transportData ι, by simp only [reindex_realization_vector_basis]; exact h.F (digit_basis_vector_ne_zero (ι 0)),
      by simp only [reindex_realization_dual_basis]; exact h.H (coordinate_covector_is_finite (ι 0))⟩)
    (fun c A => reindex_realization_smul c A ι)
    (fun h => by simp only [basisVectorPairing, reindex_realization_vector_basis]; exact h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero (ι 0)))
    (IsSharpStar.transportData hM · ι), rfl, fun _ => rfl⟩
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
private theorem ultralimit_extensionality {E : Type*} [MetricSpace E] [MetricCone E] [CompleteCAT0Space E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => conePairing (x n) (y n)) atTop (𝓝 (conePairing x' y')) := by
  simpa only [Function.comp_def] using (continuous_cone_pairing.tendsto _).comp (hx.prodMk_nhds hy)
/-- States convergence of the first primal and dual coordinates of a sequence to those of the target configuration. -/
def ConfigurationConvergence (A : ℕ → ProjectiveDigitRealization a) (B : ProjectiveDigitRealization a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem filtration_ultralimit_const (B : ProjectiveDigitRealization a) : ConfigurationConvergence (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem ConfigurationConvergence.basisVectorPairing (h : ConfigurationConvergence A B) (W : ProjectiveDigitRealization a) :
    Tendsto (fun n => basisVectorPairing (A n) W) atTop (𝓝 (basisVectorPairing B W)) := ultralimit_extensionality h.1 tendsto_const_nhds
theorem ConfigurationConvergence.configuration_pairing_self (h : ConfigurationConvergence A B) :
    Tendsto (fun n => ProjectiveDigitRealization.basisVectorPairing (A n) (A n)) atTop (𝓝 (ProjectiveDigitRealization.basisVectorPairing B B)) := ultralimit_extensionality h.1 h.1
theorem ConfigurationConvergence.shift (h : ConfigurationConvergence A B) (k : ℕ) : ConfigurationConvergence (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem filtration_ultralimit_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} (hc : Tendsto c atTop (𝓝 c'))
    (h : ConfigurationConvergence A B) : ConfigurationConvergence (fun n => c n • A n) (c' • B) :=
  ⟨(continuous_cone_smul.tendsto _).comp (hc.prodMk_nhds h.1), (continuous_cone_smul.tendsto _).comp (hc.prodMk_nhds h.2)⟩
/-- Convergence of both summands gives convergence of their configuration sums to the sum of the limits. -/
theorem tendsto_configuration_sum {X Y Z : ℕ → ProjectiveDigitRealization a} {X' Y' Z' : ProjectiveDigitRealization a} (h : ∀ n, IsRealizationBox (X n) (Y n) (Z n))
    (h' : IsRealizationBox X' Y' Z') (hX : ConfigurationConvergence X X') (hY : ConfigurationConvergence Y Y') : ConfigurationConvergence Z Z' := by
  rw [ConfigurationConvergence, h'.2.1, h'.2.2]
  exact ⟨((continuous_cone_box.tendsto _).comp (hX.1.prodMk_nhds hY.1)).congr fun n => (h n).2.1.symm,
    ((continuous_cone_box.tendsto _).comp (hX.2.prodMk_nhds hY.2)).congr fun n => (h n).2.2.symm⟩
theorem le_of_val_tendsto_of_upper_bounds {X Y : ℕ → ProjectiveDigitRealization a} {X' Y' : ProjectiveDigitRealization a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (hSourceFamilyCompatible : ∀ m n, AreCompatibleRealizations (X m) (X n)) (hXY : ∀ m n, AreCompatibleRealizations (X m) (Y n))
    (hTargetFamilyCompatible : ∀ m n, AreCompatibleRealizations (Y m) (Y n)) (hX : ConfigurationConvergence X X') (hY : ConfigurationConvergence Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.realization_le_of_tendsto (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => hSourceFamilyCompatible _ _) (fun _ _ => hXY _ _)
    (fun _ _ => hTargetFamilyCompatible _ _) (hX.shift N) (hY.shift N)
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
/-- An antitone sequence of spectral pieces converges to a configuration retaining every common compatibility relation. -/
theorem exists_limit_of_antitone_sequence {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, ConfigurationConvergence (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, AreCompatibleRealizations (R.E (u k)) W) → AreCompatibleRealizations Y W := by
  have hu : CauchySeq fun k => basisVectorPairing (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.spectral_self_pairing_mono (hD _) (hD _) (hu' h)) ⟨0, forall_mem_range.2 fun _ => configuration_self_pairing_nonneg _⟩).cauchySeq
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hze => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hze.le (lt_of_le_of_lt ?_ (hN m hm n hn))⟩
    rw [dist_sq_first_coord_eq_pairings, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.mul_eq_zero_of_ne _ (hD m) _ (hD n) h]
      exact le_abs.2 (.inr (by linarith))
    · rw [configuration_pairing_comm (R.E (u m)) (R.E (u n)), R.mul_eq_zero_of_ne _ (hD n) _ (hD m) h]
      exact le_abs.2 (.inl (by linarith))
  simpa only [ConfigurationConvergence, and_assoc] using exists_limit_of_valuation_cauchy _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
include R in
/-- Extends a dense spectral resolution to all real levels with right continuous self pairings. -/
theorem exists_spectral_resolution_right_cont (hD : Dense D) : ∃ R' : SpectralResolution X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => basisVectorPairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hzs hA hL using hD.exists_seq_strictAnti_tendsto
  have hd := fun t k => (hA t k).2
  choose E' hP hc using fun t => R.exists_limit_of_antitone_sequence (hzs t).antitone (hd t)
  have hK := fun t s (hs : s ∈ D) (h : t < s) =>
    le_of_tendsto (hP t).configuration_pairing_self (((hL t).eventually (gt_mem_nhds h)).mono fun k hk => R.spectral_self_pairing_mono (hd t k) hs hk.le)
  have hW := fun t W (h : ∀ s ∈ D, AreCompatibleRealizations (R.E s) W) =>
    hc t W fun k => h _ (hd t k)
  have hS := fun t t' m n => R.compat _ (hd t m) _ (hd t' n)
  have hq := fun t n {W} (hz0 : AreCompatibleRealizations P₀ W) h => (R.sum _ (hd t n)).compat_of_isDominated hz0 (compatible_smul_left h _)
  have hX := fun t n => hq t n R.anchor_compatible_with_base (R.base _ (hd t n))
  have hQQ := fun t m n => hq t m (hq t n (realizations_compatible_self P₀) (R.spectral_piece_compatible_with_anchor _ (hd t n))).symm
    (hq t n (R.spectral_piece_compatible_with_anchor _ (hd t m)).symm (hS t t n m)).symm
  have hAnc := fun t => compatible_smul_right (hW t P₀ R.spectral_piece_compatible_with_anchor).symm (↑p - 1)
  have hQ := fun t => tendsto_configuration_sum (fun k => R.sum _ (hd t k)) (is_box_of_box_realization (hAnc t)) (filtration_ultralimit_const P₀)
      (filtration_ultralimit_smul tendsto_const_nhds (hP t))
  refine ⟨⟨E', fun t => P₀.box _ (hAnc t), R.anchor_compatible_with_base, fun t _ => hW t X R.base,
    fun t _ => hW t P₀ R.spectral_piece_compatible_with_anchor, fun s _ t _ => hW s _ fun r hr =>
      (hW t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_, fun s _ t _ h => ?_, fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => is_box_of_box_realization _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · obtain rfl | h := h.eq_or_lt
    · exact Le.reductionChain_refl _
    exact le_of_val_tendsto_of_upper_bounds (((hL s).eventually (gt_mem_nhds h)).mono fun k hk =>
      R.mono _ (hd s k) _ (hd t k) (hk.trans (hA t k).1).le) (hS s s) (hS s t) (hS t t) (hP s) (hP t)
  · obtain rfl | h := h.eq_or_lt
    · rfl
    exact tendsto_nhds_unique ((hP s).basisVectorPairing _) ((hP s).configuration_pairing_self.congr'
      (((hL s).eventually (gt_mem_nhds h)).mono fun k hk => (tendsto_nhds_unique ((hP t).basisVectorPairing _) (tendsto_const_nhds.congr fun j =>
        (R.mul_eq_zero_of_ne _ (hd s k) _ (hd t j) (hk.trans (hA t j).1).le).symm.trans (configuration_pairing_comm _ _))).symm.trans (configuration_pairing_comm _ _)))
  · exact tendsto_nhds_unique (hP t).configuration_pairing_self (tendsto_const_nhds.congr'
      (((hL t).eventually (gt_mem_nhds h)).mono fun k hk => (R.bot _ (hd t k) hk).symm))
  · have e := fun k => R.top _ (hd t k) (h.trans (hA t k).1.le)
    exact ⟨tendsto_nhds_unique (hP t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (hP t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact le_of_val_tendsto_of_upper_bounds (.of_forall fun k => R.lower _ (hd t k))
      (fun _ _ => (realizations_compatible_self X).smul _ _) (fun _ n => compatible_smul_left (hX t n).symm _) (hQQ t)
      (filtration_ultralimit_smul ((continuous_real_toNNReal.tendsto _).comp ((hL t).min tendsto_const_nhds))
        (filtration_ultralimit_const X)) (hQ t)
  · exact le_of_val_tendsto_of_upper_bounds (.of_forall fun k => R.upper _ (hd t k) (h.trans (hA t k).1.le))
      (hQQ t) (fun m _ => compatible_smul_right (hX t m) _) (fun _ _ => (realizations_compatible_self X).smul _ _) (hQ t)
      (filtration_ultralimit_smul ((continuous_real_toNNReal.tendsto _).comp ((hL t).const_mul _)) (filtration_ultralimit_const X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' => hb.trans_le
    (ge_of_tendsto (hP t').configuration_pairing_self (.of_forall fun k => hK t _ (hd t' k) (lt_of_le_of_lt ht' (hA t' k).1))), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((hP t).configuration_pairing_self.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hA t k).1)] with t' ht'
  exact (hK t' _ (hd t k) ht').trans_lt hk
end SpectralResolution
theorem configuration_sum_right_unique {X Y Y' Z : ProjectiveDigitRealization a} (h : IsRealizationBox X Y Z) (h' : IsRealizationBox X Y' Z) : Eqv Y Y' :=
  ⟨h.box_complement_eq.1.trans h'.box_complement_eq.1.symm, h.box_complement_eq.2.trans h'.box_complement_eq.2.symm⟩
section
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.totalValuation = 1)
include hM
/-- For nested flat configurations between an anchor and its p multiple, the pairing of their differences from the anchor equals the smaller self pairing. -/
theorem spectral_difference_pairing_eq_self {P R R' V V' : ProjectiveDigitRealization a} (hP : P.IsSharpStar) (hR : R.IsSharpStar) (hV : IsRealizationBox P V R)
    (hV' : IsRealizationBox P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : basisVectorPairing V V' = basisVectorPairing V V := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨U, hU⟩ := h'
  have hVW := configuration_sum_cancel_common hV hV' hW
  have hAnchorSumCompatible := (configuration_sum_compatible_left hV).symm
  have hDifferenceTermsCompatible := hVW.1.symm
  have hDifferenceSumCompatible := hW.compat_of_isDominated (configuration_sum_compatible_right hV) hDifferenceTermsCompatible
  have hRemainderTestCompatible := hU.compatible_complement_of_box hDifferenceSumCompatible (compatible_smul_left hV.1 _)
  have e := configuration_pairing_smul_left ↑p P V
  have r := scaled_pairing_le_flat_self_pairings hM hP hR hAnchorSumCompatible
  rw [configuration_pairing_comm P R, hV.basisVectorPairing (realizations_compatible_self P) hV.1.symm, configuration_pairing_comm V P] at r
  push_cast at e
  linarith [hW.basisVectorPairing (configuration_sum_compatible_right hV) hDifferenceTermsCompatible, hU.basisVectorPairing hDifferenceSumCompatible hRemainderTestCompatible, hV.basisVectorPairing hV.1 (realizations_compatible_self V),
    hV.basisVectorPairing hAnchorSumCompatible (configuration_sum_compatible_right hV).symm, hV.basisVectorPairing (realizations_compatible_self P) hV.1.symm,
    hVW.basisVectorPairing (realizations_compatible_self V) hDifferenceTermsCompatible, hDifferenceTermsCompatible.configuration_pairing_nonneg, hRemainderTestCompatible.configuration_pairing_nonneg,
    configuration_pairing_comm P R, configuration_pairing_comm V P, configuration_pairing_comm V R, configuration_pairing_comm V V']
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
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : ProjectiveDigitRealization a, c • c⁻¹ • Y = Y := fun Y => by
    rw [digit_realization_smul_smul, mul_inv_cancel₀ hc₀, digit_realization_one_smul]
  have : Nonempty (ProjectiveDigitRealization a) := ⟨P₀⟩
  choose! Y hY using id ge
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, anchor_compatible_with_base,
    fun t ht => compatible_smul_left ((hY t ht).compatible_complement_of_box anchor_compatible_with_base (base t ht)) _,
    fun t ht => compatible_smul_left ((hY t ht).compatible_complement_of_box (realizations_compatible_self P₀) (ge t ht).compat_of_isDominated.symm) _,
    fun s hs t ht =>
      ((hY s hs).compatible_complement_of_box (hY t ht).1 ((hY t ht).compatible_complement_of_box (ge s hs).compat_of_isDominated (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => Le.smul ((mono s hs t ht hst).imp fun W => configuration_sum_cancel_common (hY s hs) (hY t ht)) _, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · simp only [configuration_pairing_smul_left, configuration_pairing_smul_right,
      spectral_difference_pairing_eq_self hM hP (conv_triple_eq_self s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := configuration_sum_right_unique (bot t ht hlt ▸ hY t ht) (configuration_sum_zero_smul_right (realizations_compatible_self P₀))
    simp [configuration_pairing_smul_left, configuration_pairing_smul_right, configuration_pairing_congr_eqv e e]
  · have h₂ : IsRealizationBox P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [digit_realization_one_smul, hc, add_tsub_cancel_of_le hp.le] using is_box_of_scaled_copies P₀ 1 c
    have e := configuration_eqv_smul (configuration_sum_right_unique (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [digit_realization_smul_smul, inv_mul_cancel₀ hc₀, digit_realization_one_smul] at e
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
theorem IsDegreeRealization.compat_of_isDominated (h : IsDegreeRealization E e A f) (hW : ∀ i, AreCompatibleRealizations (E i) W) : AreCompatibleRealizations A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.compat_of_isDominated h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.compatible_complement_of_box h₁ h₂
  | smul c _ h₁ => exact compatible_smul_left h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem IsDegreeRealization.represented_pairing_eq_inner (h : IsDegreeRealization E e A f) (hW : ∀ i, AreCompatibleRealizations (E i) W)
    (hw : ∀ i, basisVectorPairing (E i) W = ⟪e i, w⟫_ℝ) : basisVectorPairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB hz1 hz2 => rw [hs.basisVectorPairing (hA.compat_of_isDominated hW) (hB.compat_of_isDominated hW), hz1, hz2, inner_add_left]
  | diff hs hA hC hz1 hz2 =>
    rw [inner_sub_left, ← hz1, ← hz2,
      hs.basisVectorPairing (hA.compat_of_isDominated hW) (hs.compatible_complement_of_box (hA.compat_of_isDominated hW) (hC.compat_of_isDominated hW))]
    ring
  | smul c _ hz1 => rw [configuration_pairing_smul_left, hz1, real_inner_smul_left]
  | lim _ hl _ hf hz1 =>
    exact tendsto_nhds_unique (hl.basisVectorPairing W) ((hf.inner tendsto_const_nhds).congr fun k => (hz1 k).symm)
variable (hc : ∀ i j, AreCompatibleRealizations (E i) (E j)) (he : ∀ i j, basisVectorPairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem IsDegreeRealization.commonRefinement (h : IsDegreeRealization E e A f) (h' : IsDegreeRealization E e B g) : AreCompatibleRealizations A B ∧ basisVectorPairing A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, AreCompatibleRealizations (E i) B := fun i => (h'.compat_of_isDominated fun j => hc j i).symm
  refine ⟨h.compat_of_isDominated hB, h.represented_pairing_eq_inner hB fun i => ?_⟩
  rw [configuration_pairing_comm, h'.represented_pairing_eq_inner (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem IsDegreeRealization.dist_eq_scaled_dist (h : IsDegreeRealization E e A f) (h' : IsDegreeRealization E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_first_coord_eq_pairings, (h.commonRefinement hc he h).2, (h'.commonRefinement hc he h').2,
    (h.commonRefinement hc he h').2, dist_eq_norm, norm_sub_sq_real]
  simp only [real_inner_self_eq_norm_sq]; ring
theorem isClosed_represented_vectors : IsClosed {f | ∃ A, IsDegreeRealization E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, hz1, hz2, hz3⟩ := exists_limit_of_valuation_cauchy A (fun m k => ((hA m).commonRefinement hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).dist_eq_scaled_dist hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro hz1 hz2) hz3 hfg⟩
end Rep
section
variable {n : Measure ℝ}
structure Integral (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → ProjectiveDigitRealization a
  compat : ∀ {φ ψ}, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → AreCompatibleRealizations (I φ) (I ψ)
  conePairing : ∀ {φ ψ}, IsNonnegSquareIntegrable n φ → IsNonnegSquareIntegrable n ψ → basisVectorPairing (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem inner_toLp_eq_integral_mul {φ ψ : ℝ → ℝ} (hf : MemLp φ 2 n) (hg : MemLp ψ 2 n) :
    ⟪hf.toLp φ, hg.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply', conj_trivial]
/-- Builds an integral representation of an ordered compatible family whose pairings encode the measure of initial intervals. -/
theorem exists_integral_of_ordered_family [IsFiniteMeasure n] (E : ℝ → ProjectiveDigitRealization a) (hc : ∀ s t, AreCompatibleRealizations (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → basisVectorPairing (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, AreCompatibleRealizations (E t) W) → ∀ φ, IsNonnegSquareIntegrable n φ → AreCompatibleRealizations (J.I φ) W := by
  have he : ∀ s t, basisVectorPairing (E s) (E t) =
      ⟪unitStep n (measurableSet_Iic (a := s)), unitStep n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      simp only [unitStep, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [configuration_pairing_comm, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hf : IsNonnegSquareIntegrable n φ),
      ∃ A, IsDegreeRealization E (fun t => unitStep n (measurableSet_Iic (a := t))) A (hf.1.toLp φ) :=
    fun φ hf => nonneg_memLp_subset_closed_cone (C := {v | ∃ A, IsDegreeRealization E _ A v}) (isClosed_represented_vectors hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (is_box_of_box_realization (hA.commonRefinement hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => (hle s t h).imp fun Y hY => by
        convert IsDegreeRealization.diff hY (.gen s) (.gen t) using 1
        simp only [unitStep, indicatorConstLp]; rw [← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hf.1.coeFn_toLp, hf.2] with x hz1 hz2; rwa [hz1])
  have : Nonempty (ProjectiveDigitRealization a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hf hg => ((hI _ hf).commonRefinement hc he (hI _ hg)).1, fun hf hg => ?_⟩, fun t => ?_,
    fun W hW φ hf => (hI φ hf).compat_of_isDominated hW⟩
  · rw [((hI _ hf).commonRefinement hc he (hI _ hg)).2, inner_toLp_eq_integral_mul]
  have hA : IsDegreeRealization E _ (I ((Iic t).indicator 1)) (unitStep n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.commonRefinement hc he (.gen t)
  exact eqv_of_self_pairing_gap_nonpos hp.1 (by rw [hp.2, (hA.commonRefinement hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem is_integral_sum_of_ae_eq_add (hf : IsNonnegSquareIntegrable n φ) (hg : IsNonnegSquareIntegrable n ψ) (hk : IsNonnegSquareIntegrable n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsRealizationBox (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, IsNonnegSquareIntegrable n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hr => by
    rw [← integral_add (hf.integrable_slope_product hr) (hg.integrable_slope_product hr)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  refine is_configuration_sum_of_pairings (J.compat hf hg) (J.compat hf hk) (J.compat hg hk) ?_ ?_ ?_ <;> simp only [J.conePairing, *, k hf, k hg, k hk]
theorem configuration_eqv_smul (c : ℝ≥0) (hf : IsNonnegSquareIntegrable n φ) (hg : IsNonnegSquareIntegrable n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, IsNonnegSquareIntegrable n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine eqv_of_self_pairing_gap_nonpos (compatible_smul_right (J.compat hg hf) c) ?_
  rw [configuration_pairing_smul_left, configuration_pairing_smul_right, configuration_pairing_smul_right, J.conePairing hg hg, J.conePairing hf hf, J.conePairing hg hf, k hg,
    k hf, ← J.conePairing hf hg, configuration_pairing_comm, J.conePairing hg hf, k hf]
  linarith
theorem eqv_box_of_is_box (hf : IsNonnegSquareIntegrable n φ) (hg : IsNonnegSquareIntegrable n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [digit_realization_one_smul] using J.configuration_eqv_smul 1 hf hg (h.mono fun x hx => by simp [hx])
end Integral
end
def add_degree_step (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem nonneg_memLp_prime_step_weight {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : IsNonnegSquareIntegrable n (add_degree_step p t) :=
  IsNonnegSquareIntegrable.nonneg_memLp_of_measurable_bounded (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold add_degree_step; split_ifs <;> simp [(Fact.out : p.Prime).one_le])
def geometricProfileSum (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
theorem measurable_geometric_profile_sum : Measurable (geometricProfileSum p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
theorem geometric_profile_sum_mem_Ico {lo x : ℝ} (hz1 : 1 < lo) (hz2 : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    geometricProfileSum p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold geometricProfileSum
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩
def pull (γ : BoundedMeasurableProfile (p := p)) (x : ℝ) : ℝ := γ.1 (geometricProfileSum p x) * x⁻¹
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : ProjectiveDigitRealization a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, IsNonnegSquareIntegrable n φ → AreCompatibleRealizations (J.I φ) X
  conv_triple_eq_self : (J.I fun _ => 1).IsSharpStar
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (add_degree_step p t))
  upper : ∀ t, lo ≤ t → Le (J.I (add_degree_step p t)) ((p * t).toNNReal • X)
/-- A spectral resolution on a dense set yields a supported measure and a configuration integral with the required comparison inequalities. -/
theorem SpectralResolution.nonempty_spec_of_dense_resolution [IsAlgClosed K] (hM : M.totalValuation = 1) {X P₀ : ProjectiveDigitRealization a} {lo : ℝ} {D : Set ℝ}
    (R₀ : SpectralResolution X P₀ lo D) (hD : Dense D) (hP : P₀.IsSharpStar) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_spectral_resolution_right_cont hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => basisVectorPairing (R.E t) (R.E t), fun _ _ => R.spectral_self_pairing_mono trivial trivial, hR⟩
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = basisVectorPairing P₀ P₀ := fun t h =>
    configuration_pairing_congr_eqv (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (basisVectorPairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, shift_scale_tendsto_atTop, hW⟩ := exists_integral_of_ordered_family (n := G.measure) R.E
    (R.compat · trivial · trivial) (R.mono · trivial · trivial) fun s t h => by
      rw [R.mul_eq_zero_of_ne s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero, ENNReal.toReal_ofReal (configuration_self_pairing_nonneg _)]
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx h) (measure_union_null hlo hhi)
  have hA : IsNonnegSquareIntegrable G.measure fun _ => (1 : ℝ) := IsNonnegSquareIntegrable.const zero_le_one
  have hI := fun t : ℝ => hA.nonneg_memLp_indicator (measurableSet_Iic (a := t))
  have h1P := configuration_eqv_trans (J.eqv_box_of_is_box (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (configuration_eqv_trans (shift_scale_tendsto_atTop (p * lo)) (R.top _ trivial le_rfl))
  have hc : ((↑p - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ := fun t => configuration_sum_unique_up_to_eqv (R.sum t trivial) (configuration_sum_congr_eqv
    (J.is_integral_sum_of_ae_eq_add hA ((hI t).smul (↑p - 1)) (nonneg_memLp_prime_step_weight (p := p) t)
      (.of_forall fun x => by by_cases hx : x ≤ t <;> simp [add_degree_step, hx, hc])) h1P (configuration_eqv_trans (J.configuration_eqv_smul _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (configuration_eqv_smul (shift_scale_tendsto_atTop t) _)) (configuration_eqv_refl _))
  exact ⟨⟨G.measure, hs, J, fun hφ => hW X (R.base · trivial) _ hφ, hP.congr hM (configuration_eqv_symm h1P),
    fun t ht => Le.congr (by simpa only [min_eq_left ht] using R.lower t trivial) (configuration_eqv_refl _) (hQ t),
    fun t ht => (R.upper t trivial ht).congr (hQ t) (configuration_eqv_refl _)⟩⟩
namespace Spec
variable {X : ProjectiveDigitRealization a} {lo : ℝ} (S : Spec X lo)
instance : IsFiniteMeasure S.n := S.fin
section
variable (hlo : 0 < lo)
include hlo
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lower_le_prime_mul_lower : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem nonneg_memLp_inv_coordinate : IsNonnegSquareIntegrable S.n fun x => x⁻¹ := by
  exact .nonneg_memLp_of_measurable_bounded measurable_inv lo⁻¹ (S.supp.mono fun x hx => ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩)
/-- Bounds the integral of the reciprocal coordinate by the base configuration. -/
theorem integral_inv_le_base : Le (S.J.I fun x => x⁻¹) X := by
  have hi := nonneg_memLp_inv_coordinate S hlo
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hF := subadditive_le_zero_of_local_linear (C := (lo ^ 2)⁻¹) (lower_le_prime_mul_lower hlo) one_pos S.supp
    (fun φ => mixedLinePairing X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (basisVectorPairing X (S.J.I φ) - basisVectorPairing (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hzf hzg hzh h => by
      have hs := S.J.is_integral_sum_of_ae_eq_add hzf hzg hzh (.of_forall h)
      linarith [mixed_line_pairing_add_right_le hs X (S.J.I fun x => x⁻¹), configuration_pairing_sum_right hs (S.base hzf) (S.base hzg),
        configuration_pairing_sum_right hs (S.J.compat hzf hi) (S.J.compat hzg hi)])
    (fun δ hzd t ht ψ hzg hs => by
      beta_reduce
      have ht0 := hlo.trans_le ht.1
      set c : ℝ≥0 := (p * t).toNNReal⁻¹
      have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp ht0).le]
      have e : (p * t)⁻¹ * p = t⁻¹ := by field_simp
      have hu := (nonneg_memLp_prime_step_weight (n := S.n) (p := p) t).smul c
      have hd := hi.subtractProfiles hu (by
        filter_upwards [S.supp] with x hx
        simp only [hc, add_degree_step, mul_ite, e, mul_one]
        split_ifs <;> apply inv_anti₀ (hlo.trans_le hx.1) <;> nlinarith [ht.1, hx.2])
      obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * add_degree_step p t x) X := by
        refine ((S.upper t ht.1).smul c).congr
          (configuration_eqv_symm (S.J.configuration_eqv_smul c (nonneg_memLp_prime_step_weight t) hu (.of_forall fun _ => rfl))) ?_
        simpa only [digit_realization_smul_smul, c, digit_realization_one_smul,
          inv_mul_cancel₀ (by simp [mul_pos hp ht0] : (p * t).toNNReal ≠ 0)] using configuration_eqv_refl X
      have hI := integral_mono_ae (hd.integrable_slope_product hzg) (hzg.integrable_of_moment_or_weight.const_mul ((lo ^ 2)⁻¹ * δ)) (by
        filter_upwards [S.supp, hs, hzg.2] with x hx hxs hx0
        by_cases h : ψ x = 0
        · simp [h]
        obtain ⟨h1, h2⟩ := hxs h
        have hx' := hlo.trans_le hx.1
        refine mul_le_mul_of_nonneg_right ?_ hx0
        simp only [hc, add_degree_step, h2, ↓reduceIte]
        rw [e, inv_sub_inv hx'.ne' ht0.ne', div_le_iff₀ (by positivity)]
        have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
          rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
        nlinarith [mul_le_mul_of_nonneg_left h4 hzd.1.le])
      rw [integral_const_mul] at hI
      linarith [S.J.conePairing hd hzg, mixed_pairing_le_sub_add_summand hD (S.J.is_integral_sum_of_ae_eq_add hu hd hi (.of_forall fun x => by ring)) (S.base hi).symm
        (S.J.compat hu hzg) (S.base hzg).symm (S.J.compat hi hzg)]) hi
  beta_reduce at hF
  exact le_of_mixed_line_pairing_le (S.base hi) (by linarith)
/-- The integral of the reciprocal coordinate recovers the base configuration up to equivalence. -/
theorem integral_inv_eqv_base : Eqv (S.J.I fun x => x⁻¹) X := by
  have hInvSquareIntegrable := nonneg_memLp_inv_coordinate S hlo
  have h2 := half_pos hlo
  have upperRawDigitProfile := nonneg_memLp_prime_step_weight (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := integral_inv_le_base S hlo
  have hF := subadditive_le_zero_of_local_linear (C := (lo / 2 * lo)⁻¹) (lower_le_prime_mul_lower hlo) h2 S.supp
    (fun φ => basisVectorPairing X (S.J.I φ) - basisVectorPairing (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hzf hzg hzh h => by
      have hs := S.J.is_integral_sum_of_ae_eq_add hzf hzg hzh (.of_forall h)
      linarith [configuration_pairing_sum_right hs (S.base hzf) (S.base hzg),
        configuration_pairing_sum_right hs (S.J.compat hzf hInvSquareIntegrable) (S.J.compat hzg hInvSquareIntegrable)])
    (fun δ hzd t ht ψ hzg hs => by
      beta_reduce
      have hs0 : lo / 2 < t - δ := by linarith [ht.1, hzd.2]
      have hv := nonneg_memLp_prime_step_weight (n := S.n) (p := p) (t - δ)
      have h1 := (S.lower _ (by linarith [ht.2, hzd.1])).configuration_pairing_mono_left (compatible_smul_left (S.base hzg).symm _) (S.J.compat hv hzg)
      rw [configuration_pairing_smul_left, Real.coe_toNNReal (t - δ) (by linarith), S.J.conePairing hv hzg, integral_congr_ae (g := ψ) ?_] at h1
      swap
      · filter_upwards [hs] with x hx
        by_cases h : ψ x = 0
        · simp [h]
        · simp [add_degree_step, not_le.2 (hx h).1]
      have hI := integral_mono_ae ((hzg.integrable_of_moment_or_weight.const_mul (t - δ)⁻¹).sub (hInvSquareIntegrable.integrable_slope_product hzg))
        (hzg.integrable_of_moment_or_weight.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
        filter_upwards [S.supp, hs, hzg.2] with x hx hxs hx0
        by_cases h : ψ x = 0
        · simp [h]
        obtain ⟨h3, h4⟩ := hxs h
        have hx' := hlo.trans_le hx.1
        rw [Pi.sub_apply, ← sub_mul]
        refine mul_le_mul_of_nonneg_right ?_ hx0
        rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
        have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
          rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
        nlinarith [mul_le_mul_of_nonneg_left h5 hzd.1.le])
      rw [integral_sub' (hzg.integrable_of_moment_or_weight.const_mul _) (hInvSquareIntegrable.integrable_slope_product hzg), integral_const_mul,
        integral_const_mul] at hI
      linarith [S.J.conePairing hInvSquareIntegrable hzg, (le_inv_mul_iff₀ (by linarith)).2 h1]) upperRawDigitProfile
  beta_reduce at hF
  have hIntegralTermsCompatible := S.J.compat hInvSquareIntegrable upperRawDigitProfile
  have hDifferenceStepCompatible := hO.compatible_complement_of_box hIntegralTermsCompatible (S.base upperRawDigitProfile).symm
  have hSummandBaseCompatibility := configuration_sum_compatible_right hO
  have h1 := (S.lower _ (by linarith [lower_le_prime_mul_lower (p := p) hlo])).configuration_pairing_mono_left (compatible_smul_left hSummandBaseCompatibility _) hDifferenceStepCompatible.symm
  rw [configuration_pairing_smul_left, Real.coe_toNNReal _ h2.le] at h1
  have h4 : basisVectorPairing X O ≤ 0 := by nlinarith [hO.basisVectorPairing hIntegralTermsCompatible hDifferenceStepCompatible, configuration_pairing_comm (S.J.I (add_degree_step p (lo / 2))) O]
  refine eqv_of_self_pairing_gap_nonpos (S.base hInvSquareIntegrable) ?_
  linarith [hO.basisVectorPairing (S.base hInvSquareIntegrable) hSummandBaseCompatibility.symm, hO.basisVectorPairing (realizations_compatible_self (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.basisVectorPairing hO.1 (realizations_compatible_self O),
    hO.1.configuration_pairing_nonneg, configuration_pairing_comm (S.J.I fun x => x⁻¹) X, configuration_pairing_comm O (S.J.I fun x => x⁻¹), configuration_pairing_comm O X]
end
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (geometricProfileSum p)
/-- Relates the profile pairing integral for the reweighted pushforward measure to the pairing integral of the pulled profiles. -/
theorem profile_integral_eq_pulled_integral (γ γ' : BoundedMeasurableProfile (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hzc : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map measurable_geometric_profile_sum.aemeasurable hzc.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  congr 1; ext x
  simp [pull, NNReal.smul_def, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem integral_indicator_is_flat [IsAlgClosed K] (hM : M.totalValuation = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsSharpStar := by
  have h1 : IsNonnegSquareIntegrable S.n fun _ => (1 : ℝ) := .const zero_le_one
  have u := h1.nonneg_memLp_indicator hA
  have v := h1.nonneg_memLp_indicator hA.compl
  refine IsSharpStar.selectedGradedLayers hM (S.J.is_integral_sum_of_ae_eq_add u v h1
    (ae_of_all _ fun x => (indicator_self_add_compl_apply A 1 x).symm)) ?_ S.conv_triple_eq_self
  rw [S.J.conePairing u v]
  exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])
variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_profile_nonneg_memLp (γ : BoundedMeasurableProfile (p := p)) : IsNonnegSquareIntegrable S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  exact .nonneg_memLp_of_measurable_bounded ((γ.2.1.comp measurable_geometric_profile_sum).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith [hx.1])),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ (h₁.le.trans hx.1))).trans (hB ⟨_, geometric_profile_sum_mem_Ico h₁ h₂ hx, rfl⟩)⟩)
theorem indicator_profile_pull_is_flat [IsAlgClosed K] (hM : M.totalValuation = 1) (I : Set ℝ) (γ : BoundedMeasurableProfile (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).IsSharpStar := by
  set G := geometricProfileSum p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := measurable_geometric_profile_sum (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : IsNonnegSquareIntegrable S.n fun _ => (1 : ℝ) := .const zero_le_one
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.nonneg_memLp_indicator (hG.inter hP)
  have hB := h1.nonneg_memLp_indicator (hG.diff hP)
  have hB' := hB.smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine IsSharpStar.joinVal hM (S.J.is_integral_sum_of_ae_eq_add hA hB' (S.pull_profile_nonneg_memLp h₁ h₂ γ) ?_) ?_ (S.integral_indicator_is_flat hM (hG.inter hP))
    (IsSharpStar.congr hM ((S.integral_indicator_is_flat hM (hG.diff hP)).is_sharp_star_prime_zpow_smul hM (-1))
      (configuration_eqv_symm (S.J.configuration_eqv_smul _ hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw0 := one_pos.trans_le (geometric_profile_sum_mem_Ico h₁ h₂ hx).1
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : geometricProfileSum p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [geometricProfileSum, hxp] <;>
      field_simp
  · rw [S.J.conePairing hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)
include S in
/-- Provides a measurable profile representation of the configuration from the spectral construction. -/
theorem profile_representation [IsAlgClosed K] (hM : M.totalValuation = 1) : Nonempty (ProfileRepresentation X) := by
  have hlo := one_pos.trans h₁
  have hi := S.nonneg_memLp_inv_coordinate hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.integrable_slope_product hi).2
  have hadm := S.pull_profile_nonneg_memLp h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply measurable_geometric_profile_sum measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => geometric_profile_sum_mem_Ico h₁ h₂ hx))
    filtrationEntropyProfile := fun γ => S.J.I (pull γ)
    add := fun γ γ' sumProfile h => S.J.is_integral_sum_of_ae_eq_add (hadm γ) (hadm γ') (hadm sumProfile)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.configuration_eqv_smul c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    cone_pairing_eq_joint_moment := fun γ γ' => (S.J.conePairing (hadm γ) (hadm γ')).trans (S.profile_integral_eq_pulled_integral γ γ')
    one := configuration_eqv_trans (S.J.eqv_box_of_is_box hi (hadm _)
      (ae_of_all _ fun x => by simp [pull, BoundedMeasurableProfile.const])) (S.integral_inv_eqv_base hlo)
    indicator_profile_is_flat := S.indicator_profile_pull_is_flat h₁ h₂ hM }⟩
end Spec
