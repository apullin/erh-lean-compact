module

public import DigitFiltration.Projective.StarNormBounds
public import DigitFiltration.Projective.LineCoordinates
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.DivisorGeneration

/-! Bounds the energy of approximate projective pairs and computes codimensions and triangular jet matrices for homogeneous ternary polynomials. -/

section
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
  exact ⟨hc.1.symm, hc.2.symm⟩
variable (X : ProjectiveDigitRealization a) (j : ℕ) (c : IntegralOppositePair M)
theorem specialized_line_first_basis_eq : specializedLineFiltration X j c (e p 0) = (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)).gradedJetEvaluation j (0 : K) c := by
  rw [specializedLineFiltration, shifted_line_first_basis_eq_standard]
theorem norm_vector_line_eq_section_norm : radialNorm X.vectorLineSection = primeFieldSectionNorm fun s ↦ X.F (projectiveDigitVector s) := rfl
theorem specialized_line_smul_eq_of_ne_zero {r : ZMod p} (hr : r ≠ 0) v : specializedLineFiltration X j c (r • v) = specializedLineFiltration X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := exists_gl_projective_scaling hr
  rw [specializedLineFiltration, specializedLineFiltration, funext (shifted_line_filtration_smul_eq_gl X hr h₁ h₂ v), ← prime_point_zero (K := K) (p := p),
    specialize_prime_field_support_gl (fun s ↦ X.F (shiftedLineRepresentative v s)), h₂, mul_zero]
theorem law_specialized_line_eq_vector_line : (specializedLineFiltration X j c (e p 0)).slopeMeasure = X.vectorLineSection.slopeMeasure := by
  rw [specialized_line_first_basis_eq, law_specialized_prime_field_support]; rfl
theorem norm_specialized_line_eq_vector_line : radialNorm (specializedLineFiltration X j c (e p 0)) = radialNorm X.vectorLineSection := by
  rw [specialized_line_first_basis_eq, norm_specialized_prime_field_support]; rfl
theorem mean_specialized_line_eq_zero : (specializedLineFiltration X j c (e p 0)).slopeMoment = 0 := by
  have hs : X.vectorLineSection.slopeMoment = 0 := by
    change (primeFieldSection (fun s ↦ X.F (projectiveDigitVector s)) OnePoint.infty).slopeMoment = 0
    rw [mean_prime_field_section_eq_sum]
    exact Finset.sum_eq_zero fun s _ ↦ X.realization_mean_zero_and_norm (projective_vector_ne_zero s)
  rw [← hs]; simp only [ValuedFiltration.slopeMoment, law_specialized_line_eq_vector_line]
theorem truncation_dist_specialized_line_eq (A : ℝ≥0) : dist (specializedLineFiltration X j c (e p 0)) ((specializedLineFiltration X j c (e p 0)).truncateRange A) =
    dist X.vectorLineSection (X.vectorLineSection.truncateRange A) := by
  have h₁ := ValuedFiltration.dist_truncate_sq_eq_tail_integral A (specializedLineFiltration X j c (e p 0))
  have h₂ := ValuedFiltration.dist_truncate_sq_eq_tail_integral A X.vectorLineSection
  rw [law_specialized_line_eq_vector_line] at h₁
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (h₁.trans h₂.symm)
open RankedSubspaceSystem in
theorem grid_specialized_line_hom θ ϱ (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) {n n' : N.F}
    (hn : ValuedFiltration.IsOppositeFiltration n n')
    (hk : ∀ x, ValuedFiltration.IsSplitAlongFiltration n n' (mapFiltration φ hφ x)) : ∑ s, conePairing (mapFiltration φ hφ (X.F (projectiveDigitVector s))) n ≤
      conePairing (mapFiltration φ hφ (specializedLineFiltration X j (primePowerGridCell p X.opposite_pairs j θ ϱ) (e p 0))) n := by
  obtain ⟨c', hz, hz'⟩ := cell_retraction_map_compatible (primePowerGridCell p X.opposite_pairs j θ ϱ) φ hφ
  have hc := (mutual_filtration_parallelism c'.opposite_pairs hn (hz ▸ hk _) (hz' ▸ hk _)).1
  rw [specialized_line_first_basis_eq, specialized_prime_field_support_hom _ j _ _ φ hφ c' hz hz']
  exact sum_inner_le_specialized_support_inner _ j _ hc
namespace HasApproximateProjectivePair
variable {X j c} {η : ℝ} (h : HasApproximateProjectivePair X j c η)
include h
theorem specialized_line_equivariant (g : finitaryDigitAutomorphisms p) {v} (statusFlagWeight : v ≠ 0) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (specializedLineFiltration X j c v) = specializedLineFiltration X j c (g.1 v) := by
  rw [specializedLineFiltration, specializedLineFiltration, SubspaceSystemAction.actOnFiltration2, specialized_prime_field_support_hom _ j _ c _ _ c (h.inv g).1.symm (h.inv g).2.symm]
  congr 2
  funext s
  rw [← act_shifted_line_representative]
  exact X.vector_equivariant _ _ (shifted_line_representative_ne_zero statusFlagWeight s)
theorem sum_pairing_le_pairing {Z : M.F} (integerNodeProjectiveConv : X.IsParallelToDigitBasis 0 Z) :
    ∑ s, conePairing (X.F (projectiveDigitVector s)) Z ≤ conePairing (specializedLineFiltration X j c (e p 0)) Z := by
  rw [specialized_line_first_basis_eq]; exact sum_inner_le_specialized_support_inner _ j _ (h.pairwise_split Z integerNodeProjectiveConv)
/-- The specialized line filtration has the stated pairing with the distinguished direction and is compatible with its opposite pair. -/
theorem line_pairing_direction_and_compat : conePairing (specializedLineFiltration X j c (e p 0)) X.V = (p + 1) * radialNorm (X.f 0) ^ 2 ∧
    FlatLocus X.V X.V' (specializedLineFiltration X j c (e p 0)) := by
  have hk := specialized_support_pairing_common (z := fun s ↦ X.F (projectiveDigitVector s)) j (0 : K) X.plane_filtrations_are_opposite
    (line_vector_direction_compatible X) (h.pairwise_split _ (first_basis_direction_compatible X)) (h.pairwise_split _ (first_basis_opposite_direction_compat X))
  rw [specialized_line_first_basis_eq]
  exact ⟨by rw [hk.1, Finset.sum_congr rfl fun s _ ↦ line_vector_inner_direction_eq_norm_sq X s, sum_const_prime_field_projective_line], hk.2.2⟩
omit [Infinite K] [Algebra (ZMod p) K] in
/-- The pairing defect against the first opposite pair is bounded by twice the approximation tolerance times the test norm. -/
theorem pairing_defect_le_of_cell_compatible {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration c.z c.z' y) :
    integratedDegreeDefect (X.f 0) (X.h 0) y ≤ 2 * η * radialNorm y := by
  set q := ((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹
  have hq : conePairing y (q • c.z) + conePairing y (q • c.z') = 0 := by
    rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add, (c.opposite_pairs.is_split_along_iff_pairing_sum_zero y).1 hy, mul_zero]
  have d₁ := (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist y (q • c.z) (X.f 0)).trans
    (mul_le_mul_of_nonneg_left h.tendsto_of_approximation (radial_norm_nonneg y)))
  have d₂ := (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist y (q • c.z') (X.h 0)).trans
    (mul_le_mul_of_nonneg_left h.opposite_approx_dist_le (radial_norm_nonneg y)))
  change -(conePairing y (X.f 0) + conePairing y (X.h 0)) ≤ 2 * η * radialNorm y
  linarith
theorem specialized_line_pairing_defect_le : integratedDegreeDefect (X.f 0) (X.h 0) (specializedLineFiltration X j c (e p 0)) ≤ 2 * η * radialNorm X.vectorLineSection := by
  rw [← norm_specialized_line_eq_vector_line X j c]
  exact h.pairing_defect_le_of_cell_compatible (by rw [specialized_line_first_basis_eq]; exact CompletedFamilyFiltration.cell_specialization_compatible (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) j _ c)
theorem specialized_line_inner_second_eq_add : conePairing (specializedLineFiltration X j c (e p 0)) (X.f 1) =
    conePairing (specializedLineFiltration X j c (e p 0)) (X.h 0) + (p + 1) * radialNorm (X.f 0) ^ 2 := by
  rw [second_basis_eq_first_dual_box_direction X, FlatLocus.pairing_sum_le_pairing_box X.plane_filtrations_are_opposite (first_dual_compatible_direction_pair X) h.line_pairing_direction_and_compat.2, h.line_pairing_direction_and_compat.1]
theorem pairing_defect_second_eq_first : integratedDegreeDefect (X.f 1) (X.h 1) (specializedLineFiltration X j c (e p 0)) =
    integratedDegreeDefect (X.f 0) (X.h 0) (specializedLineFiltration X j c (e p 0)) := by
  have hV := h.line_pairing_direction_and_compat.2
  change -(_ + _) = -(_ + _)
  rw [second_basis_eq_first_dual_box_direction X, second_dual_eq_first_box_opp_direction X, FlatLocus.pairing_sum_le_pairing_box X.plane_filtrations_are_opposite (first_dual_compatible_direction_pair X) hV,
    FlatLocus.pairing_sum_le_pairing_box ((cone_box_comm _ _).trans X.plane_filtrations_are_opposite) (first_vector_compatible_direction_pair X).symm hV.symm]
  unfold FlatLocus at hV
  linarith
theorem pairing_defect_third_nonpos : integratedDegreeDefect (X.f 2) (X.h 2) (specializedLineFiltration X j c (e p 0)) ≤ 0 := by
  have hn : ValuedFiltration.IsOppositeFiltration (X.f 2) (X.h 2) := X.reversed_directions_are_opposite (coordinate_covector_is_finite 2) (by simp)
  have hk := specialized_support_pairing_common (z := fun s ↦ X.F (projectiveDigitVector s)) j (0 : K) hn
    (fun s ↦ (hn.is_split_along_iff_pairing_sum_zero _).2 (by rw [line_vector_inner_second_basis_zero, line_vector_inner_second_dual_zero, add_zero]))
    (h.pairwise_split _ (first_basis_vector_compatible X 2)) (h.pairwise_split _ (first_basis_dual_compatible X 2))
  rw [specialized_line_first_basis_eq]; change -(_ + _) ≤ 0; rw [hk.2.2, neg_zero]
omit [Infinite K] [Algebra (ZMod p) K] in
theorem entropyProfile_nonneg : 0 ≤ η := dist_nonneg.trans h.tendsto_of_approximation
theorem pairCompatibility (i : ℕ) (hi : i ≤ 2) :
    integratedDegreeDefect (X.f i) (X.h i) (specializedLineFiltration X j c (e p 0)) ≤ 2 * η * radialNorm X.vectorLineSection := by
  interval_cases i
  · exact h.specialized_line_pairing_defect_le
  · exact h.pairing_defect_second_eq_first.le.trans h.specialized_line_pairing_defect_le
  · exact h.pairing_defect_third_nonpos.trans (mul_nonneg (mul_nonneg zero_le_two h.entropyProfile_nonneg) (radial_norm_nonneg _))
/-- The error in the sum of the first two basis pairings is bounded by twice the approximation tolerance times the line section norm. -/
theorem abs_basis_pairing_sum_sub_le :
    |conePairing (specializedLineFiltration X j c (e p 0)) (X.f 0) + conePairing (specializedLineFiltration X j c (e p 0)) (X.f 1) -
      (p + 1) * radialNorm (X.f 0) ^ 2| ≤ 2 * η * radialNorm X.vectorLineSection := by
  have d₀ := h.specialized_line_pairing_defect_le
  unfold integratedDegreeDefect at d₀
  have hle := X.opposite_pairs.pairing_opposite_add_nonpos (specializedLineFiltration X j c (e p 0))
  rw [h.specialized_line_inner_second_eq_add, abs_le]; constructor <;> linarith
end HasApproximateProjectivePair
open CompletedFamilyFiltration in
theorem line_support_pairing_eq_at_zero (Y : ProjectiveDigitRealization a) s :
    asymptoticJetPairing (primePointEmbedding p s) (Y.F (projectiveDigitVector s)) (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) =
      asymptoticJetPairing (0 : K) (Y.f 0) (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) := by
  classical
  obtain ⟨g, γ, hγ, hLineActionTransport⟩ := exists_renaming_weightedCopies_move (a := a) s
  have hY := hLineActionTransport Y ((0 : ZMod p) : OnePoint (ZMod p))
  rw [standard_line_zero_eq_basis, hγ] at hY
  have hSupportHomIdentity : (primeFieldFiltrationSupport fun t ↦ X.F (projectiveDigitVector t)).hom (a.hom g) (a.subspaceRank g Unit) =
      (primeFieldFiltrationSupport fun t ↦ X.F (projectiveDigitVector t)).changeProjectiveCoordinates (γ.map (algebraMap (ZMod p) K)) := by
    rw [← prime_field_support_hom, ← prime_field_support_gl]
    exact congrArg primeFieldFiltrationSupport (funext fun t ↦ hLineActionTransport X t)
  rw [← hY, SubspaceSystemAction.actOnFiltration2, ← hγ, prime_field_point_map_gl_smul, ← (gl_action_filtration_invariants _
    (primeFieldFiltrationSupport fun t ↦ X.F (projectiveDigitVector t)) _ _ _).2.2, ← hSupportHomIdentity, slope_pairing_map_eq, prime_point_zero]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem dist_line_vectors_eq_box_norm {Y : ProjectiveDigitRealization a} (hY : X.IsParallelToDigitBasis 0 (Y.f 0)) s :
    dist (X.F (projectiveDigitVector s)) (Y.F (projectiveDigitVector s)) = radialNorm (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, γ, hγ, hLineActionTransport⟩ := exists_renaming_weightedCopies_move (a := a) s
  rw [← hγ, ← hLineActionTransport, ← hLineActionTransport, standard_line_zero_eq_basis, SubspaceSystemAction.actOnFiltration2, SubspaceSystemAction.actOnFiltration2, (isometry_rank_hom_filtration_map _ _).dist_eq]
  have e := FlatLocus.dist_box_le_sum_dist ((cone_box_comm _ _).trans X.opposite_pairs) (FlatLocus.symm ((X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 hY))
    (mem_flat_locus_of_box_eq_zero X.opposite_pairs).symm
  rw [show X.f 0 ⊞₂ X.h 0 = 0 from X.opposite_pairs] at e
  rw [dist_comm, ← e]; rfl
open CompletedFamilyFiltration in
variable {X j c} in
/-- Bounds the energy of the comparison object by the reference energy, a first-order pairing term, and the stated quadratic error. -/
theorem HasApproximateProjectivePair.quadraticEnergyBound {η : ℝ} (h : HasApproximateProjectivePair X j c η) {Y : ProjectiveDigitRealization a} (hY : X.IsParallelToDigitBasis 0 (Y.f 0)) :
    Y.thetaSeries ≤ X.thetaSeries + 2 * (p + 1) * conePairing (specializedLineFiltration X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * radialNorm X.vectorLineSection := by
  have env := ((prime_field_support_is_objective_support fun s ↦ X.F (projectiveDigitVector s)).objective_support_variation_bound (prime_field_support_is_objective_support fun s ↦ Y.F (projectiveDigitVector s))).2
  simp only [divisorDegree, sum_prime_field_image_eq, extend_prime_field_tests_apply, line_support_pairing_eq_at_zero, dist_line_vectors_eq_box_norm X hY, sum_const_prime_field_projective_line, norm_prime_field_support_eq_section,
    ← norm_vector_line_eq_section_norm] at env
  have g₁ := pairing_sub_le_cell_specialization (ξ := primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) (j := j)
    (s := (0 : K)) (c := c) (Y.f 0)
  rw [cell_retract_compatible_eq_self c (h.pairwise_split _ hY), ← specialized_line_first_basis_eq, cone_pairing_comm] at g₁
  have g₂ := (slope_pairing_sub_le_dist_mul_norm (primeFieldFiltrationSupport fun s ↦ X.F (projectiveDigitVector s)) (0 : K)
    (((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z) (X.f 0)).trans (mul_le_mul_of_nonneg_right h.tendsto_of_approximation (radial_norm_nonneg _))
  rw [norm_prime_field_support_eq_section, ← norm_vector_line_eq_section_norm] at g₂
  have g₃ := (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist (specializedLineFiltration X j c (e p 0))
    (Y.f 0 ⊞₂ ((IsAdmissibleReindexing.frobeniusAction K p).Q j)⁻¹ • c.z') (Y.f 0 ⊞₂ X.h 0)).trans
    (mul_le_mul_of_nonneg_left ((dist_box_le_sum_dist _ _ _ _).trans (by simpa using h.opposite_approx_dist_le))
      (radial_norm_nonneg _)))
  rw [norm_specialized_line_eq_vector_line] at g₃
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  change radialNorm Y.vectorLineSection ^ 2 ≤ radialNorm X.vectorLineSection ^ 2 + _ + _ + _
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add g₁ g₂) g₃) hp]
end ProjectivePlaneEnergy
end Shukta.DigitFiltrations
end
end
@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open Finset in
theorem sum_triangular_range_eq_weighted (a : ℕ → ℝ) q :
    ∑ d ∈ range q, ∑ j ∈ range (d + 1), a j = ∑ j ∈ range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j ↦ by push_cast; ring
    simp_rw [sum_range_succ (fun d ↦ ∑ j ∈ range (d + 1), a j), ih, e, sum_add_distrib,
      sum_range_succ (fun j ↦ ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem sum_range_cast_eq_mul_sub_div_two s : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem integral_step_eq_top_of_le {x : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

open Finset in
theorem sum_step_deficit_eq_total {x : M.F} {c} (h : IsBoundedIntegralFiltration x c) :
    ∑ j ∈ range (2 * c), (M.totalValuation - subspaceRank (x.step (c - j))) = totalRankDeficit x c := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← h.degree_realization_endpoint_identity]
  delta totalRankDeficit; push_cast; ring

open Finset in
/-- The weighted sum of step rank deficits over the integral range equals the first rank deficit moment. -/
theorem sum_weighted_step_deficit_eq {x : M.F} {c} (h : IsBoundedIntegralFiltration x c) :
    ∑ j ∈ range (2 * c), (j : ℝ) * (M.totalValuation - subspaceRank (x.step (c - j))) = weightedRankDeficit x c := by
  have h2 := h.radial_norm_sq_eq_weighted_rank_sum
  have h4 : ∑ i ∈ range (2 * c), (2 * (c - i : ℝ) - 1) * subspaceRank (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ range (2 * c), subspaceRank (x.step (c - i)) -
        2 * ∑ i ∈ range (2 * c), (i : ℝ) * subspaceRank (x.step (c - i)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h4] at h2
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_range_cast_eq_mul_sub_div_two]
  delta weightedRankDeficit; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.degree_realization_endpoint_identity

open Finset in
/-- The triangular sum of step deficits is the cutoff length times the total rank deficit minus its first moment. -/
theorem sum_step_deficit_triangle_eq {x : M.F} {c} (h : IsBoundedIntegralFiltration x c) {q} (hq : 2 * c ≤ q) :
    ∑ d ∈ range q, ∑ j ∈ range (d + 1), (M.totalValuation - subspaceRank (x.step (c - j))) =
      q * totalRankDeficit x c - weightedRankDeficit x c := by
  have hz : ∀ j ∈ Ico (2 * c) q, ((q : ℝ) - j) * (M.totalValuation - subspaceRank (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    rw [integral_step_eq_top_of_le h (by linarith)]
    simp only [RankedSubspaceSystem.totalValuation, sub_self, mul_zero]
  rw [sum_triangular_range_eq_weighted, ← sum_range_add_sum_Ico _ hq, sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, sum_step_deficit_eq_total h, sum_weighted_step_deficit_eq h]

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {n : ℕ}

/-- Multivariate polynomials over the field in three indexed variables. -/
abbrev TernaryPolynomial K [Field K] : Type := MvPolynomial (Fin 3) K
def windowLogLinearForm (l : Fin 3 → K) : TernaryPolynomial K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
/-- Multiplies the linear forms specified by the matrix rows, each raised to its given exponent. -/
def productRowPowers (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) := ∏ r, windowLogLinearForm (g r) ^ m r
/-- The coordinate monomial with the specified exponent vector. -/
def coordinateMonomial K [Field K] (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, MvPolynomial.X r ^ m r
/-- Collects the coefficients at the selected total degree of an indexed family of ternary polynomials. -/
def homogeneousCoefficientMatrix {ι : Type} (f : ι → TernaryPolynomial K) n : Matrix (TernaryDegreeIndices n) ι K := fun m j ↦
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem ternary_sym_power_eq_coeff_matrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : ternarySymPowerMatrix g n = homogeneousCoefficientMatrix (fun m : TernaryDegreeIndices n ↦ productRowPowers g m.1) n := rfl

theorem ternary_exponent_sum_eq_degree (m : TernaryDegreeIndices n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem coordinate_monomial_eq_monomial_one (m : Fin 3 → ℕ) : coordinateMonomial K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [coordinateMonomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem linear_form_isHomogeneous_one (l : Fin 3 → K) : (windowLogLinearForm l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem linear_form_pow_isHomogeneous (l : Fin 3 → K) (j : ℕ) : (windowLogLinearForm l ^ j).IsHomogeneous j := by simpa using (linear_form_isHomogeneous_one l).pow j

theorem row_power_product_isHomogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : TernaryDegreeIndices n) : (productRowPowers g m.1).IsHomogeneous n := by
  simpa [productRowPowers, Fin.sum_univ_three, ternary_exponent_sum_eq_degree m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r ↦ m.1 r) fun r _ ↦ linear_form_pow_isHomogeneous (g r) (m.1 r)

/-- Converts a finitely supported exponent vector of the required degree into a ternary degree index. -/
private def ternaryDegreeIndexOfFinsupp (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : TernaryDegreeIndices n :=
  ⟨fun i ↦ d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩⟩

/-- A homogeneous ternary polynomial is the sum of its coefficients times the corresponding monomials of its degree. -/
theorem homogeneous_eq_sum_coordinate_monomials {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    F = ∑ m : TernaryDegreeIndices n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • coordinateMonomial K m.1 := by
  ext d
  simp only [coordinate_monomial_eq_monomial_one, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (ternaryDegreeIndexOfFinsupp d hd) fun m hm ↦
      ite_eq_right fun h ↦ hm (Subtype.ext (funext fun i ↦ by simp [ternaryDegreeIndexOfFinsupp, ← h]))]
    simp [ternaryDegreeIndexOfFinsupp]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)


theorem aeval_coordinate_monomial {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (coordinateMonomial K m) = ∏ r, f r ^ m r := by simp [coordinateMonomial, map_prod, _root_.map_pow]

open Finset in
theorem aeval_linear_form_eq_vecMul (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r ↦ windowLogLinearForm (γ r)) (windowLogLinearForm l) = windowLogLinearForm (Matrix.vecMul l γ) := by
  simp [windowLogLinearForm, Matrix.vecMul, dotProduct, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

private theorem aeval_product_row_powers (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r ↦ windowLogLinearForm (γ r)) (productRowPowers g a) = productRowPowers (g * γ) a := by
  simp only [productRowPowers, map_prod, _root_.map_pow, aeval_linear_form_eq_vecMul]; rfl

/-- The homogeneous substitution matrix reverses the order of multiplication of coordinate matrices. -/
theorem ternary_sym_power_mul (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : ternarySymPowerMatrix (g * γ) n = ternarySymPowerMatrix γ n * ternarySymPowerMatrix g n := by
  ext m m'
  rw [Matrix.mul_apply, ternary_sym_power_eq_coeff_matrix, homogeneousCoefficientMatrix, ← aeval_product_row_powers, homogeneous_eq_sum_coordinate_monomials (row_power_product_isHomogeneous g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, aeval_coordinate_monomial, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem ternary_sym_power_one (n : ℕ) : ternarySymPowerMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [ternary_sym_power_eq_coeff_matrix, homogeneousCoefficientMatrix, show productRowPowers 1 m'.1 = coordinateMonomial K m'.1 by simp [productRowPowers, coordinateMonomial, windowLogLinearForm, Matrix.one_apply],
    coordinate_monomial_eq_monomial_one, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem comap_ternary_sym_power_bot {g} (hg : g.det ≠ 0) n :
    pullbackTensorValuation (ternarySymPowerMatrix g n) (⊥ : M.Sub (TernaryDegreeIndices n)) = ⊥ := by
  refine le_antisymm (fun y hy ↦ ?_) bot_le
  have h : generated_subspace_action M.W (ternarySymPowerMatrix g⁻¹ n) (generated_subspace_action M.W (ternarySymPowerMatrix g n) y) = y := by
    rw [generated_action_apply_apply_eq_mul, ← ternary_sym_power_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), ternary_sym_power_one, generated_subspace_action_one]; rfl
  simpa [show generated_subspace_action M.W (ternarySymPowerMatrix g n) y = 0 from hy] using h.symm

open Finset in
theorem sum_ternary_indices_eq_triangle (f : ℕ → ℝ) n :
    ∑ m : TernaryDegreeIndices n, f (m.1 0) = ∑ d ∈ range (n + 1), ∑ j ∈ range (d + 1), f j := by
  rw [sum_sigma']
  refine sum_bij' (fun m _ ↦ ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx ↦ ⟨![x.2, x.1 - x.2, n - x.1], mem_piAntidiag.2 ⟨?_, fun _ _ ↦ mem_univ _⟩⟩)
    (fun m _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun m _ ↦ ?_) (fun x hx ↦ ?_) fun _ _ ↦ rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := ternary_exponent_sum_eq_degree m
    simp
    omega
  · have := ternary_exponent_sum_eq_degree m
    refine Subtype.ext (funext fun k ↦ ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_ternary_degree_indices (n : ℕ) : (Fintype.card (TernaryDegreeIndices n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sum_ternary_indices_eq_triangle (fun _ ↦ (1 : ℝ)) n

open Finset in
/-- The codimension of the ternary filtered subspace is its total rank deficit times the degree plus one, minus the weighted deficit. -/
theorem codim_ternary_filtered_subspace {g} (hg : g.det ≠ 0) {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R)
    (hn : 2 * R ≤ n + 1) :
    subspaceRank (⊤ : M.Sub (TernaryDegreeIndices n)) - subspaceRank (ternaryFilteredSubspace g z R n) = (n + 1) * totalRankDeficit z R - weightedRankDeficit z R := by
  rw [show ternaryFilteredSubspace g z R n = (coordinateProduct fun m : TernaryDegreeIndices n ↦ z.step (R - m.1 0)).map (ternarySymPowerMatrix g n) from rfl,
    GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (comap_ternary_sym_power_bot hg n), rank_coordinate_product_eq_sum, rank_top_eq_card_mul_system_rank, ← card_univ,
    ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib,
    sum_ternary_indices_eq_triangle (fun j ↦ M.totalValuation - subspaceRank (z.step (R - j))) n]
  exact_mod_cast sum_step_deficit_triangle_eq hz (q := n + 1) hn

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- Subtracts the rank of a subspace from the rank of the full indexed space. -/
def subspaceCodimension (A : M.Sub ι) := subspaceRank (⊤ : M.Sub ι) - subspaceRank A

theorem subspace_codimension_antitone {A B : M.Sub ι} (h : A ≤ B) : subspaceCodimension B ≤ subspaceCodimension A :=
  sub_le_sub_left (strictMono_subspace_rank.monotone h) _

theorem codim_comap_eq_map_top_defect (t : Matrix κ ι K) B :
    subspaceCodimension (M := M) (B.pullbackTensorValuation t) = subspaceCodimension B - subspaceCodimension (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [rel_toReal_eq_lattice_rel, rel_toReal_eq_lattice_rel] at h
  simp only [ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [subspaceCodimension]
  linarith

private theorem codim_map_le_of_map_top (J : Matrix κ' κ K) (exists_output_row_eq_input : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    subspaceCodimension (C.map J) ≤ subspaceCodimension C := by
  have h1 := rank_eq_matrix_image_add_kernel J (⊤ : M.Sub κ)
  have h2 := rank_eq_matrix_image_add_kernel J C
  have h3 := strictMono_subspace_rank.monotone (inf_le_inf_right (pullbackTensorValuation J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [exists_output_row_eq_input] at h1
  simp only [subspaceCodimension]
  linarith

/-- A surjective block projection with the stated image inclusions bounds the target codimension defect by the source defect. -/
theorem codim_defect_le_of_projection {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (exists_output_row_eq_input : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    subspaceCodimension B' - subspaceCodimension (M := M) (B'.pullbackTensorValuation t') ≤ subspaceCodimension B - subspaceCodimension (M := M) (B.pullbackTensorValuation t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [subspace_map_sup]
    exact sup_le_sup ht hB
  have := (subspace_codimension_antitone hC).trans (codim_map_le_of_map_top J exists_output_row_eq_input _)
  rw [codim_comap_eq_map_top_defect t B, codim_comap_eq_map_top_defect t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

open GradedMatrixCalculus in
/-- A direct sum over a bijective block indexing has codimension equal to the sum of the block codimensions. -/
theorem codim_block_direct_sum_eq_sum (hf : Function.Bijective fun p : Σ j, τ j ↦ f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    subspaceCodimension (blockSubspaceProduct f A) = ∑ j, subspaceCodimension (A j) := by
  have htop : blockSubspaceProduct f (fun j ↦ (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [blockSubspaceProduct, subspace_pullback_top, iInf_top]
  have h := rank_block_product_eq_sum hf fun j ↦ (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [subspaceCodimension, Finset.sum_sub_distrib, h, rank_block_product_eq_sum hf A]

open Finset in
theorem codim_iInf_le_sum (A : J → M.Sub ι) : subspaceCodimension (M := M) (indexedSubspaceProduct A) = ∑ j, subspaceCodimension (A j) := by
  simp only [subspaceCodimension, subspace_rank_product_eq_sum, sum_sub_distrib, rank_top_eq_card_mul_system_rank, Fintype.card_prod, sum_const,
    card_univ, nsmul_eq_mul]
  push_cast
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
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    of fun p q ↦ if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      generated_subspace_action M.W J' z ((s, v), x) = generated_subspace_action M.W (J x) (fun i ↦ z (i, ℓ x v)) s := by
    intro z s v x
    simp only [generated_subspace_action_apply, J', of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, sum_ite_eq',
      mem_univ, ite_true]
  have hMatrixRightInverse : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', mul_apply, of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
    rw [← mul_apply, hS, one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have exists_output_row_eq_input : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (subspace_le_iff_coe_le.2 fun y _ ↦ ⟨generated_subspace_action M.W S' y, trivial, by rw [generated_action_apply_apply_eq_mul, hMatrixRightInverse, generated_subspace_action_one_apply]⟩)
  have ht : map J' (map (reindexMatrix K Prod.fst) (⊤ : M.Sub ι)) ≤ map (reindexMatrix K fun q : (τ × V) × X ↦ (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p ↦ generated_subspace_action M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ ↦ ?_⟩
    simp only [reindex_matrix_action_apply, hJ', Function.comp_apply]
  have hB' : (indexedSubspaceProduct E).map J' ≤ indexedSubspaceProduct fun x ↦ indexedSubspaceProduct (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_indexed_subspace_product.2 fun x ↦ mem_indexed_subspace_product.2 fun v ↦ ?_
    have := subspace_le_iff_coe_le.1 (hB x v) ⟨_, mem_indexed_subspace_product.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (indexedSubspaceProduct E).pullbackTensorValuation (reindexMatrix K Prod.fst) = ⨅ l, E l := ext fun z ↦ by
    simp only [mem_pullback_reindex_matrix, mem_indexed_subspace_product, GradedMatrixCalculus.mem_iInf_subspace_iff, Function.comp_apply]
  have h2 : (indexedSubspaceProduct fun x ↦ indexedSubspaceProduct (B x)).pullbackTensorValuation (reindexMatrix K fun q : (τ × V) × X ↦ (q.1.1, q.2)) =
      indexedSubspaceProduct fun x ↦ ⨅ v, B x v := ext fun z ↦ by
    simp only [mem_pullback_reindex_matrix, mem_indexed_subspace_product, GradedMatrixCalculus.mem_iInf_subspace_iff, Function.comp_apply]
  have key := codim_defect_le_of_projection exists_output_row_eq_input ht hB'
  rw [h1, h2] at key
  simp only [codim_iInf_le_sum] at key
  rw [sum_sub_distrib]
  linarith

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {n : ℕ}

def jetFiber (H : Matrix (Fin 3) (Fin 3) K) : TernaryPolynomial K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r ↦ C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

open Matrix in
theorem jet_substitution_linear_form (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : jetFiber H (windowLogLinearForm l) =
    C (C (vecMul l H 2)) + X * C (C (vecMul l H 0) * X + C (vecMul l H 1)) := by
  simp only [jetFiber, windowLogLinearForm, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem coeff_natDegree_mul_le_of_each_le {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) d : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx ↦ natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem jet_coeff_natDegree_le (H : Matrix (Fin 3) (Fin 3) K) (F : TernaryPolynomial K) (d : ℕ) :
    ((jetFiber H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [jetFiber, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine coeff_natDegree_mul_le_of_each_le hp (fun e ↦ ?_) d
    rcases e with _ | _ | e <;> simp [jetFiber]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- Indexes coefficients by an outer degree below the cutoff and an inner exponent at most that degree. -/
abbrev TriangularJetIndices q := Σ d : Fin q, Fin (d + 1)
/-- Extracts triangular jet coefficients from each polynomial after substitution by the specified coordinate chart. -/
def triangularJetCoeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) q (f : ι → TernaryPolynomial K) : Matrix (TriangularJetIndices q) ι K := fun a j ↦
  ((jetFiber H (f j)).coeff a.1).coeff a.2
/-- The triangular jet coefficient matrix of the monomial basis of a fixed homogeneous degree. -/
def homogeneousJetMatrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (TriangularJetIndices q) (TernaryDegreeIndices n) K := triangularJetCoeffMatrix H q fun m ↦ coordinateMonomial K m.1

/-- Multiplying the homogeneous coefficient matrix by the jet matrix gives the jet coefficients of the polynomial family. -/
theorem homogeneous_jet_mul_coeff_matrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → TernaryPolynomial K}
    (hf : ∀ j, (f j).IsHomogeneous n) : homogeneousJetMatrix H q n * homogeneousCoefficientMatrix f n = triangularJetCoeffMatrix H q f := by
  ext a j
  conv_rhs => rw [triangularJetCoeffMatrix, homogeneous_eq_sum_coordinate_monomials (hf j)]
  simp only [Matrix.mul_apply, homogeneousJetMatrix, triangularJetCoeffMatrix, homogeneousCoefficientMatrix, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

def gradedChainComparison q (A : ∀ e, M.Sub (Fin e)) : M.Sub (TriangularJetIndices q) :=
  GradedMatrixCalculus.blockSubspaceProduct (fun (d : Fin q) (i : Fin (d + 1)) ↦ (⟨d, i⟩ : TriangularJetIndices q)) fun d ↦ A (d + 1)

theorem mem_jet_block_product_iff {q} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (gradedChainComparison q A).1 ↔ ∀ d : Fin q, (fun i ↦ x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  GradedMatrixCalculus.mem_block_subspace_product_iff _

theorem codim_jet_block_product_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    subspaceCodimension (gradedChainComparison q A) = ∑ d ∈ Finset.range q, subspaceCodimension (A (d + 1)) := by
  rw [gradedChainComparison, codim_block_direct_sum_eq_sum (f := fun (d : Fin q) (i : Fin (d + 1)) ↦ (⟨d, i⟩ : TriangularJetIndices q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d ↦ subspaceCodimension (A (d + 1))) q

theorem iInf_jet_block_product {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, gradedChainComparison q (A v) = gradedChainComparison q fun e ↦ ⨅ v, A v e := by
  simp only [gradedChainComparison, GradedMatrixCalculus.blockSubspaceProduct, matrix_comap_iInf]; exact iInf_comm

/-- When the transformed linear form has zero constant coordinate, the jet coefficient factors by the prescribed power with the stated degree bound. -/
theorem jet_coeff_eq_linear_pow_mul {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) j F d :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (jetFiber H (windowLogLinearForm l ^ j * F)).coeff d = rowLinearPolynomial g 0 ^ j * f := by
  have hWeightedIntegrandEstimate : jetFiber H (windowLogLinearForm l) = X * C (C c * rowLinearPolynomial g 0) := by
    rw [jet_substitution_linear_form, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, hWeightedIntegrandEstimate, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hActiveInequality
  · refine ⟨C (c ^ j) * (jetFiber H F).coeff (d - j), HasMatrixSplitGain.degree_lt_of_natDegree_lt ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := jet_coeff_natDegree_le H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

open HasMatrixSplitGain in
/-- The jet image of the ternary filtered subspace lies in the product of binary filtered blocks under the stated row relation. -/
theorem map_filtered_subspace_le_jet_blocks {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (ternaryFilteredSubspace g z R n).map (homogeneousJetMatrix H q n) ≤ gradedChainComparison q (coordinateProductFamily g' fun j ↦ z.step (R - j)) := by
  rw [ternaryFilteredSubspace, subspace_map_map_eq_mul, ternary_sym_power_eq_coeff_matrix, homogeneous_jet_mul_coeff_matrix H q fun m ↦ row_power_product_isHomogeneous g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (mem_coordinate_product_iff _ x).1 hx
  have hsum : generated_subspace_action M.W (triangularJetCoeffMatrix H q fun m : TernaryDegreeIndices n ↦ productRowPowers g m.1) x =
      ∑ m, fun a ↦ triangularJetCoeffMatrix H q (fun m : TernaryDegreeIndices n ↦ productRowPowers g m.1) a m • x m := by
    funext a; rw [generated_subspace_action_apply, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ ↦ mem_jet_block_product_iff.2 fun d ↦ ?_
  obtain ⟨f, hf, hcoeff⟩ := jet_coeff_eq_linear_pow_mul hl (m.1 0) (windowLogLinearForm (g 1) ^ m.1 1 * windowLogLinearForm (g 2) ^ m.1 2) d
  have statusFlagWeight : (fun i : Fin (d + 1) ↦ triangularJetCoeffMatrix H q (fun m : TernaryDegreeIndices n ↦ productRowPowers g m.1) ⟨d, i⟩ m • x m) =
      coeffVectorOfScalarMultiples ((d : ℕ) + 1) (rowLinearPolynomial g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [triangularJetCoeffMatrix, coeffVectorOfScalarMultiples, productRowPowers, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [statusFlagWeight]
  refine row_pow_mul_coeff_vector_mem hg' _ (fun r hr ↦ subspace_le_iff_coe_le.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K]

open Matrix in
/-- For an invertible chart, its inverse rows substitute to the two coordinate monomials and the constant one. -/
theorem jet_substitution_inverse_rows {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    jetFiber H (windowLogLinearForm (H⁻¹ 0)) = X * C X ∧ jetFiber H (windowLogLinearForm (H⁻¹ 1)) = X ∧ jetFiber H (windowLogLinearForm (H⁻¹ 2)) = 1 := by
  have e : ∀ r, vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r ↦ by
    rw [← mul_apply_eq_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hH)]
  refine ⟨?_, ?_, ?_⟩ <;> simp [jet_substitution_linear_form, e]

theorem dvd_mul_sub_one_of_dvd_sub_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  convert dvd_add (hb.mul_left a) ha using 1
  ring

private theorem coeff_eq_of_X_pow_dvd_sub {A : Type} [CommRing A] {G G' : A[X]} {q e : ℕ}
    (h : X ^ q ∣ G - G') (he : e < q) : G.coeff e = G'.coeff e := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h e he

open Matrix in
/-- For two charts separated by a linear form, a homogeneous polynomial has unit truncated jet in the first and zero constant jet in the second. -/
theorem exists_pairwise_jet_separator {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : vecMul l H 2 = 1) (h₀ : vecMul l H' 2 = 0) q :
    ∃ u : TernaryPolynomial K, u.IsHomogeneous q ∧ X ^ q ∣ jetFiber H u - 1 ∧ X ∣ jetFiber H' u := by
  set m := windowLogLinearForm (H⁻¹ 2)
  refine ⟨m ^ q - (m - windowLogLinearForm l) ^ q, ?_, ?_, ?_⟩
  · convert ((linear_form_isHomogeneous_one _).pow q).sub (((linear_form_isHomogeneous_one _).sub (linear_form_isHomogeneous_one _)).pow q) using 1
    simp
  · rw [map_sub, _root_.map_pow, _root_.map_pow, map_sub, (jet_substitution_inverse_rows hH).2.2, jet_substitution_linear_form, h₁]
    refine ⟨-(-C (C (vecMul l H 0) * X + C (vecMul l H 1))) ^ q, ?_⟩
    simp only [_root_.map_one]
    ring
  · refine dvd_trans ?_ (map_dvd (jetFiber H') (sub_dvd_pow_sub_pow m (m - windowLogLinearForm l) q))
    simp [jet_substitution_linear_form, h₀]

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (pairwise_distinct_directions : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH pairwise_distinct_directions

open Finset in
/-- There exists a homogeneous polynomial whose truncated jet equals one at the selected chart and zero at the other charts. -/
theorem exists_homogeneous_jet_separator (q : ℕ) (x : P) : ∃ u : TernaryPolynomial K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ jetFiber (H y) u - if y = x then 1 else 0 := by
  have pair :=
    fun y hy ↦ (pairwise_distinct_directions x y (Ne.symm hy)).elim fun _ h ↦ exists_pairwise_jet_separator (hH x) h.1 h.2 q
  choose! w hw using pair
  refine ⟨∏ y ∈ univ.erase x, w y ^ q, ?_, fun z ↦ ?_⟩
  · simpa [card_erase_of_mem, card_univ] using
      MvPolynomial.IsHomogeneous.prod (univ.erase x) (fun y ↦ w y ^ q)
        (fun _ ↦ q * q) fun y hy ↦ (hw y (ne_of_mem_erase hy)).1.pow q
  rw [map_prod]
  split_ifs with hz
  · subst hz
    refine prod_induction _ (fun a ↦ X ^ q ∣ a - 1) (fun _ _ ↦ dvd_mul_sub_one_of_dvd_sub_one) (by simp) fun y hy ↦ ?_
    rw [_root_.map_pow]
    exact dvd_trans (hw y (ne_of_mem_erase hy)).2.1 (by simpa using sub_dvd_pow_sub_pow _ (1 : K[X][X]) q)
  · rw [sub_zero, ← mul_prod_erase _ _ (mem_erase.2 ⟨hz, mem_univ z⟩), _root_.map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hw z hz).2.2 q) _

/-- At sufficiently high homogeneous degree, the chart jet maps admit right inverses that vanish under all other chart jet maps. -/
theorem exists_orthogonal_jet_sections (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (TernaryDegreeIndices n) (TriangularJetIndices q) K, ∀ x y, homogeneousJetMatrix (H x) q n * S y = if x = y then 1 else 0 := by
  choose u hu hSeparatorCondition using exists_homogeneous_jet_separator hH pairwise_distinct_directions q
  generalize (Fintype.card P - 1) * (q * q) = D at hn hu
  let F : P → TriangularJetIndices q → TernaryPolynomial K := fun y a ↦
    u y * windowLogLinearForm ((H y)⁻¹ 0) ^ (a.2 : ℕ) * windowLogLinearForm ((H y)⁻¹ 1) ^ ((a.1 : ℕ) - a.2) * windowLogLinearForm ((H y)⁻¹ 2) ^ (n - D - a.1)
  have hF : ∀ y a, (F y a).IsHomogeneous n := fun y a ↦ by
    convert (((hu y).mul ((linear_form_isHomogeneous_one _).pow _)).mul ((linear_form_isHomogeneous_one _).pow _)).mul
      ((linear_form_isHomogeneous_one _).pow _) using 1
    omega
  refine ⟨fun y ↦ homogeneousCoefficientMatrix (F y) n, fun x y ↦ ?_⟩
  rw [homogeneous_jet_mul_coeff_matrix _ _ (hF y)]
  ext a b
  simp only [triangularJetCoeffMatrix]
  rw [coeff_eq_of_X_pow_dvd_sub (G' := if x = y then C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) else 0) ?_ a.1.2]
  · split_ifs with hxy
    · rw [coeff_C_mul_X_pow, Matrix.one_apply]
      obtain ⟨d, i⟩ := a
      obtain ⟨d', i'⟩ := b
      rcases eq_or_ne d d' with rfl | hd
      · simp [coeff_X_pow, Fin.ext_iff]
      · simp [hd, Fin.val_inj]
    · simp
  split_ifs with hxy
  · subst hxy
    obtain ⟨h0, h1, h2⟩ := jet_substitution_inverse_rows (hH x)
    have hb : (b.2 : ℕ) ≤ b.1 := by omega
    have hp : (X * C X : K[X][X]) ^ (b.2 : ℕ) * X ^ ((b.1 : ℕ) - b.2) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      rw [mul_pow, C_pow, mul_comm (X ^ (b.2 : ℕ) : K[X][X]), mul_assoc, ← pow_add, Nat.add_sub_cancel' hb]
    simp only [F, map_mul, _root_.map_pow, h0, h1, h2, one_pow, mul_one, mul_assoc, hp, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (by simpa using hSeparatorCondition x x) _
  · simp only [sub_zero, F, map_mul, _root_.map_pow]
    apply_rules [dvd_mul_of_dvd_left]
    simpa [hxy] using hSeparatorCondition y x

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The triangular block product of the binary subspaces obtained from the filtration steps in the chosen coordinates. -/
abbrev binaryFilteredJetBlocks (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (TriangularJetIndices q) :=
  gradedChainComparison q (HasMatrixSplitGain.coordinateProductFamily g fun j ↦ z.step (R - j))

open Finset in
theorem codim_eq_sum_coordinate_rank_deficit {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : subspaceRank A = ∑ j ∈ range e, a j) :
    subspaceCodimension A = ∑ j ∈ range e, (M.totalValuation - a j) := by
  rw [subspaceCodimension, h, rank_top_eq_card_mul_system_rank, Fintype.card_fin, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]

/-- The binary jet block codimension is the cutoff times the total rank deficit minus the weighted deficit. -/
theorem codim_binary_jet_blocks_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R) {q}
    (hq : 2 * R ≤ q) : subspaceCodimension (binaryFilteredJetBlocks g z R q) = q * totalRankDeficit z R - weightedRankDeficit z R := by
  refine (codim_jet_block_product_eq_sum _ _).trans ((Finset.sum_congr rfl fun d _ ↦ codim_eq_sum_coordinate_rank_deficit ?_).trans (sum_step_deficit_triangle_eq hz hq))
  rw [HasMatrixSplitGain.coordinateProductFamily, GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (GradedMatrixCalculus.pullback_bot_of_det_ne (homogeneous_substitution_det_ne_zero hg _)), rank_coordinate_product_eq_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ subspaceRank (z.step (R - j)))]

variable [Infinite K]

open Finset in
/-- The intersection deficit of the binary jet blocks equals the weighted deficit of the assembled evaluation minus the sum of the input weighted deficits. -/
theorem jet_intersection_defect_eq_weighted {k : ℕ} (D : DivisorFiltrationData M k) {s} (hs : s ≠ 0) {q} (hq : 2 * D.totalWindowRadius ≤ q) :
    ∑ v, subspaceCodimension (binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) - subspaceCodimension (⨅ v, binaryFilteredJetBlocks (D.g v) (D.z v) (D.R v) q) =
      weightedRankDeficit (D.divisorFiltration.evaluationFiber s) D.totalWindowRadius - ∑ v, weightedRankDeficit (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (single_le_sum (by simp) (mem_univ v))).trans hq
  rw [sum_congr rfl fun v _ ↦ codim_binary_jet_blocks_eq (D.det v) (D.int v) (hR v), iInf_jet_block_product, codim_jet_block_product_eq_sum]
  simp only [show ∀ e, (⨅ v, HasMatrixSplitGain.coordinateProductFamily (D.g v) (fun j ↦ (D.z v).step (D.R v - j)) e) = D.divisorConstrainedLevel e from fun _ ↦ rfl]
  rw [sum_congr rfl fun d _ ↦ codim_eq_sum_coordinate_rank_deficit (D.generated_rank_eq_sum_fiber_step_ranks hs (d + 1)), sum_step_deficit_triangle_eq (D.convolution_fiber_has_integral_cutoff hs) hq]
  rw [show totalRankDeficit (D.divisorFiltration.evaluationFiber s) D.totalWindowRadius = ∑ v, totalRankDeficit (D.z v) (D.R v) by simp only [totalRankDeficit, D.generated_fiber_mean_eq_sum hs, DivisorFiltrationData.totalWindowRadius,
    Nat.cast_sum, sum_sub_distrib, sum_mul], sum_sub_distrib, mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_prime_field_line_for_jets : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

open Finset in
/-- The prime-field jet intersection deficit equals the weighted deficit of the section at infinity minus the sum of the input weighted deficits. -/
theorem prime_field_jet_defect_eq_weighted {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsBoundedIntegralFiltration (y t) R) {q}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, subspaceCodimension (binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (y t) R q) - subspaceCodimension (⨅ t, binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (y t) R q) =
      weightedRankDeficit (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, weightedRankDeficit (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(primeFieldProjectivePoints p K) := Equiv.ofBijective
    (fun t ↦ ⟨primePointEmbedding p t, mem_map_of_mem _ (mem_univ t)⟩)
    ⟨fun t t' h ↦ (primePointEmbedding p).injective (congrArg Subtype.val h), fun w ↦ by
      obtain ⟨t, -, ht⟩ := mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (primeFieldProjectivePoints p K).card ≃ OnePoint (ZMod p) := (primeFieldProjectivePoints p K).equivFin.symm.trans σ.symm
  have he v : ((primeFieldProjectivePoints p K).equivFin.symm v).1 = primePointEmbedding p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := nodeDivisorData (primeFieldProjectivePoints p K) (extendPrimeFieldTests p y) R with hD
  have hg v : D.g v = projectiveChartMatrix (primePointEmbedding p (e v)) := by simp only [D, nodeDivisorData, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, nodeDivisorData, he, extendPrimeFieldTests, Function.leftInverse_invFun (primePointEmbedding p).injective (e v), (hy (e v)).truncateToIntegralFiltration]
  have hR v : D.R v = R := rfl
  have hAggregateEquality : D.totalWindowRadius = (p + 1) * R := by
    change ∑ _ : Fin (primeFieldProjectivePoints p K).card, R = _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, primeFieldProjectivePoints, card_map, card_univ,
      card_prime_field_line_for_jets]
  have key := jet_intersection_defect_eq_weighted D (projective_coordinates_ne_zero (OnePoint.infty : OnePoint K)) (q := q) (by rw [hAggregateEquality]; exact hq)
  simp only [hg, hz, hR, hAggregateEquality] at key
  rw [roundedConv, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  · exact congrArg subspaceCodimension (e.iInf_comp (g := fun t ↦ binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (y t) R q)).symm
  · push_cast; ring

end TernaryFiltrationEstimates
namespace TernaryFiltrationEstimates
open MetricCone CompleteCAT0Space PolynomialFiltrations SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

/-- Indexes projective plane points by a distinguished point and pairs of a direction and a finite coordinate. -/
abbrev PlanePointIndex := Option (OnePoint (ZMod p) × ZMod p)
/-- Indexes projective plane lines by pencil directions and pairs of secant parameters. -/
abbrev PlaneLineIndex := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def shiftedLineRepresentative : PlaneLineIndex p → OnePoint (ZMod p) → PlanePointIndex p
  | .inl j, t => t.elim none fun a ↦ some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s ↦ some (s, x.1 + s * x.2)

theorem line_point_param_injective (x : PlaneLineIndex p) : Function.Injective (shiftedLineRepresentative x) := by
  intro t t' h
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [shiftedLineRepresentative]

private theorem sum_onePoint_eq_infty_add_sum {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

open Fintype in
/-- Summing over all line parameters counts each projective point exactly p plus one times. -/
theorem sum_incidence_eq_mul_point_sum (f : PlanePointIndex p → ℝ) : ∑ x, ∑ t, f (shiftedLineRepresentative x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b ↦
    sum_equiv (Equiv.addRight (s * b)) _ _ fun _ ↦ rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [sum_sum_type, sum_prod_type, sum_option, sum_onePoint_eq_infty_add_sum, shiftedLineRepresentative,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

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

theorem det_line_coordinate_matrix_ne_zero (x : PlaneLineIndex p) : (lineCoordinateMatrix K x).det ≠ 0 := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [lineCoordinateMatrix, Matrix.det_fin_three]

open Matrix in
/-- Expresses the transformed row of an incident point as a scalar multiple of its projective line parameter row with last coordinate zero. -/
theorem point_row_mul_line_matrix (x : PlaneLineIndex p) (t : OnePoint (ZMod p)) : ∃ c : K, vecMul (pointCoordinateMatrix K (shiftedLineRepresentative x t) 0) (lineCoordinateMatrix K x) =
    ![c * projectiveChartMatrix (primePointEmbedding p t) 0 0, c * projectiveChartMatrix (primePointEmbedding p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [shiftedLineRepresentative, pointCoordinateMatrix, planeIncidenceMatrix, lineCoordinateMatrix, projectiveChartMatrix, primePointEmbedding, vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [shiftedLineRepresentative, pointCoordinateMatrix, planeIncidenceMatrix, lineCoordinateMatrix, projectiveChartMatrix, primePointEmbedding, vecMul,
        dotProduct, Fin.sum_univ_three])

open Matrix Finset in
/-- A nonzero minor of two last columns yields a row that pairs to one with the first column and zero with the second. -/
theorem exists_vec_mul_of_minor_ne_zero {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, vecMul l H 2 = 1 ∧ vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      vecMul (fun k ↦ ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G ↦ by
    simp only [vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← sum_div,
      sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

/-- Distinct projective lines admit a row vector whose transformed last coordinates are one and zero, respectively. -/
theorem exists_vec_mul_separating_lines (x y : PlaneLineIndex p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (lineCoordinateMatrix K x) 2 = 1 ∧ Matrix.vecMul l (lineCoordinateMatrix K y) 2 = 0 := by
  apply exists_vec_mul_of_minor_ne_zero
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [lineCoordinateMatrix]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e ↦ h (by rw [e])
    exact ⟨1, 2, by simp [lineCoordinateMatrix, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [lineCoordinateMatrix]⟩, ⟨0, 2, by simp [lineCoordinateMatrix]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [lineCoordinateMatrix]⟩, ⟨0, 2, by simp [lineCoordinateMatrix]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e ↦ h (by rw [e])
      exact ⟨0, 2, by simp [lineCoordinateMatrix, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [lineCoordinateMatrix, inj.eq_iff, Ne.symm ha]⟩

open Finset Filter in
/-- Gives an eventual lower bound for the rank of the intersection of projective point constraints using the line evaluation moments. -/
theorem eventually_le_rank_bound [Infinite K] {z : PlanePointIndex p → M.F} {R : ℕ} (hz : ∀ l, IsBoundedIntegralFiltration (z l) R) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * ∑ l, totalRankDeficit (z l) R - p * ∑ l, weightedRankDeficit (z l) R +
      ∑ x, weightedRankDeficit (roundedConv (primeFieldProjectivePoints p K) (extendPrimeFieldTests p fun t ↦ z (shiftedLineRepresentative x t)) R OnePoint.infty) ((p + 1) * R) ≤
    subspaceRank (⨅ l, ternaryFilteredSubspace (pointCoordinateMatrix K l) (z l) R n : M.Sub (TernaryDegreeIndices n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [eventually_ge_atTop ((Fintype.card (PlaneLineIndex p) - 1) * (q * q) + q),
    eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := exists_orthogonal_jet_sections (H := lineCoordinateMatrix K) (fun x ↦ det_line_coordinate_matrix_ne_zero x) (fun x y h ↦ exists_vec_mul_separating_lines x y h) q hn
  have loc := sum_block_defects_le_total_defect (M := M) (fun l ↦ ternaryFilteredSubspace (pointCoordinateMatrix K l) (z l) R n) shiftedLineRepresentative line_point_param_injective
    (fun x ↦ homogeneousJetMatrix (lineCoordinateMatrix K x) q n) S hS (fun x t ↦ binaryFilteredJetBlocks (projectiveChartMatrix (primePointEmbedding p t)) (z (shiftedLineRepresentative x t)) R q)
    fun x t ↦ by
      obtain ⟨c, hc⟩ := point_row_mul_line_matrix (K := K) x t
      exact map_filtered_subspace_le_jet_blocks (by rw [projective_chart_det_eq_one]; exact one_ne_zero) hc _ R q n
  rw [sum_congr rfl fun x _ ↦ prime_field_jet_defect_eq_weighted (fun t ↦ hz (shiftedLineRepresentative x t)) le_rfl,
    sum_sub_distrib, sum_incidence_eq_mul_point_sum fun l ↦ weightedRankDeficit (z l) R] at loc
  have col : ∀ l, subspaceCodimension (ternaryFilteredSubspace (pointCoordinateMatrix K l) (z l) R n) = (n + 1) * totalRankDeficit (z l) R - weightedRankDeficit (z l) R :=
    fun l ↦ codim_ternary_filtered_subspace (det_point_coordinate_matrix_ne_zero l) (hz l) (by omega)
  simp only [col, sum_sub_distrib, ← mul_sum] at loc
  unfold subspaceCodimension at loc
  rw [rank_top_eq_card_mul_system_rank, card_ternary_degree_indices] at loc
  linarith

end TernaryFiltrationEstimates
end Shukta.DigitFiltrations
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

open Fintype Finset in
theorem ProjectivePlaneFiltrationData.eventually_le_rank_bound (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.totalValuation - (n + 1) * (totalRankDeficit P.c.z P.c.R + ∑ j, ∑ a, totalRankDeficit (P.z j a) P.c.R) -
      p * (weightedRankDeficit P.c.z P.c.R + ∑ j, ∑ a, weightedRankDeficit (P.z j a) P.c.R) +
      (∑ j, weightedRankDeficit (P.directionSectionAtInfinity j) ((p + 1) * P.c.R) + ∑ a, ∑ b, weightedRankDeficit (P.affineIncidenceSection a b) ((p + 1) * P.c.R)) ≤
    RankedSubspaceSystem.subspaceRank (P.E n) := by
  let z : TernaryFiltrationEstimates.PlanePointIndex p → M.F := fun l ↦ l.elim P.c.z fun x ↦ P.z x.1 x.2
  have hz : ∀ l, IsBoundedIntegralFiltration (z l) P.c.R := fun l ↦ by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [TernaryFiltrationEstimates.eventually_le_rank_bound hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [sum_option, sum_option, sum_prod_type, sum_prod_type,
    sum_sum_type, sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (sum_congr rfl fun j _ ↦ ?_)
    (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_))
  all_goals refine congrArg₂ weightedRankDeficit (congrArg (roundedConv _ · _ _) (congrArg (extendPrimeFieldTests p) ?_)) rfl
  all_goals exact funext fun t ↦ by cases t <;> rfl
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

theorem exponent_finsupp_injective : Function.Injective (exponentFinsupp : TernaryDegreeIndices n → _) := fun m m' h ↦
  Subtype.ext <| funext fun i ↦ by simpa using DFunLike.congr_fun h i

theorem degree_exponent_finsupp (m : TernaryDegreeIndices n) : (exponentFinsupp m).degree = n := by
  simp [Finsupp.degree_eq_sum, ternary_exponent_sum_eq_degree]

theorem sum_permuted_exponents_eq_degree (σ : Equiv.Perm (Fin 3)) (m : TernaryDegreeIndices n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (ternary_exponent_sum_eq_degree m)

theorem homogeneous_eq_sum_coordinate_monomials {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : TernaryDegreeIndices n, monomial (exponentFinsupp m) (f.coeff (exponentFinsupp m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : exponentFinsupp (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [exponent_finsupp_injective.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ ↦
      ite_eq_right_iff.2 fun hm ↦ absurd (hm ▸ degree_exponent_finsupp m) hd).symm

def windowLogLinearForm (g : Matrix (Fin 3) (Fin 3) K) r := ∑ i, C (g r i) * X i
def localFiltrationBoxDefect (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :=
  ∏ r, windowLogLinearForm g r ^ a r

theorem sym_power_entry_eq_monomial_coeff (g : Matrix (Fin 3) (Fin 3) K) (m m' : TernaryDegreeIndices n) :
    ternarySymPowerMatrix g n m m' = (localFiltrationBoxDefect g m'.1).coeff (exponentFinsupp m) := rfl

theorem linear_form_isHomogeneous_one (g : Matrix (Fin 3) (Fin 3) K) r :
    (windowLogLinearForm g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X _ _

theorem prod_row_forms_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : TernaryDegreeIndices n) :
    (localFiltrationBoxDefect g m.1).IsHomogeneous n := by
  simpa [ternary_exponent_sum_eq_degree, localFiltrationBoxDefect] using IsHomogeneous.prod Finset.univ (fun r ↦ windowLogLinearForm g r ^ m.1 r) _
    fun r _ ↦ (linear_form_isHomogeneous_one g r).pow (m.1 r)

theorem row_form_eq_X_of_row_singleton {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    windowLogLinearForm g r = X i := by
  simp [windowLogLinearForm, h, Pi.single_apply]

theorem prod_X_pow_eq_exponent_monomial (m : TernaryDegreeIndices n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (exponentFinsupp m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

private theorem monomial_eq_C_mul_prod_X_pow (k : TernaryDegreeIndices n) c :
    monomial (exponentFinsupp k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [prod_X_pow_eq_exponent_monomial, C_mul_monomial, mul_one]

theorem ternary_sym_power_one : ternarySymPowerMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [sym_power_entry_eq_monomial_coeff, localFiltrationBoxDefect, windowLogLinearForm, Matrix.one_apply, prod_X_pow_eq_exponent_monomial, coeff_monomial,
    exponent_finsupp_injective.eq_iff, eq_comm]

open Finset in
theorem aeval_row_form_eq_mul_row_form (g γ : Matrix (Fin 3) (Fin 3) K) r :
    aeval (windowLogLinearForm γ) (windowLogLinearForm g r) = windowLogLinearForm (g * γ) r := by
  simp only [windowLogLinearForm, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem ternary_sym_power_mul (g γ : Matrix (Fin 3) (Fin 3) K) :
    ternarySymPowerMatrix (g * γ) n = ternarySymPowerMatrix γ n * ternarySymPowerMatrix g n := by
  ext m m'
  have hc : localFiltrationBoxDefect (g * γ) m'.1 = ∑ k : TernaryDegreeIndices n, C ((localFiltrationBoxDefect g m'.1).coeff (exponentFinsupp k)) * localFiltrationBoxDefect γ k.1 := by
    simpa only [map_sum, monomial_eq_C_mul_prod_X_pow, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_row_form_eq_mul_row_form, localFiltrationBoxDefect] using congrArg (aeval (windowLogLinearForm γ)) (homogeneous_eq_sum_coordinate_monomials (prod_row_forms_is_homogeneous g m'))
  simp only [sym_power_entry_eq_monomial_coeff, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : TernaryDegreeIndices n) : TernaryDegreeIndices (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, ternary_exponent_sum_eq_degree])

theorem up_exponent_apply i (m : TernaryDegreeIndices n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem embed_digit_vector_injective (i : Fin 3) : Function.Injective (up i : TernaryDegreeIndices n → _) := fun m m' h ↦
  Subtype.ext <| funext fun k ↦ by simpa [up_exponent_apply] using congrFun (congrArg Subtype.val h) k

theorem exists_up_eq_of_exponent_ne_zero {i} {m : TernaryDegreeIndices (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k ↦ by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ ↦ hle k, ternary_exponent_sum_eq_degree]
  exact ⟨mk _ hs, Subtype.ext (funext fun k ↦ Nat.sub_add_cancel (hle k))⟩

theorem sym_power_entry_up_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : TernaryDegreeIndices n) : ternarySymPowerMatrix g (n + 1) (up i m) (up r m') = ternarySymPowerMatrix g n m m' := by
  have hcol : localFiltrationBoxDefect g (up r m').1 = localFiltrationBoxDefect g m'.1 * X i := by
    simp only [localFiltrationBoxDefect, up_exponent_apply, pow_add, Finset.prod_mul_distrib]
    simp [← row_form_eq_X_of_row_singleton h, pow_ite]
  have he : exponentFinsupp (up i m) = exponentFinsupp m + Finsupp.single i 1 := by
    ext k
    simp [up_exponent_apply, Finsupp.single_apply, eq_comm]
  rw [sym_power_entry_eq_monomial_coeff, sym_power_entry_eq_monomial_coeff, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

/-- Restricts the matrix action to a lower degree via exponent increment when the corresponding zero exponent inputs vanish. -/
theorem action_comp_up_of_row_singleton {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : TernaryDegreeIndices (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    generated_subspace_action W (ternarySymPowerMatrix g (n + 1)) y ∘ up i = generated_subspace_action W (ternarySymPowerMatrix g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, generated_subspace_action_apply]
  refine (Fintype.sum_of_injective (up r) (embed_digit_vector_injective r) _ _ (fun x hx ↦ ?_) fun x ↦ ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 ↦ hx (exists_up_eq_of_exponent_ne_zero h0)), smul_zero]
  · rw [sym_power_entry_up_up h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : TernaryDegreeIndices n :=
  mk (fun i ↦ ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_exponent_first : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_exponent_second : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_exponent_third : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem exponent_eq_of_first_third_eq (σ : Equiv.Perm (Fin 3)) {m m' : TernaryDegreeIndices n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := sum_permuted_exponents_eq_degree σ m
    have := sum_permuted_exponents_eq_degree σ m'
    omega
  refine Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem exponent_slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h ↦
  Fin.ext (by rw [← slice_exponent_first σ hd r, ← slice_exponent_first σ hd r', h])

theorem exists_measure_of_slice_difference (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : TernaryDegreeIndices n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := sum_permuted_exponents_eq_degree σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, exponent_eq_of_first_third_eq σ ?_ ?_⟩
  · rw [slice_exponent_first]
  · rw [slice_exponent_third, h]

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
  conv_lhs => rw [homogeneous_eq_sum_coordinate_monomials hf]
  simp only [map_sum, dehomogenize_exponent_monomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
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
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k ↦ congrFun (congrFun hg j) k
  have hl : ∀ j, dehomogenizeToBivariate K τ (windowLogLinearForm g (σ j)) =
      ![Polynomial.C (rowLinearPolynomial h 0), Polynomial.C (rowLinearPolynomial h 1), Polynomial.X] j := by
    intro j
    rw [windowLogLinearForm, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, dehomogenizeToBivariate, rowLinearPolynomial, Polynomial.algebraMap_apply]
  rw [localFiltrationBoxDefect, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

/-- For a permuted block matrix, restricting the three variable action to a slice gives the two variable action of its block. -/
theorem IsPermutedBlockMatrix.sym_power_action_comp_slice (hg : IsPermutedBlockMatrix g σ τ h) {d : ℕ} (hd : d ≤ n) (y : TernaryDegreeIndices n → W) :
    generated_subspace_action W (ternarySymPowerMatrix g n) y ∘ slice τ hd = generated_subspace_action W (homogeneousSubstitutionMatrix h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : TernaryDegreeIndices n), ternarySymPowerMatrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (rowLinearPolynomial h 0 ^ m'.1 (σ 0) * rowLinearPolynomial h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [sym_power_entry_eq_monomial_coeff, ← dehomogenize_coeff_coeff_eq τ (prod_row_forms_is_homogeneous g m') (slice τ hd r), hg.dehomogenize_prod_row_forms,
      slice_exponent_third, slice_exponent_first, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, generated_subspace_action_apply, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (exponent_slice_injective σ hd) _ _
    (fun x hx ↦ ite_eq_right_iff.2 fun h2 ↦ absurd (exists_measure_of_slice_difference σ hd h2) hx) fun x ↦ ?_).symm
  simp [slice_exponent_first, slice_exponent_second, slice_exponent_third, homogeneousSubstitutionMatrix]

end TernaryPolynomial
end Shukta.DigitFiltrations
end
end
end
