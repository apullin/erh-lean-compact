module

public import DigitFiltration.Projective.IndexedConvolution
public import ShuktaDegree.DivisorObjectives
import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Equivariance.RankedActions
public import DigitFiltration.Equivariance.LinearFrames
import Ultraproduct.TightFiltrations
import ShuktaDegree.LatticeDegrees

/-! Reconstructs rational projective families from triples and transfers support pairing and reduction bounds through finite divisor approximations. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.RationalFiltrationFamilies
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section NodeProfiles
omit [CharP K p] [IsAlgClosed K]
theorem prime_point_zero : primePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem prime_point_one : primePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem prime_point_infty : primePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def standardTriple : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem standard_triple_card : (standardTriple p).card = 3 := by
  simp [standardTriple]

open Classical in
theorem map_rational_triple : (standardTriple p).map (primePointEmbedding (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [standardTriple, prime_point_zero, prime_point_one, prime_point_infty]
end NodeProfiles

open OnePoint in
/-- A projective filtration family yields a special linear action matching the discretized flags at zero, one, and infinity. -/
theorem exists_sl2_action_of_projective_family {L} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L) j :
    ∃ S : SpecialLinearFiltrationAction M, (∀ y, IsTripleCompatible L y → ∀ a, S.IsEndomorphismStable (y.step a)) ∧
      (∀ i : ℤ, S.toIntegerProjectionGrading.upperGradeSubspace i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toIntegerProjectionGrading.upperGradeSubspace i).endomorphismImage (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toIntegerProjectionGrading.lowerGradeSubspace i = (L infty).step (-(i / p ^ j)) := by
  have a₀ := prime_point_zero (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := prime_point_one (K := K) p ▸ ha (1 : ZMod p)
  have hOppositeFlagPair := prime_point_zero (K := K) p ▸ hL.opposite_pairs (0 : ZMod p) infty (coe_ne_infty _)
  have o₁ := prime_point_one (K := K) p ▸ hL.opposite_pairs (1 : ZMod p) infty (coe_ne_infty _)
  have hOneZeroFlagCompatibility := prime_point_zero (K := K) p ▸ prime_point_one (K := K) p ▸ hL.opposite_pairs (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, partitionStabilizer⟩ := exists_grading_of_opposite_filtrations hOppositeFlagPair
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have hUpperFlagStepEq := fun i : ℤ ↦ lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i ↦ (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h ↦ by gcongr
  have k := hL.valuation_node_pairing_bound p ha j G fun i ↦ ⟨ge i, hUpperFlagStepEq i⟩
  obtain ⟨k₁, k₂⟩ := binomial_shift_bounds_of_negative G P anti fun n i ↦ by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, hFirstWitnessProperty, hu, hst⟩ := exists_sl2_action_of_complementary_flags G P anti (fun i ↦ by rw [hUpperFlagStepEq]; exact o₁.isCompl_steps_of_atomless_level (a₁ _))
    (fun i ↦ by rw [ge, Int.cast_neg, neg_div]; exact hOneZeroFlagCompatibility.isCompl_steps_of_atomless_level (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.exists_approx_section_system
  subst hFirstWitnessProperty
  refine ⟨S', fun y hy a ↦ hst _ (fun i ↦ partitionStabilizer _ (hy.2.1 a) i) (fun i ↦ ?_) (fun i ↦ ?_), ge, hu, hUpperFlagStepEq⟩
  · rw [hUpperFlagStepEq]
    exact (o₁.is_split_element_iff_step_decomposition _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (hOneZeroFlagCompatibility.is_split_element_iff_step_decomposition _).1 (hy.1 a).symm _ (a₁ _)

open ValuedFiltration in
/-- Half-step rounding at scale Q introduces distance at most half the square root of the ambient rank divided by Q. -/
theorem dist_rescale_le_of_rounded_steps {L} [NormalizedCompleteValuedLattice L] {x w : ValuedFiltration L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalValuation L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a ↦ by
    rw [smul_filtration_step (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a ↦ by field_simp
  refine (dist_le_of_mutual_translate_le (δ := 1 / (2 * Q)) (by positivity) (fun a ↦ ?_) (fun a ↦ ?_)).trans_eq (by ring)
  all_goals simp only [step, step_translate_levels]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem stabilizes_zero_filtration_step (S : GradedRootOperators M) a : S.IsEndomorphismStable ((0 : DigitFiltration M).step a) := by
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs <;> simp [GradedRootOperators.IsEndomorphismStable, Stab, SubspaceSystem.Sub.endomorphism_image_bot]

/-- The section determined by the rational triple recovers the action filtration at every prime-field projective point. -/
theorem section_at_rational_triple (S : SpecialLinearFiltrationAction M) s :
    projectiveConv p ((standardTriple p).map (primePointEmbedding p)) S.projectiveOrbitFiltration (primePointEmbedding p s) = S.projectiveOrbitFiltration (primePointEmbedding p s) := by
  have h := S.conv_smul_box_eq p (standardTriple p) (fun _ ↦ 0) (fun _ _ a ↦ stabilizes_zero_filtration_step S.toGradedRootOperators a) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ ↦ rfl) s
  obtain ⟨d, φ⟩ := uniform_limit_lower_and_map (standardTriple p) 1 (by norm_num [standard_triple_card]) le_rfl
  have d₁ : limitScore (standardTriple p) (fun _ ↦ (1 : ℝ≥0)) = 1 := by norm_num [standard_triple_card] at d; exact d
  rw [d₁, show limitPointMap (standardTriple p) (fun _ ↦ (1 : ℝ≥0)) = id from
    φ (by rw [show uniformLimitScore (standardTriple p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, box_zero_right, projective_conv_zero, id_eq] using h

/-- Rescaling the action filtrations preserves their reconstruction from the rational triple. -/
theorem rescaled_section_at_rational_triple (S : SpecialLinearFiltrationAction M) j s :
    projectiveConv p ((standardTriple p).map (primePointEmbedding p)) (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (primePointEmbedding p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration (primePointEmbedding p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := projective_conv_prime_nodes_smul p (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (primePointEmbedding p s) (standardTriple p) j
  simp only [smul_inv_smul₀ hq, (down_prime_point_embedding p j s).1, section_at_rational_triple] at h
  rw [h, inv_smul_smul₀ hq]

open Finset in
theorem exists_approx_section_system {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L) j :
    ∃ S : SpecialLinearFiltrationAction M, (∀ y, IsTripleCompatible L y → ∀ a, S.IsEndomorphismStable (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration (primePointEmbedding p s)) (L (primePointEmbedding p s)) ≤ 3 / 2 * √M.totalValuation / p ^ j := by
  obtain ⟨S, stable_of_generated_subspace, ge, u, lt⟩ := exists_sl2_action_of_projective_family p hL ha j
  refine ⟨S, stable_of_generated_subspace, fun s ↦ ?_⟩
  have flag : ∀ x w : DigitFiltration M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.totalValuation / p ^ j := fun x w hw ↦ by
    have := dist_rescale_le_of_rounded_steps (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a ↦ by simpa using hw a
    rwa [show totalValuation (DigitSubspace M) = M.totalValuation from RankedSubspaceSystem.total_valuation_eq_total_mass, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (standardTriple p).map (primePointEmbedding (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration v) (L v) ≤ 1 / 2 * √M.totalValuation / p ^ j := fun v statusFlagWeight ↦ by
    simp only [map_rational_triple, mem_insert, mem_singleton] at statusFlagWeight
    rcases statusFlagWeight with rfl | rfl | rfl <;> refine flag _ _ fun a ↦ ?_
    · rw [S.section_zero_eq_base]; exact ge _
    · rw [S.section_one_step, u]
    · rw [S.section_infty_eq_opposite]
      show S.toIntegerProjectionGrading.lowerGradeSubspace (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.conv_triple_eq_self s
  rw [← map_rational_triple (K := K) p] at e₂
  rw [← rescaled_section_at_rational_triple, ← e₂]
  refine (dist_projective_conv_le p _ _ _ _).trans ((sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [card_map, standard_triple_card, nsmul_eq_mul]
  push_cast
  ring
/-- Records exact convolution identities over prime-field points and compatibility with the test filtrations. -/
structure HasExactRationalFiltration (L : OnePoint K → DigitFiltration M) (Y : Set (DigitFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M), (∀ v ∈ C, y (primePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (primePointEmbedding p v) = ω v) → ∀ s,
      projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s) =
        limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → FlatLocus (L (primePointEmbedding p s)) (L (primePointEmbedding p s')) y

structure HasNearbyRationalFiltration (L : OnePoint K → DigitFiltration M) (Y : Set (DigitFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M), (∀ v ∈ C, y (primePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (primePointEmbedding p v) = ω v) → ∀ s,
      dist (projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s))
        (limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + limitScore C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |conePairing y (L (primePointEmbedding p s)) + conePairing y (L (primePointEmbedding p s'))| ≤ 2 * radialNorm y * ε

variable {p}

private theorem nonpos_of_le_mul_arbitrarily_small {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε ↦ h ε hε)

/-- Exact rational filtration identities follow from approximate identities at every positive tolerance. -/
theorem HasExactRationalFiltration.of_forall_pos_approximation {L : OnePoint K → DigitFiltration M} {Y : Set (DigitFiltration M)} (h : ∀ ε > 0, HasNearbyRationalFiltration p L Y ε) : HasExactRationalFiltration p L Y :=
  ⟨fun C y hy ω w hw s ↦ dist_le_zero.1 (nonpos_of_le_mul_arbitrarily_small fun ε hε ↦ (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs ↦ abs_nonpos_iff.1 (nonpos_of_le_mul_arbitrarily_small fun ε hε ↦ (h ε hε).par y hy s s' hs)⟩

theorem HasExactRationalFiltration.approx {L L' : OnePoint K → DigitFiltration M} {Y} {ε} (h : HasExactRationalFiltration p L' Y)
    (tendsto_of_approximation : ∀ s, dist (L' (primePointEmbedding p s)) (L (primePointEmbedding p s)) ≤ ε) : HasNearbyRationalFiltration p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (primePointEmbedding p t) ⊞₂ z) (a • L (primePointEmbedding p t) ⊞₂ z) ≤ a * ε := by
    refine (dist_box_le_sum_dist _ z _ z).trans ?_
    rw [dist_self, add_zero, dist_scale_cone_points]
    gcongr
    exact tendsto_of_approximation t
  refine ⟨fun C y hy ω w hw s ↦ ?_, fun y hy s s' hs ↦ ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L' v ⊞₂ y v) (primePointEmbedding p s))).trans
      (add_le_add ((dist_projective_conv_le p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v statusFlagWeight
      simpa [hw v statusFlagWeight] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |conePairing y (L' (primePointEmbedding p t)) - conePairing y (L (primePointEmbedding p t))| ≤ radialNorm y * ε :=
      (abs_pairing_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left (tendsto_of_approximation t) (radial_norm_nonneg y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

open RankedSubspaceSystem in
theorem HasNearbyRationalFiltration.hom_nearby_rational_filtration {M'} {φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem}
    {hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A} {L : OnePoint K → DigitFiltration M} {Y : Set (DigitFiltration M)}
    {ε} (h : HasNearbyRationalFiltration p (fun v ↦ mapFiltration φ hφ (L v)) (mapFiltration φ hφ '' Y) ε) : HasNearbyRationalFiltration p L Y ε := by
  have iso := isometry_map_filtration φ hφ
  have hn y : radialNorm (mapFiltration φ hφ y) = radialNorm y := by
    simpa [radialNorm, map_filtration_zero] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s ↦ ?_, fun y hy s s' hs ↦ ?_⟩
  · simpa only [← map_filtration_smul, ← map_filtration_convolution, projective_conv_map_hom, iso.dist_eq] using
      h.fibre C (fun v ↦ mapFiltration φ hφ (y v)) (fun v statusFlagWeight ↦ ⟨_, hy v statusFlagWeight, rfl⟩) ω w hw s
  · simpa only [map_filtration_pairing, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem HasExactRationalFiltration.mono {L : OnePoint K → DigitFiltration M} {Y Y' : Set (DigitFiltration M)} (h : HasExactRationalFiltration p L Y) (le : Y' ⊆ Y) : HasExactRationalFiltration p L Y' :=
  ⟨fun C y hy ↦ h.fibre C y fun v statusFlagWeight ↦ le (hy v statusFlagWeight), fun y hy ↦ h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
/-- Scaling the weights by a prime power scales the total weight and preserves the selected point when the total is positive. -/
theorem rational_weights_prime_pow_mul C (ω : OnePoint (ZMod p) → ℝ≥0) j :
    limitScore C (fun v ↦ p ^ j * ω v) = p ^ j * limitScore C ω ∧
      (0 < limitScore C ω → limitPointMap C (fun v ↦ p ^ j * ω v) = limitPointMap C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := limit_score_and_map_prime_mul (p := p) C fun v ↦ (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos ↦ ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

/-- Inverse prime-power rescaling preserves exact rational filtration identities. -/
theorem HasExactRationalFiltration.rescale_rational_family {L : OnePoint K → DigitFiltration M} {Y} (h : HasExactRationalFiltration p L Y) j :
    HasExactRationalFiltration p (fun v ↦ ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s ↦ ?_, fun y hy s s' hs ↦ (h.par y hy s s' hs).flat_locus_smul_directions c⟩
  obtain ⟨d, f⟩ := rational_weights_prime_pow_mul (p := p) C (fun v ↦ c * ω v) j
  rw [show (fun v ↦ (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v ↦ mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v ↦ c * ω v) (fun v ↦ w v * c) (fun v statusFlagWeight ↦ by rw [hw v statusFlagWeight, mul_comm]) s]
  rcases eq_zero_or_pos (limitScore C fun v ↦ c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end Shukta.DigitFiltrations.RationalFiltrationFamilies
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations Matrix
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

/-- Approximates an algebraic line system L at scale p ^ j by a compatible section system S. -/
theorem IsProjectiveFiltrationFamily.exists_approx_section_system {L} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L)
    j : ∃ S : SpecialLinearFiltrationAction M, (∀ y, IsTripleCompatible L y → ∀ a, S.IsEndomorphismStable (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.projectiveOrbitFiltration (primePointEmbedding p s)) (L (primePointEmbedding p s)) ≤ 3 / 2 * √M.totalValuation / p ^ j :=
  RationalFiltrationFamilies.exists_approx_section_system p hL ha j

open RationalFiltrationFamilies in
/-- Proves the convolution-splitting property for a line system L admitting section-system approximations. -/
private theorem has_conv_split_of_approx {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L) (ha : HasAtomlessPrimeLaws p L) :
    HasExactRationalFiltration p L {y | IsTripleCompatible L y} := by
  refine HasExactRationalFiltration.of_forall_pos_approximation fun ε hε ↦ ?_
  have lim : Tendsto (fun j : ℕ ↦ (3 / 2 * √M.totalValuation / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, stable_of_generated_subspace, tendsto_of_approximation⟩ := IsProjectiveFiltrationFamily.exists_approx_section_system p hL ha j
  have projectiveOrbitFiltration : HasExactRationalFiltration p S.projectiveOrbitFiltration {y | IsTripleCompatible L y} := ⟨fun C y hy ω w hw s ↦
    S.conv_smul_box_eq p C y (fun v statusFlagWeight ↦ stable_of_generated_subspace _ (hy v statusFlagWeight)) ω w hw s, fun y hy _ _ ne ↦
    have h := (primePointEmbedding p).injective.ne ne
    (S.sections_opposite_of_ne h).is_split_along_iff_flat_locus.1 fun a ↦ S.sections_balanced_of_stable (stable_of_generated_subspace y hy a) h⟩
  exact (projectiveOrbitFiltration.rescale_rational_family j).approx fun s ↦ (tendsto_of_approximation s).trans hj

/-- Proves the exact convolution-splitting identity for a line system L when M.totalValuation = 1. -/
theorem conv_smul_line_box_eq (hM : M.totalValuation = 1) {L : OnePoint K → DigitFiltration M} (hL : IsProjectiveFiltrationFamily p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → DigitFiltration M) (hy : ∀ v ∈ C, IsTripleCompatible L (y (primePointEmbedding p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (primePointEmbedding p v) = ω v)
    s :
    projectiveConv p (C.map (primePointEmbedding p)) (fun v ↦ w v • L v ⊞₂ y v) (primePointEmbedding p s) =
      limitScore C ω • L (primePointEmbedding p (limitPointMap C ω s)) ⊞₂ projectiveConv p (C.map (primePointEmbedding p)) y (primePointEmbedding p s) := by
  refine (RationalFiltrationFamilies.HasExactRationalFiltration.of_forall_pos_approximation (Y := {y | IsTripleCompatible L y}) fun ε hε ↦ ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', tendsto_of_approximation, pairCompatibility⟩ := IsProjectiveFiltrationFamily.exists_atomless_approximation p hM hL hε
  refine RationalFiltrationFamilies.HasNearbyRationalFiltration.hom_nearby_rational_filtration (φ := φ) (hφ := hφ) <|
    ((has_conv_split_of_approx p hL' ha').mono ?_).approx tendsto_of_approximation
  rintro _ ⟨y, hy, rfl⟩; exact pairCompatibility y hy

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
namespace ProjectiveSupportLimits
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} (Λ : IsAdmissibleReindexing K)

def indexedStep (f : ℕ) (x : DigitFiltration M) : DigitFiltration M := (Λ.Q f)⁻¹ • truncateToIntegralFiltration (f * Λ.q ^ f) (Λ.Q f • x)

theorem smul_scaled_round_eq_round f (x : DigitFiltration M) : Λ.Q f • indexedStep Λ f x = truncateToIntegralFiltration (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [indexedStep, smul_smul, mul_inv_cancel₀ (Λ.frobenius_Q_pos f).ne', one_smul]

/-- The error of the normalized rounded approximation is bounded by the rounding contribution plus the truncation distance. -/
theorem dist_rounded_level_approx_le f (x : DigitFiltration M) : dist (indexedStep Λ f x) x ≤
    √M.totalValuation / Λ.Q f + dist (x.truncateRange f) x := by
  have hQ := (Λ.frobenius_Q_pos f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [IsAdmissibleReindexing.Q, mul_comm]
  have h1 : dist (indexedStep Λ f x) (x.truncateRange f) ≤ √M.totalValuation / Λ.Q f := by
    calc dist (indexedStep Λ f x) (x.truncateRange f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.truncateRange f).discretizeLevels 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.truncateRange f) := by
          rw [indexedStep, truncateToIntegralFiltration, hR, ValuedFiltration.truncate_smul_mul_eq hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.truncateRange f) ((Λ.Q f • x.truncateRange f).discretizeLevels 1 0 one_pos) := by
          rw [dist_scale_cone_points, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.totalValuation) := by
          gcongr
          exact ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos _
      _ = √M.totalValuation / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (indexedStep Λ f x) (x.truncateRange f) x]

theorem tendsto_scaled_round (hq : 1 < Λ.q) (x : DigitFiltration M) : Tendsto (indexedStep Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ ↦ ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [IsAdmissibleReindexing.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have hTruncationLimit :=
    tendsto_iff_dist_tendsto_zero.1 ((ValuedFiltration.tendsto_truncate_range_atTop x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun f ↦ dist_rounded_level_approx_le Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.totalValuation)).div_atTop hQ).add hTruncationLimit)

private theorem tendsto_const_smul_filtration {a : ℝ≥0} {u : ℕ → DigitFiltration M} {y} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n ↦ a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [dist_scale_cone_points] using hu.const_mul (a : ℝ)

private theorem first_row_annihilates_point_vector (u : OnePoint K) : projectiveChartMatrix u 0 0 * (toRealCoordinates u).1 + projectiveChartMatrix u 0
    1 * (toRealCoordinates u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [projectiveChartMatrix, toRealCoordinates]

private theorem projective_kernel_vector_ne_zero (t : OnePoint K) : firstRowKernelVector (projectiveChartMatrix t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [firstRowKernelVector, projectiveChartMatrix, Prod.ext_iff]

private theorem first_row_kernel_vector_ne_zero {u t : OnePoint K} (h : u ≠ t) :
    projectiveChartMatrix u 0 0 * (firstRowKernelVector (projectiveChartMatrix t)).1 + projectiveChartMatrix u 0 1 * (firstRowKernelVector (projectiveChartMatrix t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [firstRowKernelVector, projectiveChartMatrix, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M)

def mapGenerated f := (Λ.Q f)⁻¹ • (scaledDivisorData Λ N z f).divisorFiltration.toCompletedFiltration Λ f

theorem eval_normalized_level_support f s : (mapGenerated Λ N z f).evaluationFiber s = convApprox Λ N z s f := by
  rw [mapGenerated, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, FiniteGradedFamilyFiltration.eval_to_completed_filtration, convApprox]

open CompletedFamilyFiltration in
theorem rounded_level_is_objective_support (f : ℕ) : IsDegreeRealizingFiltration N (fun v ↦ indexedStep Λ f (z v)) (mapGenerated Λ N z f) := by
  classical
  have hScaledTwistIdentity : Λ.Q f • frobeniusAction^[f] (mapGenerated Λ N z f) = (scaledDivisorData Λ N z f).divisorFiltration.toCompletedFiltration Λ 0 := by
    refine completed_filtration_ext_eval _ _ fun s ↦ ?_
    rw [evaluation_fiber_smul_of_ne_zero, ProjectiveSupportLimits.eval_iterate_forward_twist, eval_normalized_level_support, convApprox, smul_smul,
      mul_inv_cancel₀ (Λ.frobenius_Q_pos f).ne', one_smul, IsAdmissibleReindexing.inverse_iterate_apply_up, FiniteGradedFamilyFiltration.eval_to_completed_filtration]
    simp
  have H := DivisorFiltrationData.is_filtration_degree_support (scaledDivisorData Λ N z f) Λ (N.image (Λ.inverseIterate f))
      (fun v ↦ Λ.Q f • indexedStep Λ f (z (Λ.up f v)))
    (fun v ↦ ((N.image (Λ.inverseIterate f)).equivFin.symm v : OnePoint K))
    (fun v ↦ ⟨fun statusFlagWeight ↦ ⟨(N.image (Λ.inverseIterate f)).equivFin ⟨v, statusFlagWeight⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.inverseIterate f)).equivFin.symm w).2⟩)
    (fun v ↦ first_row_annihilates_point_vector _) (fun v ↦ (smul_scaled_round_eq_round Λ f _).symm)
  rw [← hScaledTwistIdentity] at H
  exact ProjectiveSupportLimits.objective_support_of_iterate_twist f H

omit [Infinite K] in
theorem matrix_kernel_eval_eq (c : FiniteGradedFamilyFiltration M) s : c.evaluationFiber (firstRowKernelVector (projectiveChartMatrix s)) = c.evaluationFiber (toRealCoordinates s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : firstRowKernelVector (projectiveChartMatrix (OnePoint.infty : OnePoint K)) = (-1 : K) • toRealCoordinates OnePoint.infty := by
      simp [firstRowKernelVector, projectiveChartMatrix, toRealCoordinates]
    refine ValuedFiltration.ext (funext fun a ↦ ?_)
    simp only [FiniteGradedFamilyFiltration.evaluationFiber, IsValuedFiltration.filtration_action_step2, h]
    exact SaturatedGradedFamily.evaluation_fiber_smul_of_ne_zero _ _ (by norm_num)
  | coe a => simp [firstRowKernelVector, projectiveChartMatrix, toRealCoordinates]

omit [Infinite K] in
theorem config_regular_at_off_support {s : OnePoint K} (hs : s ∉ N) f :
    (scaledDivisorData Λ N z f).IsOffDivisor (firstRowKernelVector (projectiveChartMatrix (Λ.inverseIterate f s))) := by
  classical
  refine ⟨projective_kernel_vector_ne_zero _, fun v ↦ ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.inverseIterate f)).equivFin.symm v).2
  show projectiveChartMatrix _ 0 0 * _ + projectiveChartMatrix _ 0 1 * _ ≠ 0
  refine first_row_kernel_vector_ne_zero ?_
  rw [← hwv]
  exact fun e ↦ hs (ProjectiveSupportLimits.injective_inverse_point_twist f e ▸ hw)

/-- At an off-support point, the normalized support inner product divided by the parameter is bounded by the corresponding scaled local pairing. -/
theorem div_inner_le_level_local_pairing (h2 : 2 ≤ N.card) {s} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    f (c : FiniteGradedFamilyFiltration M) :
    conePairing (mapGenerated Λ N z f) (c.toCompletedFiltration Λ f) / ξ ≤ CompletedFamilyFiltration.asymptoticJetPairing s (ξ⁻¹ • convApprox Λ N z s f) (c.toCompletedFiltration Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.frobenius_Q_pos f
  have hcard : (N.image (Λ.inverseIterate f)).card = N.card :=
    Finset.card_image_of_injective _ (ProjectiveSupportLimits.injective_inverse_point_twist f)
  have key := generic_pairing_div_le_slope_pairing (scaledDivisorData Λ N z f) (by rw [hcard]; exact h2)
      (by rw [projective_chart_det_eq_one]; exact one_ne_zero)
    (config_regular_at_off_support Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [matrix_kernel_eval_eq] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.frobenius_Q_pos f).ne']
  rw [mapGenerated, cone_pairing_smul_left, FiniteGradedFamilyFiltration.inner_to_completed_filtration, FiniteGradedFamilyFiltration.pairing_to_completed_filtration, convApprox, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

/-- Every completed filtration is a limit of finite approximants whose levels tend to infinity. -/
theorem exists_filtration_approx_levels_tendsto η : ∃ (f : ℕ → ℕ) (c : ℕ → FiniteGradedFamilyFiltration M), Tendsto f atTop atTop ∧
    Tendsto (fun n ↦ (c n).toCompletedFiltration Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ ↦ CompletedFamilyFiltration.exists_common_high_level_filtration η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

/-- An off-support pairing bound passes to the limit when both the normalized support and the test evaluations converge. -/
theorem div_inner_le_limit_local_pairing {h} (hh : Tendsto (mapGenerated Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x} (hx : Tendsto (convApprox Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : CompletedFamilyFiltration Λ M) : conePairing h η / ξ ≤ CompletedFamilyFiltration.asymptoticJetPairing s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_filtration_approx_levels_tendsto Λ η
  have hl : Tendsto (fun n ↦ conePairing (mapGenerated Λ N z (f n)) ((c n).toCompletedFiltration Λ (f n)) / ξ) atTop
      (𝓝 (conePairing h η / ξ)) :=
    (ProjectiveSupportLimits.ultralimit_extensionality (hh.comp hf) hc).div_const _
  have hr := ProjectiveSupportLimits.tendsto_normalized_cone_jet_pairing s (tendsto_const_smul_filtration (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n ↦ div_inner_le_level_local_pairing Λ N z h2 hs hξ h0 (f n) (c n)

end ProjectiveSupportLimits
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- A completed family filtration built using the Frobenius twist over a perfect field. -/
abbrev FrobeniusFamilyFiltration M := CompletedFamilyFiltration (IsAdmissibleReindexing.frobeniusAction K p) M
open IsAdmissibleReindexing in
def complexPlaceFourierKernel (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) : FrobeniusFamilyFiltration p M :=
  haveI : Nonempty (FrobeniusFamilyFiltration p M) := ⟨0⟩
  limUnder atTop fun f ↦ ((frobeniusAction K p).Q f)⁻¹ • (scaledDivisorData (frobeniusAction K p) N z f).divisorFiltration.toCompletedFiltration (frobeniusAction K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M)
open IsAdmissibleReindexing in
/-- The normalized finite supports converge to the projective support. -/
theorem tendsto_normalized_projective_support : Tendsto (fun f ↦ ((frobeniusAction K p).Q f)⁻¹ •
    (scaledDivisorData (frobeniusAction K p) N z f).divisorFiltration.toCompletedFiltration (frobeniusAction K p) f) atTop (𝓝 (complexPlaceFourierKernel p N z)) :=
  (PolynomialFiltrations.ProjectiveSupportLimits.cauchySeq_objective_supports (fun f ↦ ProjectiveSupportLimits.rounded_level_is_objective_support _ N z f)
    fun v _ ↦ ProjectiveSupportLimits.tendsto_scaled_round _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem eval_projective_support_eq_section (s : OnePoint K) : (complexPlaceFourierKernel p N z).evaluationFiber s = projectiveConv p N z s := by
  have hf : LipschitzWith 1 (fun ξ : FrobeniusFamilyFiltration p M ↦ ξ.evaluationFiber s) := LipschitzWith.mk_one fun ξ η ↦ CompletedFamilyFiltration.dist_triple_fiber_scaled_le ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendsto_normalized_projective_support p N z)).congr
    fun f ↦ ProjectiveSupportLimits.eval_normalized_level_support _ N z f s) (tendsto_conv_approx p N z s)
theorem projective_limit_is_objective_support : CompletedFamilyFiltration.IsDegreeRealizingFiltration N z (complexPlaceFourierKernel p N z) :=
  PolynomialFiltrations.ProjectiveSupportLimits.is_objective_support_of_tendsto (fun f ↦ ProjectiveSupportLimits.rounded_level_is_objective_support _ N z f)
    (fun v _ ↦ ProjectiveSupportLimits.tendsto_scaled_round _ (Fact.out : p.Prime).one_lt (z v)) (tendsto_normalized_projective_support p N z)
theorem norm_projective_support_eq_section_norm (s : OnePoint K) : radialNorm (complexPlaceFourierKernel p N z) = radialNorm (projectiveConv p N z s) := by
  rw [← eval_projective_support_eq_section p N z s, CompletedFamilyFiltration.norm_completed_filtration_eval]
open CompletedFamilyFiltration in
/-- For two distinct points the projective support is the constant filtration given by the convolution of the two tests. -/
theorem projective_support_pair_eq_const_box [DecidableEq (OnePoint K)] {a b} (h : a ≠ b) :
    complexPlaceFourierKernel p {a, b} z = constantLift _ (z a ⊞₂ z b) :=
  completed_filtration_ext_eval _ _ fun s ↦ by rw [eval_projective_support_eq_section, projective_conv_pair p z s h, eval_const_filtration]
open CompletedFamilyFiltration in
/-- At two distinct points, the sum of local pairings minus degree is bounded by the inner product with the constant convolution of the tests. -/
theorem two_pairings_sub_degree_le_inner {a b : OnePoint K} (h : a ≠ b) (x y : DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ - ξ.degreeDefect ≤ conePairing ξ (constantLift _ (x ⊞₂ y)) := by
  classical
  have H := (projective_limit_is_objective_support p {a, b} fun v ↦ if v = a then x else y).le ξ hξ
  rw [projective_support_pair_eq_const_box p _ h] at H
  simpa [divisorDegree, Finset.sum_pair h, h.symm] using H
open RankedSubspaceSystem in
theorem projective_support_hom {M'} (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := M') (φ.app Unit A) = subspaceRank A) :
    complexPlaceFourierKernel p N (fun v ↦ mapFiltration φ hφ (z v)) = (complexPlaceFourierKernel p N z).hom φ hφ :=
  CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ by rw [eval_projective_support_eq_section, projective_conv_map_hom, CompletedFamilyFiltration.hom_evaluation_fiber, eval_projective_support_eq_section]
open CompletedFamilyFiltration ValuedFiltration in
/-- Adding scaled copies of a common compatible direction to the tests convolves the support with the constant filtration scaled by the sum of weights. -/
theorem projective_support_box_common_direction {n n' : DigitFiltration M} (hn : IsOppositeFiltration n n') (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v)) (a : OnePoint K → ℝ≥0) :
    complexPlaceFourierKernel p N (fun v ↦ z v ⊞₂ a v • n) = complexPlaceFourierKernel p N z ⊞₂ constantLift _ ((∑ v ∈ N, a v) • n) := by
  have hUniformUpperOrConvexity : ∑ v ∈ N, conePairing (z v) n ≤ conePairing (complexPlaceFourierKernel p N z) (constantLift _ n) := by
    rw [cone_pairing_comm, ← filtration_objective_const]; exact (projective_limit_is_objective_support p N z).le _ (by simp [HasFiniteFiltrationDegree, extended_degree_const_filtration])
  refine completed_filtration_ext_eval _ _ fun s ↦ ?_
  rw [eval_box_of_inner_le _ _ s ?_, eval_projective_support_eq_section, eval_projective_support_eq_section, eval_const_filtration, projective_conv_box_smul_common p N z s hn hk a]
  rw [eval_const_filtration, eval_projective_support_eq_section, const_filtration_smul, cone_pairing_smul_right, cone_pairing_smul_right]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hUniformUpperOrConvexity) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v statusFlagWeight ↦ (IsOppositeFiltration.is_split_along_iff_flat_locus hn).1 (hk v statusFlagWeight))
  linarith [sum_pairing_le_projective_conv p N z s n', IsOppositeFiltration.pairing_opposite_add_nonpos hn (projectiveConv p N z s)]

/-- At an off-support point, the support inner product divided by a suitable positive parameter is bounded by the scaled local pairing. -/
theorem div_support_inner_le_off_point_pairing (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : FrobeniusFamilyFiltration p M) : conePairing (complexPlaceFourierKernel p N z) η / ξ ≤ CompletedFamilyFiltration.asymptoticJetPairing s (ξ⁻¹ • projectiveConv p N z s) η :=
  ProjectiveSupportLimits.div_inner_le_limit_local_pairing _ N z (tendsto_normalized_projective_support p N z) h2 hs (tendsto_conv_approx p N z s) hξ h0 η
/-- Reducing a projective support and rebuilding it from reduced tests gives a squared distance bounded by the increase in squared norm. -/
theorem dist_reduced_support_sq_le {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') :
    dist ((complexPlaceFourierKernel p N z).inducedRankedMorphism d) (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) ^ 2 ≤
      radialNorm (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) ^ 2 - radialNorm (complexPlaceFourierKernel p N z) ^ 2 := by
  have H := projective_limit_is_objective_support p N z
  obtain ⟨hfin, hWitnessQuantitativeBound⟩ := CompletedFamilyFiltration.filtration_objective_le_reduced N z d H.fin
  have hs := (projective_limit_is_objective_support p N fun v ↦ d.actOnFiltration2 (z v)).two_objective_sub_norm_sq_le hfin
  rw [(CompletedFamilyFiltration.inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2] at hs
  linarith [H.eq]
open Function CompletedFamilyFiltration in
/-- Off the selected point set, the inner product of the two reduced evaluations admits the stated bound in terms of the support norms. -/
private theorem off_point_reduction_inner_ge {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : radialNorm (complexPlaceFourierKernel p N z) ^ 2 - (N.card - 2) * (radialNorm (complexPlaceFourierKernel p N z) *
      (radialNorm (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)) - radialNorm (complexPlaceFourierKernel p N z))) ≤
        conePairing (d.actOnFiltration2 (projectiveConv p N z s)) (((complexPlaceFourierKernel p N z).inducedRankedMorphism d).evaluationFiber s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have centeredFiberComparison := div_support_inner_le_off_point_pairing p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (complexPlaceFourierKernel p N z)
  rw [cone_pairing_self, div_le_iff₀ hcpos] at centeredFiberComparison
  have e : ∀ v ∈ N, update z s (c⁻¹ • projectiveConv p N z s) v = z v := fun v statusFlagWeight ↦
    update_of_ne (by rintro rfl; exact hs statusFlagWeight) _ _
  have H := projective_limit_is_objective_support p N z
  have D1 := PolynomialFiltrations.ProjectiveSupportLimits.filtration_objective_insert hs e (complexPlaceFourierKernel p N z)
  obtain ⟨hfin, hWitnessQuantitativeBound⟩ := filtration_objective_le_reduced (insert s N) (update z s (c⁻¹ • projectiveConv p N z s)) d H.fin
  have D2 := PolynomialFiltrations.ProjectiveSupportLimits.filtration_objective_insert hs (fun v statusFlagWeight ↦ congrArg d.actOnFiltration2 (e v statusFlagWeight)) ((complexPlaceFourierKernel p N z).inducedRankedMorphism d)
  simp only [update_self] at D1 D2
  have cf := slope_pairing_le_fiber_pairing (ξ := (complexPlaceFourierKernel p N z).inducedRankedMorphism d) (s := s) (z := d.actOnFiltration2 (c⁻¹ • projectiveConv p N z s))
  rw [d.filtration_morphism_smul, cone_pairing_smul_left, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (projective_limit_is_objective_support p N fun v ↦ d.actOnFiltration2 (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (abs_cone_pairing_le_mul_norm ((complexPlaceFourierKernel p N z).inducedRankedMorphism d) (complexPlaceFourierKernel p N fun v ↦ d.actOnFiltration2 (z v)))
  rw [(inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2] at hcs
  rw [d.filtration_morphism_smul] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
open CompletedFamilyFiltration in
/-- The distance after reducing the section is controlled by the change in support norm under reduction. -/
theorem dist_reduced_section_le_support_gap {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h3 : 3 ≤ N.card) {s} (hs : s ∉ N) :
    let S := radialNorm (projectiveConv p N z s)
    let S' := radialNorm (projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s)
    dist (d.actOnFiltration2 (projectiveConv p N z s)) (projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := off_point_reduction_inner_ge p N z d h3 hs
  have h2 := dist_reduced_support_sq_le p N z d
  rw [norm_projective_support_eq_section_norm p N z s, norm_projective_support_eq_section_norm p N _ s] at hip h2
  have h1 : dist (d.actOnFiltration2 (projectiveConv p N z s)) (((complexPlaceFourierKernel p N z).inducedRankedMorphism d).evaluationFiber s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [dist_sq_eq_norm_sq_sub_pairing, d.morphism_filtration_norm, norm_completed_filtration_eval, (inner_le_reduction_inner_norm_eq (complexPlaceFourierKernel p N z) (complexPlaceFourierKernel p N z) d).2, norm_projective_support_eq_section_norm p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← eval_projective_support_eq_section]
  exact (dist_triple_fiber_scaled_le _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
/-- Off the selected set of at least three points, a bound on the reduced section norm gives equality with the reduced original section. -/
theorem section_reduction_eq_of_norm_le {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h3 : 3 ≤ N.card) {s} (hs : s ∉ N)
    (h : radialNorm (projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s) ≤ radialNorm (projectiveConv p N z s)) :
    d.actOnFiltration2 (projectiveConv p N z s) = projectiveConv p N (fun v ↦ d.actOnFiltration2 (z v)) s := by
  have he := le_antisymm h (norm_conv_le_norm_conv_map p N z s d s)
  simpa [he] using dist_reduced_section_le_support_gap p N z d h3 hs
end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → DigitFiltration M} {n n' : ℝ} {w w' : FrobeniusFamilyFiltration p M}

/-- The filtrations at distinct selected points are opposite and all have the same norm. -/
structure IsEqualNormOppositeFamily (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (n : ℝ) : Prop where
  opposite_pairs : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ValuedFiltration.IsOppositeFiltration (z a) (z b)
  norm : ∀ a ∈ N, radialNorm (z a) = n
omit [Infinite K] in
theorem IsEqualNormOppositeFamily.mono (h : IsEqualNormOppositeFamily N z n) (hT : T ⊆ N) : IsEqualNormOppositeFamily T z n :=
  ⟨fun a ha b hb hab ↦ h.opposite_pairs a (hT ha) b (hT hb) hab, fun a ha ↦ h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem common_norm_nonneg_of_nonempty (h : IsEqualNormOppositeFamily N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ radial_norm_nonneg _

private theorem projective_degree_objective_eq (ξ : FrobeniusFamilyFiltration p M) : CompletedFamilyFiltration.divisorDegree N z ξ = ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing v (z v) ξ - ξ.degreeDefect := rfl

open CompletedFamilyFiltration in
/-- For opposite tests at distinct points, the sum of the local pairings is bounded by the filtration degree. -/
theorem two_opposite_pairings_le_degree {a b} (hab : a ≠ b) {x y : DigitFiltration M} (h : ValuedFiltration.IsOppositeFiltration x y)
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ ≤ ξ.degreeDefect := by
  have key := two_pairings_sub_degree_le_inner p hab x y hξ
  have h0 : constantLift (IsAdmissibleReindexing.frobeniusAction K p) (0 : DigitFiltration M) = 0 := by
    rw [← radial_norm_eq_zero_iff, ← norm_completed_filtration_eval _ OnePoint.infty, eval_const_filtration, radial_norm_zero]
  rw [show x ⊞₂ y = 0 from h, h0, cone_pairing_zero_right] at key
  linarith

open CompletedFamilyFiltration in
theorem local_pairing_le_mul_norm s (x : DigitFiltration M) (ξ : FrobeniusFamilyFiltration p M) : asymptoticJetPairing s x ξ ≤ radialNorm x * radialNorm ξ :=
  (slope_pairing_le_fiber_pairing ξ s x).trans <| (le_abs_self _).trans <|
    (abs_cone_pairing_le_mul_norm x (ξ.evaluationFiber s)).trans_eq (by rw [norm_completed_filtration_eval])

open CompletedFamilyFiltration in
theorem real_filtration_degree_smul (a : ℝ≥0) (ξ : FrobeniusFamilyFiltration p M) : degreeDefect (a • ξ) = a * ξ.degreeDefect := by
  unfold degreeDefect
  rw [extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem IsEqualNormOppositeFamily.pairing_sub_le_specialized_bound (h : IsEqualNormOppositeFamily N z n) {v} (statusFlagWeight : v ∈ N) (ξ : FrobeniusFamilyFiltration p M) :
    CompletedFamilyFiltration.asymptoticJetPairing v (z v) ξ ≤ n * radialNorm ξ := h.norm v statusFlagWeight ▸ local_pairing_le_mul_norm v (z v) ξ

open Classical Finset CompletedFamilyFiltration in
private theorem IsEqualNormOppositeFamily.comparison_bound_of_compatibility (h : IsEqualNormOppositeFamily N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    radialNorm (complexPlaceFourierKernel p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * radialNorm (complexPlaceFourierKernel p N z) -
      asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) ≤ (N.card - 2) * n * radialNorm (complexPlaceFourierKernel p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * radialNorm (complexPlaceFourierKernel p N z) - asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z) := by
  have H := projective_limit_is_objective_support p N z
  have hb' := mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := add_sum_erase N (fun v ↦ asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) ha
  have h2 := add_sum_erase (N.erase a) (fun v ↦ asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z)) hb'
  have h3 := two_opposite_pairings_le_degree hab (h.opposite_pairs a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v statusFlagWeight ↦ sub_nonneg.2 (h.pairing_sub_le_specialized_bound (mem_of_mem_erase
    (mem_of_mem_erase statusFlagWeight)) _)⟩
  rw [projective_degree_objective_eq] at heq
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hb',
    card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

/-- An equal-norm opposite family with at least two points has support norm at most its common norm times the point count minus two. -/
theorem IsEqualNormOppositeFamily.support_norm_le_card_sub_two_mul (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    radialNorm (complexPlaceFourierKernel p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := common_norm_nonneg_of_nonempty h ⟨a, ha⟩
  have := h.comparison_bound_of_compatibility ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

/-- A finite-degree filtration has the given norm, saturates each local pairing, and has degree twice the squared norm. -/
structure IsOppositeFamilyExtremizer (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration M) (n : ℝ) (w : FrobeniusFamilyFiltration p M) :
    Prop where
  fin : w.HasFiniteFiltrationDegree
  norm : radialNorm w = n
  con : ∀ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing v (z v) w = n ^ 2
  dg : w.degreeDefect = 2 * n ^ 2
theorem IsOppositeFamilyExtremizer.mono (h : IsOppositeFamilyExtremizer N z n w) (hT : T ⊆ N) : IsOppositeFamilyExtremizer T z n w :=
  ⟨h.fin, h.norm, fun v statusFlagWeight ↦ h.con v (hT statusFlagWeight), h.dg⟩

/-- Evaluates the degree-adjusted pairing, which has an explicit cardinality formula on an extremizing filtration. -/
theorem IsOppositeFamilyExtremizer.degreeObjective (h : IsOppositeFamilyExtremizer N z n w) : CompletedFamilyFiltration.divisorDegree N z w = (N.card - 2) * n ^ 2 := by
  rw [projective_degree_objective_eq, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem IsOppositeFamilyExtremizer.evaluationFiber (h : IsOppositeFamilyExtremizer N z n w) {v} (statusFlagWeight : v ∈ N) (hn : radialNorm (z v) = n) :
    w.evaluationFiber v = z v := by
  have h1 := h.con v statusFlagWeight ▸ CompletedFamilyFiltration.slope_pairing_le_fiber_pairing w v (z v)
  have hd := dist_sq_eq_norm_sq_sub_pairing (w.evaluationFiber v) (z v)
  rw [CompletedFamilyFiltration.norm_completed_filtration_eval, h.norm, hn, cone_pairing_comm] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem coe_nat_sub_two_of_two_le {k} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

open Finset in
private theorem IsEqualNormOppositeFamily.level_pairing_eq_scaled_value (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : radialNorm (complexPlaceFourierKernel p N z) = (N.card - 2) * n) {v} (statusFlagWeight : v ∈ N) :
    CompletedFamilyFiltration.asymptoticJetPairing v (z v) (complexPlaceFourierKernel p N z) = n * radialNorm (complexPlaceFourierKernel p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    one_lt_card.1 (by rw [card_erase_of_mem statusFlagWeight]; omega : 1 < (N.erase v).card)
  have hMemAfterErasePair := mem_erase.2 ⟨(ne_of_mem_erase hb).symm,
    mem_erase.2 ⟨(ne_of_mem_erase ha).symm, statusFlagWeight⟩⟩
  obtain ⟨h1, h2⟩ := h.comparison_bound_of_compatibility (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have e : radialNorm (complexPlaceFourierKernel p N z) ^ 2 = (N.card - 2) * n * radialNorm (complexPlaceFourierKernel p N z) := by rw [hS]; ring
  have := (sum_eq_zero_iff_of_nonneg h2).1 (by linarith [sum_nonneg h2]) v hMemAfterErasePair
  linarith

/-- Equality in the support norm bound for an opposite family with at least three points yields an extremizing filtration. -/
theorem IsEqualNormOppositeFamily.exists_extremizer_of_support_bound (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radialNorm (complexPlaceFourierKernel p N z)) : ∃ w : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer N z n w := by
  have H := projective_limit_is_objective_support p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.support_norm_le_card_sub_two_mul (by omega)) hS
  have hDiagonalOrDecayFormula : (complexPlaceFourierKernel p N z).degreeDefect = 2 * (n * radialNorm (complexPlaceFourierKernel p N z)) := by
    have heq := H.eq
    rw [projective_degree_objective_eq, Finset.sum_congr rfl fun v statusFlagWeight ↦ h.level_pairing_eq_scaled_value h3 hnorm statusFlagWeight, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • complexPlaceFourierKernel p N z, H.fin.smul _, ?_, fun v statusFlagWeight ↦ ?_, ?_⟩
  on_goal 1 => rw [radial_norm_smul]
  on_goal 2 => rw [CompletedFamilyFiltration.completed_filtration_pairing_smul, h.level_pairing_eq_scaled_value h3 hnorm statusFlagWeight]
  on_goal 3 => rw [real_filtration_degree_smul, hDiagonalOrDecayFormula]
  all_goals rw [hnorm, NNReal.coe_inv, coe_nat_sub_two_of_two_le (by omega)]; field_simp

/-- A quadratic bound on a test filtration and a matching objective lower bound give a squared norm lower bound for the support. -/
theorem sq_mul_le_support_norm_sq {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) (c : ℝ≥0) {r : ℝ} (h₁ : radialNorm ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ CompletedFamilyFiltration.divisorDegree N z ξ) : c ^ 2 * r ≤ radialNorm (complexPlaceFourierKernel p N z) ^ 2 := by
  have H := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le (hξ.smul c)
  rw [CompletedFamilyFiltration.filtration_objective_smul, radial_norm_smul] at H
  nlinarith [sq_nonneg (dist (c • ξ) (complexPlaceFourierKernel p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

/-- For an equal-norm opposite family, the support is the extremizing filtration scaled by the point count minus two. -/
theorem IsOppositeFamilyExtremizer.projective_support_eq_smul_extremizer (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    complexPlaceFourierKernel p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((projective_limit_is_objective_support p N z).saturated_eq_of_le_of_rank_le (hw.fin.smul _) ?_).symm
  rw [CompletedFamilyFiltration.filtration_objective_smul, radial_norm_smul, hw.degreeObjective, hw.norm, coe_nat_sub_two_of_two_le h2]
  nlinarith [pow_le_pow_left₀ (radial_norm_nonneg _) (h.support_norm_le_card_sub_two_mul h2) 2]

open CompletedFamilyFiltration in
theorem IsOppositeFamilyExtremizer.upperRayWithBot (hw : IsOppositeFamilyExtremizer N z n w) {v} (statusFlagWeight : v ∈ N) (hn : radialNorm (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) η :
    (1 - θ) * conePairing w η ≤ asymptoticJetPairing v (z v) η - asymptoticJetPairing v (θ • z v) η := by
  have hShiftUpper : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_sq_eq_norm_sq_sub_pairing (θ • z v) (z v)
    rw [radial_norm_smul, hn, cone_pairing_smul_left, cone_pairing_self, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have hScaledPairingBound : asymptoticJetPairing v (θ • z v) w ≤ θ * n ^ 2 := (slope_pairing_le_fiber_pairing w v _).trans_eq <| by
    rw [hw.evaluationFiber statusFlagWeight hn, cone_pairing_smul_left, cone_pairing_self, hn]
  have hPairingEstimate := slope_pairing_difference_sqrt_bound (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v statusFlagWeight]
    nlinarith)
  rw [hdist, hw.norm] at hPairingEstimate
  exact le_of_mul_le_mul_left (by linarith) h0

open Finset in
/-- Scaling the tests by a factor at most one yields the stated upper bound for the objective in terms of the extremizer. -/
theorem IsOppositeFamilyExtremizer.scaled_tests_objective_le_extremizer (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : FrobeniusFamilyFiltration p M} (hη : η.HasFiniteFiltrationDegree) :
    CompletedFamilyFiltration.divisorDegree N (fun v ↦ θ • z v) η ≤ (N.card * θ - 2) * conePairing w η := by
  have hle := (projective_limit_is_objective_support p N z).le η hη
  rw [hw.projective_support_eq_smul_extremizer h h2, cone_pairing_smul_right, coe_nat_sub_two_of_two_le h2, cone_pairing_comm] at hle
  have hsum := sum_le_sum fun v (statusFlagWeight : v ∈ N) ↦ hw.upperRayWithBot statusFlagWeight (h.norm v statusFlagWeight) h0 hθ η
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [projective_degree_objective_eq] at hle ⊢
  nlinarith

/-- At equality in the opposite-family support bound, rescaling the tests by two divided by the point count gives a support of norm zero. -/
theorem IsEqualNormOppositeFamily.rescale_support_norm_eq_zero_of_sharp (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ radialNorm (complexPlaceFourierKernel p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    radialNorm (complexPlaceFourierKernel p N fun v ↦ θ • z v) = 0 := by
  have H := projective_limit_is_objective_support p N fun v ↦ θ • z v
  have hWitnessQuantitativeBound : CompletedFamilyFiltration.divisorDegree N (fun v ↦ θ • z v) (complexPlaceFourierKernel p N fun v ↦ θ • z v) ≤ 0 := by
    rcases (common_norm_nonneg_of_nonempty h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | hVanishing
    · obtain ⟨w, hw⟩ := h.exists_extremizer_of_support_bound h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.scaled_tests_objective_le_extremizer h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [projective_degree_objective_eq, sub_nonpos]
      exact (Finset.sum_nonpos fun v statusFlagWeight ↦ by
        simpa [radial_norm_smul, h.norm v statusFlagWeight, ← hVanishing] using
          local_pairing_le_mul_norm v (θ • z v) (complexPlaceFourierKernel p N fun v ↦ θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at hWitnessQuantitativeBound
  nlinarith [radial_norm_nonneg (complexPlaceFourierKernel p N fun v ↦ θ • z v)]

open CompletedFamilyFiltration in
/-- A nonnegative sum of test pairings with a filtration implies a nonnegative pairing of its constant family with the extremizer. -/
theorem IsOppositeFamilyExtremizer.extremizer_inner_nonneg_of_sum_nonneg (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    {y : DigitFiltration M} (hy : 0 ≤ ∑ v ∈ N, conePairing (z v) y) : 0 ≤ conePairing (constantLift _ y) w := by
  have hle := (projective_limit_is_objective_support p N z).le (constantLift (IsAdmissibleReindexing.frobeniusAction K p) y) (by simp [HasFiniteFiltrationDegree, extended_degree_const_filtration])
  rw [filtration_objective_const, hw.projective_support_eq_smul_extremizer h (by omega), cone_pairing_smul_right, coe_nat_sub_two_of_two_le (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

open CompletedFamilyFiltration Finset in
private theorem IsOppositeFamilyExtremizer.objective_box_tests_ge_of_orthogonal (hw : IsOppositeFamilyExtremizer N z n w) (h : IsEqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ divisorDegree N (fun v ↦ z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, asymptoticJetPairing v (z v ⊞₂ z' v) w :=
    sum_le_sum fun v statusFlagWeight ↦ by
      linarith [hw.con v statusFlagWeight, slope_pairing_add_le_box (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.extremizer_inner_nonneg_of_sum_nonneg h h3 (sum_eq_zero fun a ha ↦ h0 a ha v statusFlagWeight).ge]
  rw [sum_const, nsmul_eq_mul] at hsum
  rw [projective_degree_objective_eq, hw.dg]
  linarith

/-- For orthogonal families with extremizers, the squared norm of the convolved support is bounded below by the scaled sum of squared norms. -/
theorem IsOppositeFamilyExtremizer.support_box_norm_sq_ge_of_orthogonal (hw : IsOppositeFamilyExtremizer N z n w) (hw' : IsOppositeFamilyExtremizer N z' n' w') (h : IsEqualNormOppositeFamily N z n)
    (h' : IsEqualNormOppositeFamily N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ radialNorm (complexPlaceFourierKernel p N fun v ↦ z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.objective_box_tests_ge_of_orthogonal h h3 h0
  have hd' := hw'.objective_box_tests_ge_of_orthogonal (z' := z) h' h3 fun a ha b hb ↦
    (cone_pairing_comm _ _).trans (h0 b hb a ha)
  simp only [cone_box_comm (z' _)] at hd'
  have hsup := CompletedFamilyFiltration.objective_add_le_box N (fun v ↦ z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : conePairing w w' ≤ 0 := by
    have := CompletedFamilyFiltration.inner_le_eval_inner w w' a
    rwa [hw.evaluationFiber ha (h.norm a ha), hw'.evaluationFiber ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : radialNorm (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [radial_norm_sq_box, hw.norm, hw'.norm]
    linarith
  have key := sq_mul_le_support_norm_sq (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [coe_nat_sub_two_of_two_le (by omega)]; linarith)
  rwa [coe_nat_sub_two_of_two_le (by omega)] at key

end Shukta.DigitFiltrations
end
noncomputable section
namespace Shukta.DigitFiltrations
open Filter Topology MetricCone CompleteCAT0Space NNReal Classical
  SubspaceSystem Hom NormalizedCompleteValuedLattice RankedSubspaceSystem
  FiltrationUltralimitTheory IsUltrafilterTight ValuedFiltration EquivariantRankEmbedding

variable {K : Type} [Field K] {G : Type} [Group G]
def CAT0SegmentEquality {I : Type} (𝒰 : Ultrafilter I) {N : I → RankedSubspaceSystem.{0} K} (x : ∀ i, (N i).F) :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncateRange A) ≤ ε
/-- Records the subspace classes and filtration limits of a system family along an ultrafilter, with their compatibility laws. -/
structure RankedSystemUltralimit {I : Type} (𝒰 : Ultrafilter I) (N : I → RankedSubspaceSystem.{0} K) (Ω : RankedSubspaceSystem.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  ultraproduct_class_inf : ∀ ι [Fintype ι] S T, cls ι (fun i ↦ S i ⊓ T i) = cls ι S ⊓ cls ι T
  ultraproduct_class_sup : ∀ ι [Fintype ι] S T, cls ι (fun i ↦ S i ⊔ T i) = cls ι S ⊔ cls ι T
  ultraproduct_class_matrix_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i ↦ (S i).map t) = (cls ι S).map t
  ultraproduct_class_matrix_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i ↦ (S i).pullbackTensorValuation t) = (cls κ S).pullbackTensorValuation t
  cls_top_eq_top : ∀ ι [Fintype ι], cls ι (fun _ ↦ ⊤) = ⊤
  ultraproduct_class_rank : ∀ ι [Fintype ι] S, RankedSubspaceSystem.subspaceRank (cls ι S) = realUltralimit 𝒰 fun i ↦ RankedSubspaceSystem.subspaceRank (S i)
  lim : (∀ i, (N i).F) → Ω.F
  filtration_ultralimit_step_eq : ∀ x, CAT0SegmentEquality 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i ↦ (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → RankedSubspaceSystem.{0} K} {M Ω Ω' : RankedSubspaceSystem.{0} K}
/-- Every family of unit ambient rank systems admits a ranked-system ultralimit. -/
theorem exists_ranked_system_ultralimit 𝒰 (N : I → RankedSubspaceSystem.{0} K) (h : ∀ i, (N i).totalValuation = 1) :
    ∃ Ω, Nonempty (RankedSystemUltralimit 𝒰 N Ω) := by
  rcases ultralimit_order_map_compat 𝒰 N 1 (by simp [h]) with ⟨Ω, ⟨V⟩⟩
  exact ⟨Ω, @V.inducedValuation, @V.surjective_quotient_projection,
    @V.ultraproduct_class_inf, @V.ultraproduct_class_sup,
    V.ultraproduct_class_matrix_map, V.ultraproduct_class_matrix_comap,
    @V.cls_top_eq_top, @V.ultraproduct_class_rank, V.filtrationUltralimit,
    @(V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_step_eq⟩
namespace RankedSystemUltralimit
open RankPreservingSubspaceMorphism
variable (U : RankedSystemUltralimit 𝒰 N Ω) (h : ∀ i, (N i).totalValuation = 1)
theorem cls_bot_eq_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ ↦ ⊥) = ⊥ := by
  simpa using U.ultraproduct_class_matrix_map (0 : Matrix ι ι K) ⊤
include h in
/-- The given class and limit operations agree with a ranked-system ultralimit realization on subspaces and tight filtration families. -/
theorem exists_ultralimit_realization : ∃ V : RankedSubspaceSystem.LatticeUltralimit 𝒰 N Ω, (∀ ι [Fintype ι] S, V.inducedValuation S = U.cls ι S) ∧
    ∀ x, CAT0SegmentEquality 𝒰 x → V.filtrationUltralimit x = U.lim x := by
  choose p hp using exists_product_system_projection (N := fun i ↦ (N i).toSubspaceSystem)
  refine' ⟨⟨⟨fun ι _ ↦ ⟨⟨⟨fun A ↦ U.cls ι fun i ↦ (p i).app ι A, _⟩, _⟩, _, _⟩, _, _⟩,
    fun ι _ ↦ (U.surj ι).forall.2 fun S ↦ ⟨assembleSubspaces S, _⟩,
    fun ι _ S A hA ↦ _, 1, by simp [h]⟩, _, fun x hx ↦ _⟩
  rotate_right 3
  obtain rfl : A = assembleSubspaces S := Sub.ext (by simp [hA, mem_assembled_subspaces_iff])
  rotate_left 2
  ext
  rw [LatticeUltralimit.filtration_ultralimit_step_eq _ hx, U.filtration_ultralimit_step_eq x hx]
  all_goals
    intros
    simp [hp, LatticeUltralimit.inducedValuation, ultraproduct_class_rank,
      ultraproduct_class_sup, ultraproduct_class_inf, cls_top_eq_top, cls_bot_eq_bot,
      app_map_eq, ultraproduct_class_matrix_map,
      app_pullback_eq, ultraproduct_class_matrix_comap]
include U h
theorem totalValuation : Ω.totalValuation = 1 :=
  tendsto_nhds_unique (U.exists_ultralimit_realization h).choose.tendsto_total_valuation_ultralimit
    (by simp [h])
theorem ultralimit_extensionality {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    Tendsto (fun i ↦ conePairing (x i) (y i)) 𝒰 (𝓝 (conePairing (U.lim x) (U.lim y))) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  simpa [*] using (V.subspaceLatticeUltraproduct Unit).ultralimit_extensionality hx hy
theorem ultralimit_map_compatibility {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    Tendsto (fun i ↦ dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  simpa [*] using (V.subspaceLatticeUltraproduct Unit).ultralimit_map_compatibility hx hy
theorem tendsto_slope_moment_ultralimit {x} (hx : CAT0SegmentEquality 𝒰 x) : Tendsto (fun i ↦ (x i).slopeMoment) 𝒰 (𝓝 (U.lim x).slopeMoment) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  exact e x hx ▸ LatticeUltralimit.tendsto_slope_moment_ultralimit _ hx
theorem filtration_ultralimit_box {x y} (hx : CAT0SegmentEquality 𝒰 x) (hy : CAT0SegmentEquality 𝒰 y) :
    U.lim (fun i ↦ x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rcases (V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_box hx hy with ⟨ht, E⟩
  simpa [e _ ht, *] using E
theorem filtration_ultralimit_smul (t : ℝ≥0) {x} (hx : CAT0SegmentEquality 𝒰 x) : U.lim (fun i ↦ t • x i) = t • U.lim x := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rcases (V.subspaceLatticeUltraproduct Unit).filtration_ultralimit_smul hx (tendsto_const_nhds (x := t)) with ⟨hs, E⟩
  simpa [e _ hs, *] using E
theorem filtration_ultralimit_truncate (A : ℝ≥0) {x} (hx : CAT0SegmentEquality 𝒰 x) :
    U.lim (fun i ↦ (x i).truncateRange A) = (U.lim x).truncateRange A := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  rw [← e x hx, ← e _ (tight_of_eventually_bounded_support
    (.of_forall fun _ ↦ bounded_support_truncate_range _ A))]
  exact LatticeUltralimit.filtration_ultralimit_truncate _ hx A
/-- The filtration barycenter commutes with ultralimits under the tightness, law, and sequence hypotheses. -/
theorem ultralimit_comm_filtration_barycenter {x : ℕ → ∀ i, (N i).F} (hx : CAT0SegmentEquality 𝒰 (x 0)) (he : ∀ i, IsSwapInvariantSequence fun n ↦ x n i)
    (hl : ∀ n i, (x n i).slopeMeasure = (x 0 i).slopeMeasure) (hBasisEmbeddingOrPos : IsSwapInvariantSequence fun n ↦ U.lim (x n)) :
    CAT0SegmentEquality 𝒰 (fun i ↦ sequenceCenter fun n ↦ x n i) ∧
      U.lim (fun i ↦ sequenceCenter fun n ↦ x n i) = sequenceCenter fun n ↦ U.lim (x n) := by
  rcases U.exists_ultralimit_realization h with ⟨V, -, e⟩
  let W := V.subspaceLatticeUltraproduct Unit
  have lim {z} hz : IsFiltrationUltralimit W z (U.lim z) :=
    e _ hz ▸ ⟨hz, W.filtration_ultralimit_step_eq hz⟩
  have hn n := lim (tight_of_eventually_eq_slope_measure hx (.of_forall (hl n)))
  have hm n : IsFiltrationUltralimit W (fun i ↦ inductiveMean (fun k ↦ x k i) n)
      (inductiveMean (U.lim ∘ x) n) := by
    induction n
    · exact hn 0
    · rename_i n ih
      simp only [inductiveMean, geodesic_interpolate_eq_box _ _ (inv_nat_add_two_mem_unit_interval n)]
      exact (ih.smul tendsto_const_nhds).box ((hn _).smul tendsto_const_nhds)
  rcases ((hn 0).ultralimit_operation_compat.pow 2).isBoundedUnder_le with ⟨B, hB⟩
  have hb n := (eventually_map.1 hB).mono fun i hi ↦
    Real.le_sqrt_of_sq_le (((he i).dist_sq_average_center_le n).trans (div_le_div_of_nonneg_right
      (((he i).dist_sq_to_sequence_center 0).trans_le (le_trans (sub_le_self _ (sq_nonneg _)) hi)) (by positivity)))
  have hr := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  simp [← div_eq_mul_inv] at hr
  have ht :=
    of_approximation_by_tight_families fun ε hε ↦
      (hr.eventually (ge_mem_nhds hε)).exists.elim fun n hn ↦
        ⟨_, (hm n).1, (hb n).mono fun i hi ↦ by
          rw [dist_comm]
          exact hi.trans hn⟩
  exact ⟨ht, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
      le_of_tendsto ((hm n).ultralimit_map_compatibility (lim ht)) (hb n)) hr))
    hBasisEmbeddingOrPos.tendsto_defect_sequence⟩
theorem exists_equivariant_group_action (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, SubspaceSystemAction (Γ i) (N i)) :
    ∃ a : SubspaceSystemAction G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  rcases V.exists_equivariant_group_action
    (fun i ↦ { b i with }) with ⟨B, hB⟩
  let π g i : Γ i := if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  refine' ⟨⟨⟨B.hom ∘ π, _, fun g k ι _ ↦ V.surjective_quotient_projection.forall.2 _⟩,
    fun g ↦ B.subspaceRank (π g)⟩, fun g ι _ S T hT ↦ _⟩
  · simp [show π 1 = 1 by
      ext
      simp [π], B.one]
  all_goals
    intros
    simp [← e, hB]
    apply V.cls_eq_of_eventually_eq
  · filter_upwards [hΓ g, hΓ k] with i hg hk
    simp [π, hg, hk, mul_mem hg hk, ← (b i).mul]
  · filter_upwards [hT] with i ⟨hg, ht⟩
    simp [π, hg, ht]
theorem exists_ultraproduct_morphism (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, RankPreservingSubspaceMorphism M (N i)) :
    ∃ D : RankPreservingSubspaceMorphism M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).gradedTarget ι S) → D.gradedTarget ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).actOnFiltration2 x) →
        CAT0SegmentEquality 𝒰 y ∧ D.actOnFiltration2 x = U.lim y := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  refine' ⟨⟨fun ι _ ↦ ⟨fun A ↦ V.inducedValuation fun i ↦ if hi : i ∈ s then (d i hi).gradedTarget ι A else ⊥,
    _⟩, _, _, _, _, _⟩, _, fun x y hy ↦ _⟩
  unfold Monotone
  rotate_right
  have ht := tight_of_eventually_fixed_slope_measure
    (mem_of_superset hs fun i hi ↦ hy i hi ▸ rank_morphism_filtration_distribution _ x)
  refine' ⟨ht, _⟩
  ext : 2
  rw [left, U.filtration_ultralimit_step_eq _ ht]
  apply biInf_congr
  all_goals
    intros
    simp only [← inf_eq_left, DFunLike.coe, filtration_action_step2, ← V.ultraproduct_class_inf,
      ← V.ultraproduct_class_matrix_map, ← V.ultraproduct_class_matrix_comap,
      ← V.ultraproduct_class_direct_sum, ← V.cls_top_eq_top, ← e, V.ultraproduct_class_rank]
    first | apply V.cls_eq_of_eventually_eq | apply real_ultralimit_eq_of_tendsto ∘ tendsto_const_nhds.congr'
    filter_upwards [hs]
    intros
    simp [inf_eq_left, image_direct_sum_eq, image_top_eq_top, preserves_subspace_rank, map_le, le_comap, *]
  gcongr
theorem exists_rank_preserving_hom (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubspaceSystem.Hom (N i).toSubspaceSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N i) ((φ i hi).app ι S) = RankedSubspaceSystem.subspaceRank S) :
    ∃ Φ : M.toSubspaceSystem.Hom Ω.toSubspaceSystem, ∀ ι [Fintype ι] (S : M.Sub ι),
      subspaceRank (M := Ω) (Φ.app ι S) = subspaceRank S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  rcases U.exists_ultralimit_realization h with ⟨V, e, -⟩
  refine' ⟨⟨fun ι _ ↦ ⟨⟨⟨fun A ↦ V.inducedValuation fun i ↦ if hi : i ∈ s then (φ i hi).app ι A else ⊥,
    _⟩, _⟩, _, _⟩, _, _⟩, _⟩
  rotate_right
  intros
  constructor
  all_goals
    intros
    simp [← V.ultraproduct_class_sup, ← V.ultraproduct_class_inf, ← V.cls_top_eq_top,
      ← V.cls_bot_eq_bot, ← V.ultraproduct_class_matrix_map, ← V.ultraproduct_class_matrix_comap,
      ← e, V.ultraproduct_class_rank]
    first | apply V.cls_eq_of_eventually_eq | apply real_ultralimit_eq_of_tendsto ∘ tendsto_const_nhds.congr'
    filter_upwards [hs]
    intros
    simp [app_map_eq, app_pullback_eq, *]
/-- Pointwise reductions induce a reduction between ultralimits that commutes with the classes and with limits of tight filtration families. -/
theorem exists_reduction_between_ultralimits (U' : RankedSystemUltralimit 𝒰 N' Ω') (d : ∀ i, RankPreservingSubspaceMorphism (N i) (N' i)) :
    ∃ D : RankPreservingSubspaceMorphism Ω Ω',
      (∀ ι [Fintype ι] S, D.gradedTarget ι (U.cls ι S) = U'.cls ι fun i ↦ (d i).gradedTarget ι (S i)) ∧
      ∀ x, CAT0SegmentEquality 𝒰 x → D.actOnFiltration2 (U.lim x) = U'.lim fun i ↦ (d i).actOnFiltration2 (x i) := by
  rcases U.exists_ultralimit_realization h with ⟨V, c, l⟩
  rcases U'.exists_ultralimit_realization (fun i ↦ (d i).totalValuation.trans (h i)) with ⟨W, c', l'⟩
  rcases V.exists_ultraproduct_morphism W d with ⟨D, hd⟩
  refine' ⟨D, by simp [← c, ← c', hd], fun x hx ↦ _⟩
  rw [← l _ hx]
  exact (V.morphism_ultraproduct_filtration W d hd hx).trans (l' _ <|
    tight_of_eventually_eq_slope_measure hx
    (.of_forall fun i ↦ rank_morphism_filtration_distribution _ _))
end RankedSystemUltralimit
theorem CAT0SegmentEquality.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).totalValuation = 1) (hx : CAT0SegmentEquality 𝒰 x)
    (hy : CAT0SegmentEquality 𝒰 y) :
    CAT0SegmentEquality 𝒰 fun i ↦ x i ⊞₂ y i := IsUltrafilterTight.box hx hy
theorem CAT0SegmentEquality.const (x : M.F) : CAT0SegmentEquality 𝒰 (N := fun _ ↦ M) fun _ ↦ x :=
  tight_of_eventually_fixed_slope_measure EventuallyEq.rfl
theorem CAT0SegmentEquality.tight_of_eventually_eq_slope_measure {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : CAT0SegmentEquality 𝒰 x)
    (h : ∀ i, (y i).slopeMeasure = (x i).slopeMeasure) :
    CAT0SegmentEquality 𝒰 y := FiltrationUltralimitTheory.IsUltrafilterTight.tight_of_eventually_eq_slope_measure hx (.of_forall h)

/-- An equivariant extension realized by compatible ultralimits of the source and target systems. -/
structure UltralimitExtension (𝒰 : Ultrafilter I) (S T : EquivariantRankArrow K G) extends Ext S T where
  U : RankedSystemUltralimit 𝒰 (fun _ ↦ S.src.M) T.src.M
  U' : RankedSystemUltralimit 𝒰 (fun _ ↦ S.tgt.M) T.tgt.M
  source_embedding_eq_class : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ ↦ A
  target_embedding_eq_class : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ ↦ A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n ↦ (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n ↦ (S.tgt.a.hom g).app ι (A n)
  gradedTarget : ∀ ι [Fintype ι] A, T.d.gradedTarget ι (U.cls ι A) = U'.cls ι fun n ↦ S.d.gradedTarget ι (A n)
/-- Every equivariant reduction system admits an ultralimit extension. -/
theorem exists_ultralimit_extension (𝒰 : Ultrafilter I) (S : EquivariantRankArrow K G) : ∃ T, Nonempty (UltralimitExtension 𝒰 S T) := by
  have one (O : EquivariantRankedObject K G) (_ : I) := O.one
  choose Ω u using fun O ↦ exists_ranked_system_ultralimit 𝒰 _ (one O)
  let U O := (u O).some
  choose a ha using fun O ↦ (U O).exists_equivariant_group_action (one O)
    ⊤ (by simp) fun _ ↦ O.a.comp (Subgroup.subtype ⊤)
  choose Φ hf he using fun O ↦ (U O).exists_rank_preserving_hom (one O)
    _ univ_mem (fun _ _ ↦ .identityHom _) (by simp)
  simp [← funext_iff (α := I), SubspaceSystemAction.comp] at he ha
  have hb O g ι [Fintype ι] A := (ha O g ι A _ EventuallyEq.rfl).symm
  let P O := EquivariantRankedObject.mk _ (a O) ((U O).totalValuation (one O))
  let i O : EquivariantRankEmbedding O.a (a O) := ⟨Φ O, hf O, by simp [he, hb]⟩
  rcases S with ⟨X, Y, d⟩
  rcases (U X).exists_reduction_between_ultralimits (one X) (U Y)
    (fun _ ↦ d.toRankPreservingSubspaceMorphism) with ⟨D, hd, -⟩
  refine' ⟨⟨P X, P Y, D, fun g ι _ ↦ ((U X).surj ι).forall.2 _⟩,
    ⟨⟨i _, i _, _⟩, U _, U _, he _, he _, hb _, hb _, hd⟩⟩
  · simp [P, hb, hd, d.commutes_with_action]
  · intros
    ext
    simp [actOnFiltration2, EquivariantRankMorphism.actOnFiltration2, i, he, hd]
namespace UltralimitExtension
variable {S T : EquivariantRankArrow K G} (E : UltralimitExtension 𝒰 S T)
theorem source_embedding_eq_ultralimit (x) : E.i.actOnFiltration2 x = E.U.lim fun _ ↦ x := by
  ext
  rw [left, E.U.filtration_ultralimit_step_eq _ (.const x)]
  simp [actOnFiltration2, E.source_embedding_eq_class]
theorem target_embedding_eq_ultralimit (x) : E.i'.actOnFiltration2 x = E.U'.lim fun _ ↦ x := by
  ext
  rw [left, E.U'.filtration_ultralimit_step_eq _ (.const x)]
  simp [actOnFiltration2, E.target_embedding_eq_class]
theorem action_ultraproduct_filtration (g) {x} (hx : CAT0SegmentEquality 𝒰 x) :
    T.src.a.actOnFiltration2 g (E.U.lim x) = E.U.lim fun n ↦ S.src.a.actOnFiltration2 g (x n) := by
  ext
  simp [SubspaceSystemAction.actOnFiltration2, E.U.filtration_ultralimit_step_eq _ hx,
    E.U.filtration_ultralimit_step_eq _ (hx.tight_of_eventually_eq_slope_measure fun _ ↦
      map_filtration_slope_measure _ _ _),
    IsRankPreservingHom.rank_preserving_hom_app_iInf (T.src.a.subspaceRank g), E.act]
theorem reduction_comm_ultralimit {x} (hx : CAT0SegmentEquality 𝒰 x) : T.d.actOnFiltration2 (E.U.lim x) = E.U'.lim fun n ↦ S.d.actOnFiltration2 (x n) := by
  rcases E.U.exists_reduction_between_ultralimits (fun _ ↦ S.src.one) E.U'
    (fun _ ↦ S.d.toRankPreservingSubspaceMorphism) with ⟨D, hd, hl⟩
  refine .trans ?_ (hl x hx)
  ext t
  rcases E.U.surj Unit ((E.U.lim x).step t) with ⟨A, ha⟩
  simp [EquivariantRankMorphism.actOnFiltration2, ← ha, E.gradedTarget, hd]
end UltralimitExtension

end Shukta.DigitFiltrations
end
end
end
