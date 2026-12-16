module

public import NumberFieldTransfer.Nodes.ReductionErrors
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Nodes.PullbackDegrees
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import Amplification.Windows.InterpolationScales
public import RankedSubspace.Tensor.IntervalMaps
public import PolynomialFiltration.GradedSaturation
public import RankedSubspace.ConstraintRealization
public import Filtration.Partition.EntropyInputs
public import ShuktaDegree.LatticeDegrees
public import PrimeEstimate.QuarticSmoothing
public import PolynomialFiltration.GeneratedPairings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Coprime.Lemmas
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import TensorValuation.Graph.IntegralRestrictions
public import Valuation.Local.Saturation
public import PolynomialFiltration.DivisorGeneration
public import PolynomialFiltration.CompletedActions
public import ShuktaDegree.Nodes.TelescopingBudgets
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import Mathlib
public import Ultraproduct.BinaryPartitionLifts
public import Ultraproduct.RankedSystems
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.SlopeMeasures
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Filtration.Geometry.CatZeroSpaces

/-! Constructs integral transition matrices for common node levels and bounds their degree losses and affine evaluation degrees. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (transitionBasisPolynomial transitionNodeExponent transition_basis_total_exponent_eq transition_basis_poly_nat_degree_le reflect_transition_basis_polynomial coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le reflect_pair_linear reflect_pair_linear_pow reflect_pair_linear_prod_pow pair_linear_is_coprime_of_cross_ne pair_linear_not_dvd_nonzero_const interpolation_coeff_eq_zero_of_relation)

section IsTensorReducible
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem level_member_mem_earlier_node_step (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit ↦ y) ∈ (W (n - 1)).1) :
    (fun _ : Unit ↦ y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  aesop

theorem added_node_step_mem_common_level (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit ↦ y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit ↦ y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  exact SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (hW.ge p.1 n) (mem_step_of_level_le (E.z p.1) (a := (n : ℝ) * s p.1) (by grind) hy)

/-- A vector from an added node step, multiplied by its interpolation polynomial, lies in every successor node frame. -/
theorem transition_basis_vector_mem_node_frame (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit ↦ y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    polynomialCoeffVector (e + ∑ v, s v) (transitionBasisPolynomial s e (nodeRowPair E) p) y ∈ (nodeFrameSubspace E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := transition_basis_total_exponent_eq he p
  have hDerivedBoundOrVanishing : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit ↦ y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      simp_all
    have h1 := coeff_vector_mul_factor_prod_mem_frame E w hDerivedBoundOrVanishing (coeff_vector_one_mem_node_frame E w hy') (Finset.univ.erase w) (fun u ↦ nodeRowPair E u 0) (fun u ↦ 3 * s u)
    have h3 := coeff_vector_mul_node_pow_mem_frame E w (by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (nat_degree_pair_linear_pow_le _ _)
        (nat_degree_pair_linear_prod_pow_le _ _ _) |>.trans_lt (by omega))) (coeff_vector_mul_linear_pow_mem_frame E w (by
      rw [mul_one]
      exact (nat_degree_pair_linear_prod_pow_le _ _ _).trans_lt (by omega)) h1 (nodeRowPair E w 1) (transitionNodeExponent s e w - i)) i
    have hQ : pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (pairLinearPolynomial (nodeRowPair E w 1) ^ (transitionNodeExponent s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, pairLinearPolynomial (nodeRowPair E u 0) ^ (3 * s u)) * 1)) = transitionBasisPolynomial s e (nodeRowPair E) ⟨w, i⟩ := by
      simp only [transitionBasisPolynomial, nodeRowPair, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (coeff_vector_mem_frame_congr_dim E w (by grind)).1 h3
  · have hwv := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have h0 := coeff_vector_one_mem_node_frame E w (level_member_mem_earlier_node_step E hW n w (added_node_step_mem_common_level E hW n ⟨v, i⟩ hy))
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, pairLinearPolynomial (nodeRowPair E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (nat_degree_pair_linear_prod_pow_le _ _ _).trans_lt (by omega)
    have h2 := coeff_vector_mul_linear_pow_mem_frame E w hdP (coeff_vector_mul_factor_prod_mem_frame E w hDerivedBoundOrVanishing h0 ((Finset.univ.erase v).erase w) (fun u ↦ nodeRowPair E u 0)
      (fun u ↦ 3 * s u)) (nodeRowPair E v 1) (transitionNodeExponent s e v - i)
    have hInnerFactorDegreeLt : (pairLinearPolynomial (nodeRowPair E v 1) ^ (transitionNodeExponent s e v - i) * P).natDegree < 1 + T + (transitionNodeExponent s e v - i) :=
      natDegree_mul_le.trans_lt (by have := nat_degree_pair_linear_pow_le (nodeRowPair E v 1) (transitionNodeExponent s e v - i)
                                    omega)
    have h4 := coeff_vector_mul_node_pow_mem_frame E w (natDegree_mul_le.trans_lt (by have := nat_degree_pair_linear_pow_le (nodeRowPair E v 0) i
                                                                                      omega)) (coeff_vector_mul_linear_pow_mem_frame E w hInnerFactorDegreeLt h2 (nodeRowPair E v 0) i) (3 * s w)
    have hQ : pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (pairLinearPolynomial (nodeRowPair E v 0) ^ (i : ℕ) *
        (pairLinearPolynomial (nodeRowPair E v 1) ^ (transitionNodeExponent s e v - i) * P)) = transitionBasisPolynomial s e (nodeRowPair E) ⟨v, i⟩ := by
      rw [hP, transitionBasisPolynomial, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u ↦ pairLinearPolynomial (nodeRowPair E u 0) ^ (3 * s u)) hwv]
      simp only [nodeRowPair]
      ring
    have hT' :=
      Finset.sum_erase_add _ (fun u ↦ 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by grind] at h4
    exact (coeff_vector_mem_frame_congr_dim E w (by grind)).1 h4

/-- The image of the common level subspace together with the added node steps lies in the successor common level subspace. -/
theorem transition_image_le_succ_common_level (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubspaceSystem.Sub.map (levelTransitionMatrix E s e) (SubspaceSystem.Sub.degree_direct_sum_of_generated (commonLevelSubspace E s n e)
      (PolynomialFiltrations.coordinateProduct fun p ↦ (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      commonLevelSubspace E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w ↦ ?_
  rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_transition_matrix_eq_block_sum]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ ↦ ?_)
  · have h1 := hx.1
    rw [← common_level_pullback_factor_prod_eq E s n e] at h1
    exact SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (iInf_le (fun v ↦ nodeFrameSubspace E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (SubspaceSystem.Sub.mem_subspace_pullback.1 h1)
  · exact transition_basis_vector_mem_node_frame E hW n he p ((PolynomialFiltrations.mem_coordinate_product_iff _ _).1 hx.2 p) w

end IsTensorReducible

section Values
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem mem_common_level_subspace_iff {n : ℤ} {e} {x} :
    x ∈ (commonLevelSubspace E s n e).1 ↔ ∀ v, x ∈ (nodeFrameSubspace E v (n * s v) e).1 := by
  rw [commonLevelSubspace, ← Finset.inf_univ_eq_iInf, SubspaceSystem.Sub.coe_subspace_finset_inf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

/-- The transition matrix maps the direct sum of the common level subspace and added node steps onto the successor common level subspace. -/
theorem transition_image_eq_succ_common_level (h₀ : E.IsOffDivisor (0, 1)) (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubspaceSystem.Sub.map (levelTransitionMatrix E s e) (SubspaceSystem.Sub.degree_direct_sum_of_generated (commonLevelSubspace E s n e)
      (PolynomialFiltrations.coordinateProduct fun p ↦ (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      commonLevelSubspace E s (n + 1) (e + ∑ v, s v) := by
  have hle := transition_image_le_succ_common_level E hW n he
  have hKernelCondition : ∀ S : h.W.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (levelTransitionMatrix E s e) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (SubspaceSystem.Sub.subspace_le_iff_coe_le.2 fun x hx ↦ ?_)
    have h2 : generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x = 0 := by
      simp_all
    rw [transition_matrix_action_eq_zero_imp E h₀ he h2]
    simp
  exact hle.lt_or_eq.resolve_left fun hlt ↦ absurd (RankedSubspaceSystem.strictMono_subspace_rank hlt) (not_lt.2 (by
    refine (common_level_succ_rank_le E s n e).trans (le_of_eq ?_)
    have hActionCompatibility := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (levelTransitionMatrix E s e) (SubspaceSystem.Sub.degree_direct_sum_of_generated (commonLevelSubspace E s n e)
      (PolynomialFiltrations.coordinateProduct fun p ↦ (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [hKernelCondition, RankedSubspaceSystem.subspace_rank_bot, add_zero] at hActionCompatibility
    rw [← hActionCompatibility, RankedSubspaceSystem.subspace_rank_direct_sum, PolynomialFiltrations.rank_coordinate_product_eq_sum, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦
      (Fin.sum_univ_eq_sum_range (fun i ↦ RankedSubspaceSystem.subspaceRank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm))

theorem action_eval_zero_eq_first_coord {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    generated_subspace_action h.W.M.W (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) x = fun _ ↦ x ⟨0, he⟩ := by
  funext u
  rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨0, he⟩]
  · simp [PolynomialFiltrations.homogeneousEvaluationMatrix]
  · intro j _ hj
    have := fun h ↦ hj (Fin.ext h)
    simp [PolynomialFiltrations.homogeneousEvaluationMatrix, zero_pow this]
  simp

theorem action_poly_mul_first_coord (Q : L[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → h.W.M.W) :
    generated_subspace_action h.W.M.W (PolynomialFiltrations.polynomialMulMatrix Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨0, he⟩]
  · simp [PolynomialFiltrations.polynomialMulMatrix]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := by aesop
    simp [PolynomialFiltrations.polynomialMulMatrix, hj0]
  simp

theorem transition_poly_const_ne_zero (h₀ : E.IsOffDivisor (0, 1)) : (levelTransitionPolynomial E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, levelTransitionPolynomial, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ ↦ by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using node_first_row_const_ne_zero E h₀ v)

/-- Multiplying a vector in the preceding common level by the square of the transition polynomial puts it in the coefficient common level subspace. -/
theorem transition_poly_sq_vector_mem_level (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y}
    (hy : (fun _ : Unit ↦ y) ∈ (W (n - 1)).1) : polynomialCoeffVector e (levelTransitionPolynomial E s ^ 2) y ∈ (commonLevelSubspace E s n e).1 := by
  rw [mem_common_level_subspace_iff]
  intro w
  have hw := Finset.mem_univ w
  have h1 := coeff_vector_mul_factor_prod_mem_frame E w (by simp) (coeff_vector_one_mem_node_frame E w (level_member_mem_earlier_node_step E hW n w hy)) (Finset.univ.erase w) (fun u ↦ nodeRowPair E u 0) (fun u ↦ s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, pairLinearPolynomial (nodeRowPair E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (nat_degree_pair_linear_prod_pow_le _ _ _).trans_lt (by omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u ↦ s u * 2) hw, Finset.sum_mul]
  have h3 := coeff_vector_mul_linear_pow_mem_frame E w (natDegree_mul_le.trans_lt (by have := nat_degree_pair_linear_pow_le (E.g w 0 0, E.g w 0 1) (s w * 2)
                                                                                      omega)) (coeff_vector_mul_node_pow_mem_frame E w hdP h1 (s w * 2)) ((0 : L), (1 : L)) (e - 1 - 2 * ∑ v, s v)
  have hQ : pairLinearPolynomial ((0 : L), (1 : L)) ^ (e - 1 - 2 * ∑ v, s v) * (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      levelTransitionPolynomial E s ^ 2 := by
    have e1 : pairLinearPolynomial ((0 : L), (1 : L)) = 1 := by simp [pairLinearPolynomial]
    rw [e1, one_pow, one_mul, hP, mul_one, transition_poly_eq_prod_row_factors,
      ← Finset.mul_prod_erase Finset.univ (fun u ↦ pairLinearPolynomial (nodeRowPair E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by grind] at h3
  exact (coeff_vector_mem_frame_congr_dim E w (by omega)).1 h3

/-- The preceding common level subspace lies in the zero-evaluation image of the coefficient common level subspace. -/
theorem common_level_le_zero_eval_image (h₀ : E.IsOffDivisor (0, 1)) (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) (commonLevelSubspace E s n e) := by
  have hc : (levelTransitionPolynomial E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (transition_poly_const_ne_zero E h₀) (transition_poly_const_ne_zero E h₀)
  intro y hy
  refine SubspaceSystem.Sub.mem_subspace_map.2 ⟨((levelTransitionPolynomial E s ^ 2).coeff 0)⁻¹ • polynomialCoeffVector e (levelTransitionPolynomial E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (transition_poly_sq_vector_mem_level E hW n he hy), ?_⟩
  rw [map_smul, action_eval_zero_eq_first_coord (by omega)]
  funext u
  simp [polynomialCoeffVector, smul_smul, inv_mul_cancel₀ hc]

end Values

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelSubspaceEstimates
namespace LevelEvaluationStability
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The zero-evaluation image of a common level subspace stays constant across a level transition with the matching dimension increase. -/
theorem zero_eval_common_level_succ_eq (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + ∑ v, s v)) (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) (commonLevelSubspace E s n e) := by
  have he0 : 0 < e := by omega
  have hScalarNeZero : 0 < e + ∑ v, s v := by omega
  have hc := LevelTransitionMatrices.transition_poly_const_ne_zero E h₀ (s := s)
  apply le_antisymm
  · rw [← LevelTransitionMatrices.transition_image_eq_succ_common_level E h₀ hW n he, SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro z hz
    rw [SubspaceSystem.Sub.mem_subspace_pullback, generated_subspace_action_mul, LevelTransitionMatrices.action_transition_matrix_eq_block_sum, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ ↦ ?_)
    · rw [LevelTransitionMatrices.action_eval_zero_eq_first_coord hScalarNeZero, LevelTransitionMatrices.action_poly_mul_first_coord _ he0 hScalarNeZero]
      refine SubspaceSystem.Sub.mem_subspace_map.2 ⟨(LevelTransitionMatrices.levelTransitionPolynomial E s).coeff 0 • (fun j ↦ z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, LevelTransitionMatrices.action_eval_zero_eq_first_coord he0]
      rfl
    · have hm := Submodule.smul_mem _ ((LinearFactorInterpolation.transitionBasisPolynomial s e (LevelTransitionMatrices.nodeRowPair E) p).coeff 0)
        (SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (LevelTransitionMatrices.common_level_le_zero_eval_image E h₀ hW n he) (LevelTransitionMatrices.added_node_step_mem_common_level E hW n p ((PolynomialFiltrations.mem_coordinate_product_iff _ _).1 hz.2 p)))
      rw [LevelTransitionMatrices.action_eval_zero_eq_first_coord hScalarNeZero]
      simpa
  · rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    have h1 := hx
    rw [← LevelTransitionMatrices.common_level_pullback_factor_prod_eq E s n e] at h1
    refine SubspaceSystem.Sub.mem_subspace_map.2 ⟨((LevelTransitionMatrices.levelTransitionPolynomial E s).coeff 0)⁻¹ •
        generated_subspace_action h.W.M.W (PolynomialFiltrations.polynomialMulMatrix (LevelTransitionMatrices.levelTransitionPolynomial E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (SubspaceSystem.Sub.mem_subspace_pullback.1 h1), ?_⟩
    rw [map_smul, LevelTransitionMatrices.action_eval_zero_eq_first_coord hScalarNeZero, LevelTransitionMatrices.action_eval_zero_eq_first_coord he0,
      LevelTransitionMatrices.action_poly_mul_first_coord _ he0 hScalarNeZero]
    aesop

end LevelEvaluationStability
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The zero-evaluation image of a common level subspace equals the evaluation filtration step indexed by the scaled level and coefficient dimension. -/
theorem zero_eval_common_level_eq_step (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.IsCommonLevelSubspaceFamily E s W) {N : ℕ} (hN : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) (commonLevelSubspace E s ((N : ℤ) - t) e) =
        (E.evaluationFiber (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (RescaledNodeRadii.zero_eval_step_eq_common_level_image E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have statusFlagWeight := LevelEvaluationStability.zero_eval_common_level_succ_eq E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    grind

/-- A bound on coefficient-cut losses controls the larger common level degree by a block of evaluation step degrees and the smaller common level degree. -/
theorem common_level_degree_le_eval_steps {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.IsGeneratedSubspace G →
      h.normalizedLevelObjective G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) + h.normalizedLevelObjective (monomialTailSubspace h q G))
    (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.IsCommonLevelSubspaceFamily E s W)
    {N : ℕ} (hN : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (N * s v)) (t : ℕ) :
    h.normalizedLevelObjective (commonLevelSubspace E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.normalizedLevelObjective ((E.evaluationFiber (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.normalizedLevelObjective (commonLevelSubspace E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (is_generated_common_level_subspace E s ((N : ℤ) - t) (3 * sg + 1))
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have hWitnessQuantitativeBound : h.normalizedLevelObjective (monomialTailSubspace h sg (commonLevelSubspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalizedLevelObjective (commonLevelSubspace E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [(monomial_tail_common_level_eq E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)), h3]
  have hgr : ∀ i ∈ Finset.range sg, h.normalizedLevelObjective (localAssociatedGradedSubspace h i (commonLevelSubspace E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalizedLevelObjective ((E.evaluationFiber (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [localAssociatedGradedSubspace, (monomial_tail_common_level_eq E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)), to_field_tensor_functional_zero, (zero_eval_common_level_eq_step E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega))]
    congr 3
    grind
  simp_all

end LevelSubspaceEstimates
end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- After an injective integral matrix map, the number field degree gap is bounded below by the original gap minus rank-weighted height and dimension errors. -/
theorem field_degree_gap_le_injective_image_gap {S S' : h.W.M.Sub κ} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (restrictScalarsMatrix h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (hIntegerMatrixEntryBound : HasBoundedRatMatrixEntries (castIntMatrix ℚ (restrictScalarsMatrix h.ω g)) N) :
    h.normalizedLevelObjective S - h.normalizedLevelObjective S' - (RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank S') * Real.log N -
        3 * mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.normalizedLevelObjective (S.map (toF g)) - h.normalizedLevelObjective (S'.map (toF g)) := by
  have hImageSetIdentity : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = ArithmeticShukta.integerMatrixSubspaceImage (restrictScalarsMatrix h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]
  have key := degree_gap_le_injective_int_image_gap h.deg (h.is_generated_restriction_image S hS) (h.is_generated_restriction_image S' hS') (OrderHomClass.mono (h.e κ) hle)
    (restrictScalarsMatrix h.ω g) hg hN hIntegerMatrixEntryBound
  rw [h.restriction_embedding_rank, h.restriction_embedding_rank, Fintype.card_prod, Fintype.card_prod] at key
  have hSideCondition := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by positivity
  have hLogarithmicErrorBound : mulLogTwiceNat (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold mulLogTwiceNat
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · simp_all
    · have hReindexedWeightCondition : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [hLogarithmicErrorBound] at key
  unfold normalizedLevelObjective
  rw [hImageSetIdentity S, hImageSetIdentity S']
  have hLocalDivisibility := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * RankedSubspaceSystem.subspaceRank S - Fintype.card h.D * RankedSubspaceSystem.subspaceRank S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (mulLogTwiceNat (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := hLocalDivisibility
    _ = _ := by ring

end Ext

end ShuktaAnalysis.Field
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelTransitionDegrees
open LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

theorem is_generated_subspace_direct_sum {κ κ'} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') : h.W.IsGeneratedSubspace (S.degree_direct_sum_of_generated S') := SubspaceSystem.IsGeneratedSubspace.degree_direct_sum_of_generated hS hS'

theorem is_generated_box_subspace {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.IsGeneratedSubspace (U j)) :
    h.W.IsGeneratedSubspace (PolynomialFiltrations.coordinateProduct U) := PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product hU

theorem is_generated_subspace_pow {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.IsGeneratedSubspace U) :
    h.W.IsGeneratedSubspace (SubspaceSystem.Sub.pow κ U) := by
  rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
  exact PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ hU

/-- An injective square integral matrix preserves the degree of a coordinate power of a generated unit subspace. -/
theorem field_degree_map_pow_eq_of_injective {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (RoutingWitnessArray : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (restrictScalarsMatrix h.ω RoutingWitnessArray).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.IsGeneratedSubspace U) :
    h.normalizedLevelObjective ((SubspaceSystem.Sub.pow κ U).map (toF RoutingWitnessArray)) = h.normalizedLevelObjective (SubspaceSystem.Sub.pow κ U) := by
  classical
  have hO : Function.Injective RoutingWitnessArray.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (restrictScalarsMatrix h.ω RoutingWitnessArray).mulVec x p = h.ω.repr (RoutingWitnessArray.mulVec (fun i ↦ ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, restrictScalarsMatrix, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i ↦ ∑ c, (fun q ↦ h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have statusFlagWeight : (restrictScalarsMatrix h.ω RoutingWitnessArray).mulVec (fun q ↦ h.ω.repr (y q.1) q.2) =
        (restrictScalarsMatrix h.ω RoutingWitnessArray).mulVec (fun q ↦ h.ω.repr (z q.1) q.2) := by
      aesop
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c ↦ ?_)
    exact congrFun (hinj statusFlagWeight) (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := RoutingWitnessArray.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = RoutingWitnessArray.mulVec (fun i ↦ w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, id]
      exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
    rw [h1, h1] at hyz
    funext j
    simpa using congrFun (hO hyz) (e.symm j)
  have hMatrixDetNeZero : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hComponentIdentity, statusFlagWeight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hComponentIdentity (hG' (by simp_all))
  have hDeterminantCastCondition : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    aesop
  have hChangeOfBasisEq : toF (𝔽 := L) RoutingWitnessArray = (toF (𝔽 := L) G').submatrix id e := by
    aesop
  have hright : toF (𝔽 := L) RoutingWitnessArray * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    simp_all
  rw [(SubspaceSystem.Sub.matrix_map_pow_of_right_inverse hright U), ← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow, ← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow,
    h.toExt.field_degree_box_eq_sum _ fun _ ↦ hU, h.toExt.field_degree_box_eq_sum _ fun _ ↦ hU]
  simp_all

theorem symm_power_matrix_mul_inv (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    PolynomialFiltrations.homogeneousSubstitutionMatrix g e * PolynomialFiltrations.homogeneousSubstitutionMatrix g⁻¹ e = 1 := by
  rw [← PolynomialFiltrations.homogeneous_substitution_matrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), PolynomialFiltrations.homogeneous_substitution_matrix_one]

theorem node_matrix_det_ne_zero (E : h.IntegralNumberFieldNodeFamily k) v : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  simp

theorem subspace_pow_le_node_frame (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) (e : ℕ) {U}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : SubspaceSystem.Sub.pow (Fin e) U ≤ nodeFrameSubspace E v a e := by
  rw [← SubspaceSystem.Sub.matrix_map_pow_of_right_inverse (symm_power_matrix_mul_inv (E.g v) (node_matrix_det_ne_zero E v) e) U]
  refine SubspaceSystem.Sub.subspace_map_mono _ ?_
  rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
  exact PolynomialFiltrations.coordinate_product_mono hU

/-- The coordinate power of a later common level lies in the direct sum of the current coefficient subspace and the steps added at the transition. -/
theorem level_pow_le_transition_source (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) :
    SubspaceSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (commonLevelSubspace E s n (2 * ∑ v, s v + 1)).degree_direct_sum_of_generated
        (PolynomialFiltrations.coordinateProduct fun p ↦ (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [SubspaceSystem.Sub.subspace_pow_sum]
  refine SubspaceSystem.Sub.generated_direct_sum_mono (le_iInf fun v ↦ subspace_pow_le_node_frame E v _ _ fun i ↦ ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    exact h1.trans (h2.trans ((E.z v).anti (by simp)))
  · rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
    refine PolynomialFiltrations.coordinate_product_mono fun p ↦ ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    simp

end LevelTransitionDegrees
end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.LevelTransitionDegrees.CommonLevelRankBounds
open Shukta MetricCone DigitFiltrations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The rank of the common level subspace is bounded by its coefficient dimension times the rank of the earlier common level. -/
theorem common_level_rank_le_scaled_rank (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W}
    (hW : h.IsCommonLevelSubspaceFamily E s W) (hk : 1 ≤ k) (n : ℤ) :
    RankedSubspaceSystem.subspaceRank (LevelSubspaceEstimates.commonLevelSubspace E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
  classical
  have hPrimaryStepRepresentation : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      RankedSubspaceSystem.subspaceRank ((E.z v).step ((m : ℝ) * s v - i)) ≤ RankedSubspaceSystem.subspaceRank (W (m - 2)) := by
    intro v m i hi
    apply RankedSubspaceSystem.subspace_rank_mono
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by gcongr
      grind
    have h2 := hW.ge v (m - 1)
    grind
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), RankedSubspaceSystem.subspaceRank ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc ∑ i ∈ Finset.range (s v), RankedSubspaceSystem.subspaceRank ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (hPrimaryStepRepresentation v m i (Finset.mem_range.mp hi)).trans (RankedSubspaceSystem.subspace_rank_mono (hW.anti (by omega)))
      _ = (s v : ℝ) * RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
          simp
  have hbot : RankedSubspaceSystem.subspaceRank (LevelSubspaceEstimates.commonLevelSubspace E s (n - 2) 1) ≤ RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    refine (RankedSubspaceSystem.subspace_rank_mono (iInf_le _ v0)).trans ?_
    unfold LevelSubspaceEstimates.nodeFrameSubspace
    rw [PolynomialFiltrations.GradedMatrixCalculus.rank_matrix_map_of_trivial_kernel (PolynomialFiltrations.GradedMatrixCalculus.pullback_bot_of_det_ne (PolynomialFiltrations.homogeneous_substitution_det_ne_zero (E.det v0) 1)), PolynomialFiltrations.rank_coordinate_product_eq_sum,
      Fin.sum_univ_one]
    apply RankedSubspaceSystem.subspace_rank_mono
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    simp_all
  have h1 := LevelSubspaceEstimates.LevelTransitionMatrices.common_level_succ_rank_le E s (n - 1) (∑ v, s v + 1)
  have h2 := LevelSubspaceEstimates.LevelTransitionMatrices.common_level_succ_rank_le E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end ShuktaAnalysis.Field.LevelTransitionDegrees.CommonLevelRankBounds
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelTransitionDegrees
open LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The rank of the transition source is at most its dimension times the rank of the earlier common level. -/
theorem transition_source_rank_le_scaled_rank (hk : 1 ≤ k) (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) :
    RankedSubspaceSystem.subspaceRank ((commonLevelSubspace E s n (2 * ∑ v, s v + 1)).degree_direct_sum_of_generated
        (PolynomialFiltrations.coordinateProduct fun p : (Σ v, Fin (s v)) ↦ (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
  have hPrimaryStepRepresentation : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [RankedSubspaceSystem.subspace_rank_direct_sum, PolynomialFiltrations.rank_coordinate_product_eq_sum]
  have h1 := CommonLevelRankBounds.common_level_rank_le_scaled_rank E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), RankedSubspaceSystem.subspaceRank ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), RankedSubspaceSystem.subspaceRank (W (n - 3)) :=
    Finset.sum_le_sum fun p _ ↦ RankedSubspaceSystem.subspace_rank_mono (hPrimaryStepRepresentation p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), RankedSubspaceSystem.subspaceRank (W (n - 3)) = (∑ v, s v : ℕ) * RankedSubspaceSystem.subspaceRank (W (n - 3)) := by
    simp
  grind

end LevelTransitionDegrees
namespace TransitionCoefficientHeights
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

/-- Each coefficient house is bounded by the height raised to the total exponent times the corresponding binomial coefficient. -/
def HasBinomialHouseBound (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem field_house_one_eq : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by simp
    _ = 1 := by rw [house_pow, pow_zero]

theorem house_zero_for_binomial_bound : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simp_all

theorem binomial_house_bound_one (H : ℝ) : HasBinomialHouseBound H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [field_house_one_eq]
  · simp [coeff_one, house_zero_for_binomial_bound]

theorem binomial_house_bound_mul {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : HasBinomialHouseBound H a p) (hq : HasBinomialHouseBound H b q) :
    HasBinomialHouseBound H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ ↦ (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        grind

theorem binomial_house_bound_pow {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : HasBinomialHouseBound H a p) : HasBinomialHouseBound H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using binomial_house_bound_one (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact binomial_house_bound_mul hH ih hp

theorem binomial_house_bound_finset_prod {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, HasBinomialHouseBound H (a i) (f i)) : HasBinomialHouseBound H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using binomial_house_bound_one (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact binomial_house_bound_mul hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem binomial_house_bound_linear {H} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : HasBinomialHouseBound H 1 (pairLinearPolynomial x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [pairLinearPolynomial] using h2
  · simpa [pairLinearPolynomial] using h1
  · simp [pairLinearPolynomial, house_zero_for_binomial_bound, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem house_coeff_le_of_binomial_bound {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : HasBinomialHouseBound H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section integralTransitionCoefficients
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- Returns the two integral coefficients of a row of a number field node matrix. -/
def numberFieldIntegralNodeRow (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.integralNodeMatrices v a 0, E.integralNodeMatrices v a 1)

/-- Forms the level-transition matrix over the ring of integers using the integral node rows. -/
def integralLevelTransitionMatrix (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c ↦
  Sum.elim (fun j : Fin e ↦ ((∏ v, pairLinearPolynomial (numberFieldIntegralNodeRow E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p ↦ (LinearFactorInterpolation.transitionBasisPolynomial s e (numberFieldIntegralNodeRow E) p).coeff r) c

theorem local_size_eq (E : h.IntegralNumberFieldNodeFamily k) v a b : E.g v a b = algebraMap (𝓞 L) L (E.integralNodeMatrices v a b) := by
  rw [E.cast v]
  rfl

theorem map_pair_linear_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (pairLinearPolynomial x).map f = pairLinearPolynomial (f x.1, f x.2) := by
  simp [pairLinearPolynomial]

theorem map_transition_basis_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (LinearFactorInterpolation.transitionBasisPolynomial s e q p).map f = LinearFactorInterpolation.transitionBasisPolynomial s e (fun v a ↦ (f (q v a).1, f (q v a).2)) p := by
  simp [LinearFactorInterpolation.transitionBasisPolynomial, Polynomial.map_pow, Polynomial.map_prod, map_pair_linear_polynomial]

theorem node_row_pair_eq_integral_cast (E : h.IntegralNumberFieldNodeFamily k) :
    LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair E = fun v a ↦ (algebraMap (𝓞 L) L (numberFieldIntegralNodeRow E v a).1, algebraMap (𝓞 L) L (numberFieldIntegralNodeRow E v a).2) := by
  funext v a
  simp [LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair, numberFieldIntegralNodeRow, local_size_eq]

theorem to_field_integral_transition_matrix (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (e : ℕ) :
    toF (integralLevelTransitionMatrix E s e) = LevelSubspaceEstimates.LevelTransitionMatrices.levelTransitionMatrix E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, pairLinearPolynomial (numberFieldIntegralNodeRow E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (LevelSubspaceEstimates.LevelTransitionMatrices.levelTransitionPolynomial E s * X ^ (j : ℕ)).coeff r
    rw [← coeff_map, LevelSubspaceEstimates.LevelTransitionMatrices.transition_poly_eq_prod_row_factors, node_row_pair_eq_integral_cast]
    simp [Polynomial.map_mul, Polynomial.map_prod, map_pair_linear_polynomial, map_X]
  · show algebraMap (𝓞 L) L ((LinearFactorInterpolation.transitionBasisPolynomial s e (numberFieldIntegralNodeRow E) p).coeff r) =
      (LinearFactorInterpolation.transitionBasisPolynomial s e (LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair E) p).coeff r
    rw [← coeff_map, map_transition_basis_polynomial, node_row_pair_eq_integral_cast]

/-- The house of each transition matrix entry is bounded by twice the node height raised to the transition degree. -/
theorem house_transition_matrix_entry_le (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (LevelSubspaceEstimates.LevelTransitionMatrices.levelTransitionMatrix E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have hOriginOrSign : (0 : ℝ) ≤ E.H := by simp
  have hWeightedIntegrandEstimate : ∀ v a, HasBinomialHouseBound (E.H : ℝ) 1 (pairLinearPolynomial (LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair E v a)) := by
    intro v a
    refine binomial_house_bound_linear ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [local_size_eq]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [local_size_eq]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((LevelSubspaceEstimates.LevelTransitionMatrices.levelTransitionPolynomial E s * X ^ (j : ℕ)).coeff r) ≤ _
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (house_coeff_le_of_binomial_bound hOriginOrSign (by
      rw [LevelSubspaceEstimates.LevelTransitionMatrices.transition_poly_eq_prod_row_factors]
      have := binomial_house_bound_finset_prod hOriginOrSign Finset.univ (fun v ↦ s v * 1)
        (fun v ↦ pairLinearPolynomial (LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair E v 0) ^ s v) (fun v _ ↦ binomial_house_bound_pow hOriginOrSign (s v) (hWeightedIntegrandEstimate v 0))
      simpa using this) _).trans (pow_le_pow_right₀ (by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith) (by omega))
    · rw [house_zero_for_binomial_bound]
      positivity
  · have hc := binomial_house_bound_mul hOriginOrSign (binomial_house_bound_mul hOriginOrSign (binomial_house_bound_pow hOriginOrSign (p.2 : ℕ) (hWeightedIntegrandEstimate p.1 0))
      (binomial_house_bound_pow hOriginOrSign (LinearFactorInterpolation.transitionNodeExponent s e p.1 - p.2) (hWeightedIntegrandEstimate p.1 1)))
      (binomial_house_bound_finset_prod hOriginOrSign (Finset.univ.erase p.1) (fun u ↦ 3 * s u * 1)
        (fun u ↦ pairLinearPolynomial (LevelSubspaceEstimates.LevelTransitionMatrices.nodeRowPair E u 0) ^ (3 * s u)) fun u _ ↦ binomial_house_bound_pow hOriginOrSign _ (hWeightedIntegrandEstimate u 0))
    simp at hc
    rw [LinearFactorInterpolation.transition_basis_total_exponent_eq he p] at hc
    exact house_coeff_le_of_binomial_bound hOriginOrSign hc _

theorem integral_transition_mul_vec_injective (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (integralLevelTransitionMatrix E s e).mulVec := by
  intro x y hxy
  have hd : (integralLevelTransitionMatrix E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 := LevelSubspaceEstimates.LevelTransitionMatrices.transition_matrix_mul_vec_eq_zero_imp E h₀ he (by
    rw [← to_field_integral_transition_matrix]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (integralLevelTransitionMatrix E s e) (x - y) r
    aesop)
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simp_all)

end integralTransitionCoefficients

end TransitionCoefficientHeights

namespace LevelSubspaceEstimates
open TransitionCoefficientHeights NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- There exists an integral matrix with injective restriction of scalars and bounded entries that maps the transition source onto the successor level. -/
theorem exists_bounded_injective_level_transition : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.IsCommonLevelSubspaceFamily E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ RoutingWitnessArray : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (restrictScalarsMatrix h.ω RoutingWitnessArray).mulVec ∧
        HasBoundedRatMatrixEntries (castIntMatrix ℚ (restrictScalarsMatrix h.ω RoutingWitnessArray)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((commonLevelSubspace E s n e).degree_direct_sum_of_generated (PolynomialFiltrations.coordinateProduct fun p ↦
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF RoutingWitnessArray) =
          commonLevelSubspace E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, hPiCoordMap⟩ := exists_integral_basis_coord_bound h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨integralLevelTransitionMatrix E s e, restrict_scalars_mulVec_injective h.ω (integral_transition_mul_vec_injective E h₀ he), ?_, ?_⟩
  · intro p q
    refine (hPiCoordMap _ _).trans ?_
    have hg : house ((integralLevelTransitionMatrix E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (to_field_integral_transition_matrix E s e) p.1) q.1
      simp at this
      have hx : ((integralLevelTransitionMatrix E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (integralLevelTransitionMatrix E s e p.1 q.1) := rfl
      rw [hx, this]
      exact house_transition_matrix_entry_le E he p.1 q.1
    have hw :=
      Finset.single_le_sum (f := fun d ↦ house ((h.ω d : 𝓞 L) : L)) (fun d _ ↦ house_nonneg _)
        (Finset.mem_univ q.2)
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((integralLevelTransitionMatrix E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))) hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast
                  ring
  · rw [to_field_integral_transition_matrix]
    have hPrimaryStepRepresentation : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := by simp
    simp only [hPrimaryStepRepresentation]
    exact LevelTransitionMatrices.transition_image_eq_succ_common_level E h₀ hW n he

end LevelSubspaceEstimates

namespace LevelTransitionDegrees

alias exists_bounded_injective_level_transition := LevelSubspaceEstimates.exists_bounded_injective_level_transition

end LevelTransitionDegrees
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The successor common level degree bounds the source degree minus errors controlled by the rank drop, node height, and total scale. -/
theorem exists_level_transition_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.IsCommonLevelSubspaceFamily E s W → ∀ n : ℤ,
      h.normalizedLevelObjective (commonLevelSubspace E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (RankedSubspaceSystem.subspaceRank (W (n - 3)) - RankedSubspaceSystem.subspaceRank (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.normalizedLevelObjective (commonLevelSubspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, hMajorantConstantLower, hBoundedTransitionExistence⟩ := LevelTransitionDegrees.exists_bounded_injective_level_transition (h := h)
  have hLogLowerBound : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set basisIndexDecidableEq : ℝ := Real.log (Fintype.card h.D) with hSeparatingWitness
  have ha0 := div_nonneg (Real.log_natCast_nonneg C) hLogLowerBound.le
  have hD0 : 0 ≤ basisIndexDecidableEq := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * basisIndexDecidableEq, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨RoutingWitnessArray, hinj, hN, hMellinTermsMeasurable⟩ := hBoundedTransitionExistence hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have hTotalWeightGeOne :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ ↦ Nat.zero_le (s v)) (Finset.mem_univ _))
  have hSizeComparedToOne := E.one_le
  set Z := PolynomialFiltrations.coordinateProduct fun p : (Σ v, Fin (s v)) ↦ (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with integerNodeProjectiveConv
  have hAuxiliarySubspaceCondition : h.W.IsGeneratedSubspace Z := LevelTransitionDegrees.is_generated_box_subspace fun p ↦ (E.fin p.1).2 _
  have hSourceLevelGenerated := is_generated_common_level_subspace E s n (2 * ∑ v, s v + 1)
  have hScaledSizeLeWidth := LevelTransitionDegrees.is_generated_subspace_direct_sum hSourceLevelGenerated hAuxiliarySubspaceCondition
  have hCommonLevelPowerGenerated : h.W.IsGeneratedSubspace (SubspaceSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    LevelTransitionDegrees.is_generated_subspace_pow (hW.word _)
  have hle := LevelTransitionDegrees.level_pow_le_transition_source E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    by bound
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp
  have hrel := h.toExt.field_degree_gap_le_injective_image_gap hScaledSizeLeWidth hCommonLevelPowerGenerated hle RoutingWitnessArray hinj hN1 hN
  rw [hMellinTermsMeasurable, LevelTransitionDegrees.field_degree_map_pow_eq_of_injective (by rw [hcard, Fintype.card_fin]) RoutingWitnessArray hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have hTransitionSourceDegreeEqSum : h.normalizedLevelObjective ((commonLevelSubspace E s n (2 * ∑ v, s v + 1)).degree_direct_sum_of_generated Z) =
      h.normalizedLevelObjective (commonLevelSubspace E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.field_degree_direct_sum _ _ hSourceLevelGenerated hAuxiliarySubspaceCondition, integerNodeProjectiveConv, h.toExt.field_degree_box_eq_sum (fun p : (Σ v, Fin (s v)) ↦
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p ↦ (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range (fun i ↦ h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.normalizedLevelObjective (commonLevelSubspace E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.normalizedLevelObjective (commonLevelSubspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
    grind
  rw [hTransitionSourceDegreeEqSum, hT] at hrel
  have hInjectiveImageRankEq := LevelTransitionDegrees.transition_source_rank_le_scaled_rank hk E hW n
  have hPowerSubspaceRankEq : RankedSubspaceSystem.subspaceRank (SubspaceSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * RankedSubspaceSystem.subspaceRank (W (n + 2)) := by
    rw [RankedSubspaceSystem.subspace_rank_pow_eq_card_mul, hcard]
  have hΔ : 0 ≤ RankedSubspaceSystem.subspaceRank (W (n - 3)) - RankedSubspaceSystem.subspaceRank (W (n + 2)) :=
    sub_nonneg.2 (RankedSubspaceSystem.subspace_rank_mono (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast
                                                                               ring
  have hSecondaryRatePos : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast
                                                                                                        ring
  rw [hc3] at hInjectiveImageRankEq
  rw [hSecondaryRatePos] at hPowerSubspaceRankEq hrel
  have hHeightCastComparison : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast hSizeComparedToOne
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast hTotalWeightGeOne
  have hTransitionHeightCastExpansion : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast
    ring
  have hLogPowerProductExpansion : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [hTransitionHeightCastExpansion, Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have hLogNatBoundNonneg : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * mulLogTwiceNat (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : mulLogTwiceNat (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ mulLogTwiceNat (12 * ∑ v, s v) :=
      monotone_log_size_bound (by omega)
    have h2 : mulLogTwiceNat (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold mulLogTwiceNat
      push_cast
      ring_nf
    linarith
  have hLogWidthBound : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9
      linarith)
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with hTotalWeightCastDef
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with hLogParameterSpec
  set Δ : ℝ := RankedSubspaceSystem.subspaceRank (W (n - 3)) - RankedSubspaceSystem.subspaceRank (W (n + 2)) with hLevelRankDropDef
  set logTwentyFourWidth : ℝ := Real.log (24 * σ) with hLogWidthDef
  set scaleNNReal : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with hTransitionLogHeightDef
  have hLogTwoLeMajorant : Real.log 2 ≤ ℓ := by bound
  have hBasePos : 0 ≤ ℓ := hLogLowerBound.le.trans hLogTwoLeMajorant
  have hHeightOrSizeUpperBound : scaleNNReal ≤ (a + 3) * σ * ℓ := by
    rw [hLogPowerProductExpansion]
    have h0 : Real.log C = a * Real.log 2 := by grind
    have h1 := mul_le_mul_of_nonneg_left hLogTwoLeMajorant ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 hBasePos)
    nlinarith
  have hProductEstimate : (RankedSubspaceSystem.subspaceRank ((commonLevelSubspace E s n (2 * ∑ v, s v + 1)).degree_direct_sum_of_generated Z) -
      RankedSubspaceSystem.subspaceRank (SubspaceSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * scaleNNReal ≤
      (4 * (a + 3) + 36 + 36 * basisIndexDecidableEq) * σ ^ 2 * ℓ * Δ := by
    have hX : RankedSubspaceSystem.subspaceRank ((commonLevelSubspace E s n (2 * ∑ v, s v + 1)).degree_direct_sum_of_generated Z) -
        RankedSubspaceSystem.subspaceRank (SubspaceSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [hPowerSubspaceRankEq, hLevelRankDropDef]
      nlinarith
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) hBasePos) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX hLogNatBoundNonneg
    have h2 : (3 * σ + 1) * Δ * scaleNNReal ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left hHeightOrSizeUpperBound (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      by bound
    have h4 : 0 ≤ (36 + 36 * basisIndexDecidableEq) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * basisIndexDecidableEq ≤ 36 * basisIndexDecidableEq * σ * logTwentyFourWidth := by
    have h1 : 0 ≤ basisIndexDecidableEq * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ basisIndexDecidableEq * σ * (logTwentyFourWidth - 1) := by positivity
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * logTwentyFourWidth := by
    have : 0 ≤ logTwentyFourWidth := by linarith
    positivity
  linarith

end LevelSubspaceEstimates
namespace AffineEvaluationDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The level subspace degree estimate holds for every constant above a threshold. -/
theorem exists_uniform_level_subspace_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasLevelSubspaceDegreeBound fieldConstant := by
  classical
  obtain ⟨cF, hcF, hG⟩ := LevelSubspaceEstimates.exists_degree_prefix_tail_bound (h := h)
  obtain ⟨levelTransitionErrorConstant, hcR, hR⟩ := LevelSubspaceEstimates.exists_level_transition_degree_bound (h := h)
  refine ⟨5 * levelTransitionErrorConstant + 8 * cF + 1, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have hTotalWeightGeOne :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ ↦ Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) ((m + 3) * s v) :=
    fun v ↦ (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.evaluationFiber (0, 1) with hF
  have hPartitionFiltrationFixed := LevelSubspaceEstimates.zero_evaluation_finitely_generated E h₀
  have hPrependLiftShearMatched : PolynomialFiltrations.IsBoundedIntegralFiltration F (m * sg) := LevelSubspaceEstimates.zero_evaluation_support_of_node_scales E h₀ hm
  set g : ℤ → ℝ := fun j ↦ h.normalizedLevelObjective (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n ↦ h.normalizedLevelObjective (LevelSubspaceEstimates.commonLevelSubspace E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n ↦ h.normalizedLevelObjective (LevelSubspaceEstimates.commonLevelSubspace E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n ↦
    ∑ v, ∑ i ∈ Finset.range (s v), h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with integerNodeProjectiveConv
  set w : ℤ → ℝ := fun j ↦ RankedSubspaceSystem.subspaceRank (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set logTwentyFourWidth := Real.log (24 * (sg : ℝ)) with hLogWidthBound
  have hSlotActiveIffSource : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := LevelSubspaceEstimates.common_level_degree_le_eval_steps hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel := fun n ↦ hR hk E h₀ hW n
  have hD :=
    LevelSubspaceEstimates.integral_filtration_degree_eq_neg_sum hPartitionFiltrationFixed hPrependLiftShearMatched
  have hFlattenedEvaluationSum : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      grind
    rw [Finset.sum_congr rfl fun t _ ↦ h1 t, sum_blocks_eq_sum_range, sum_range_add_eq_sum_Ico, int_Ioc_symm_eq_Ico]
    symm
    apply sum_Ico_eq_wider_of_zero_outside
    · push_cast
      nlinarith
    · push_cast
      nlinarith
    · intro x hx
      exact LevelSubspaceEstimates.field_step_degree_eq_zero_outside hPrependLiftShearMatched x (by omega)
  have hSummedNodeStepsEqNegDegree : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.numberFieldFiltrationDegree (E.z v) := by
    simp only [integerNodeProjectiveConv]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [LevelSubspaceEstimates.integral_filtration_degree_eq_neg_sum (E.fin v) (hm v), neg_neg]
    set integratedFiltrationRank : ℤ → ℝ := fun x ↦ h.normalizedLevelObjective ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.normalizedLevelObjective ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), integratedFiltrationRank (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ ↦ integratedFiltrationRank (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ ↦ hrefl t, sum_blocks_eq_sum_range, sum_range_add_eq_sum_Ico, int_Ioc_symm_eq_Ico]
    symm
    apply sum_Ico_eq_wider_of_zero_outside
    · push_cast
      omega
    · grind
    · intro x hx
      exact LevelSubspaceEstimates.field_step_degree_eq_zero_outside (hm v) x (by omega)
  have hAccumulatedBound : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ ↦ a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ ↦ b (-(m : ℤ) + t))]
    grind
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [LevelSubspaceEstimates.common_level_subspace_neg_radius_top E hm, h.field_degree_top_eq_zero]
  have hWitnessSecondCondition : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.field_degree_nonpos_of_generated _ (LevelSubspaceEstimates.is_generated_common_level_subspace E s _ _)
  have hTelescopedDegreeComparison : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← hFlattenedEvaluationSum]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      grind
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have hSummedLevelTransitionBound : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      levelTransitionErrorConstant * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (levelTransitionErrorConstant * sg * logTwentyFourWidth) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        levelTransitionErrorConstant * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - levelTransitionErrorConstant * sg * logTwentyFourWidth ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have hRankDropSumLeFive : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := sum_five_shift_sub_le_five w (fun j ↦ RankedSubspaceSystem.subspace_rank_nonneg _) (fun j ↦ LevelSubspaceEstimates.unit_subspace_rank_le_one _) (-(m : ℤ) - 3)
      (2 * m + 3)
    grind
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have hLogWidthBound : 0 ≤ logTwentyFourWidth := by
    bound
  have hc1 := level_cut_dimension_log_le hTotalWeightGeOne
  have hWidthMulLogNonneg : 0 ≤ (sg : ℝ) * logTwentyFourWidth := by positivity
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have hAccumulatedCutErrorLe : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * logTwentyFourWidth)) :=
    by bound
  have hAccumulatedRankDropError : levelTransitionErrorConstant * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ levelTransitionErrorConstant * (sg : ℝ) ^ 2 * L2 * 5 :=
    by bound
  have hComparisonInequality : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * logTwentyFourWidth) := by positivity
  have hScaleTimesCardEq :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have hExtensionProperty :=
    mul_le_mul_of_nonneg_right (by linarith) hComparisonInequality
  rw [hD]
  push_cast at hAccumulatedCutErrorLe hTelescopedDegreeComparison hSummedLevelTransitionBound ⊢
  nlinarith [hTelescopedDegreeComparison, hSummedLevelTransitionBound, hAccumulatedBound, ha0, hWitnessSecondCondition, hSummedNodeStepsEqNegDegree, hAccumulatedCutErrorLe, hAccumulatedRankDropError, hWidthMulLogNonneg, hScaleTimesCardEq, hExtensionProperty]

theorem det_to_field_matrix (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := rfl

/-- A determinant-one change of coordinates preserves the nonvanishing of the cross difference in the stated transformed expression. -/
theorem cross_ne_preserved_of_det_one {a0 a1 boundWitness val_table_size_le_pow changeOfBasisTopLeft upperRightEntry lowerLeftOrCoverConstant lowerRightOrHouseConstant : L} (hc : changeOfBasisTopLeft * lowerRightOrHouseConstant - upperRightEntry * lowerLeftOrCoverConstant = 1)
    (hab : a0 * val_table_size_le_pow ≠ a1 * boundWitness) :
    (a0 * changeOfBasisTopLeft + a1 * lowerLeftOrCoverConstant) * (boundWitness * upperRightEntry + val_table_size_le_pow * lowerRightOrHouseConstant) ≠ (a0 * upperRightEntry + a1 * lowerRightOrHouseConstant) * (boundWitness * changeOfBasisTopLeft + val_table_size_le_pow * lowerLeftOrCoverConstant) := by
  grind

def move {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (hParameterLowerBound : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H') : h.IntegralNumberFieldNodeFamily k where
  g v := toF (E.integralNodeMatrices v * γ)
  det v := by
    rw [det_to_field_matrix, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  pairwise_distinct_directions := by
    intro v w hvw
    have h1 := E.pairwise_distinct_directions hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [det_to_field_matrix, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact cross_ne_preserved_of_det_one hc h1
  z := E.z
  R := E.R
  int := E.int
  integralNodeMatrices v := E.integralNodeMatrices v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := hParameterLowerBound
  bound := hb

variable {h}

theorem move_node_family_total_radius_eq {k} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    hParameterLowerBound (hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hParameterLowerBound hb).totalWindowRadius = E.totalWindowRadius := rfl

theorem move_node_family_filtrations_eq {k} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    hParameterLowerBound (hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hParameterLowerBound hb).z = E.z := rfl

theorem move_digitModel_H {k} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    hParameterLowerBound (hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hParameterLowerBound hb).H = H' := rfl

theorem rename_off_block_setoid_eq {k} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hParameterLowerBound : 1 ≤ H') hb
    (hp : E.IsOffDivisor (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' hParameterLowerBound hb).IsOffDivisor (0, 1) := by
  refine ⟨by simp, fun v ↦ ?_⟩
  have h2 := hp.2 v
  simp [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, E.cast] at h2
  simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, move, toF, Matrix.map_mul, Matrix.mul_apply, mul_zero, zero_add]
  simp_all

/-- After moving a node family by a determinant-one matrix, its evaluation at zero equals the original evaluation at the second column. -/
theorem move_zero_evaluation_eq_column_eval {k} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hParameterLowerBound : 1 ≤ H') hb
    (hp : E.IsOffDivisor (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' hParameterLowerBound hb).evaluationFiber (0, 1) = E.evaluationFiber (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  rw [← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ (rename_off_block_setoid_eq E γ hγ H' hParameterLowerBound hb hp), ← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ hp]
  rw [PolynomialFiltrations.generated_fiber_change_coordinates E.toDivisorFiltrationData (move h E γ hγ H' hParameterLowerBound hb).toDivisorFiltrationData (toF γ) (by
    rw [det_to_field_matrix, hγ]
    simp)
    (fun v ↦ by simp only [move, E.cast, Matrix.map_mul]) rfl]
  simp

end AffineEvaluationDegrees
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
namespace AffineEvaluationDegrees

/-- Bounds the logarithmic shifted height by three times the logarithm of the original height plus the shift parameter, with a common scale factor. -/
theorem log_shifted_height_le {H hs b H'} (hH : 1 ≤ H) (hShiftHeightNonneg : 0 ≤ hs) (hb : 1 ≤ b)
    (hParameterLowerBound : H' ≤ 2 * H * (1 + hs) + 1) (window_width_pos : 0 < H') :
    Real.log (2 * H' * b) ≤ 3 * Real.log (2 * (H + hs) * b) := by
  have h1 : (H + hs) ^ 2 ≤ (H + hs) ^ 3 := by nlinarith
  have h2 : b ≤ b ^ 3 := by
    bound
  have h3 : 2 * (2 * H * (1 + hs) + 1) ≤ 8 * (H + hs) ^ 2 := by
    nlinarith
  have e : 3 * Real.log (2 * (H + hs) * b) = Real.log ((2 * (H + hs) * b) ^ 3) := by
    simp
  rw [e]
  apply Real.log_le_log (by positivity)
  nlinarith

/-- Bounds the logarithm of the height after a primitive coordinate change by the original logarithmic height and the point height. -/
theorem log_point_height_product_le {H M b} (hH : 1 ≤ H) (hM : 1 ≤ M) (hb : 1 ≤ b) :
    Real.log (2 * (2 * H * (M + 1)) * b) ≤ 3 * (Real.log (2 * H * b) + Real.log M) := by
  have hx : 2 ≤ 2 * H * b := by nlinarith
  have h1 : M ≤ M ^ 3 := by
    bound
  have hx2 : 4 ≤ (2 * H * b) ^ 2 := by nlinarith
  have h2 : 4 * (2 * H * b) ≤ (2 * H * b) ^ 3 := by
    nlinarith
  have e : 3 * (Real.log (2 * H * b) + Real.log M) = Real.log ((2 * H * b) ^ 3 * M ^ 3) := by
    rw [Real.log_mul (x := (2 * H * b) ^ 3) (y := M ^ 3) (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    ring
  rw [e]
  apply Real.log_le_log (by positivity)
  nlinarith

/-- A primitive integer pair extends to the second column of a determinant-one integer matrix whose entries are bounded by its maximum absolute entry plus one. -/
theorem exists_bounded_det_one_with_column {a b : ℤ} (hab : IsCoprime a b) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ 0 1 = a ∧ γ 1 1 = b ∧ γ.det = 1 ∧
      ∀ i j, |γ i j| ≤ (max a.natAbs b.natAbs : ℕ) + 1 := by
  obtain ⟨u, w, huw⟩ := hab
  have hM : ∀ x : ℤ, x.natAbs ≤ max a.natAbs b.natAbs → |x| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
    grind
  have ha : (a.natAbs : ℤ) ≤ (max a.natAbs b.natAbs : ℕ) := by simp
  have hb' : (b.natAbs : ℤ) ≤ (max a.natAbs b.natAbs : ℕ) := by exact_mod_cast le_max_right _ _
  by_cases hb : b = 0
  · subst hb
    have hu : u * a = 1 := by simpa using huw
    have hFirstConstraint : |a| = 1 := by
      have := congrArg (fun x : ℤ ↦ |x|) hu
      simp only [abs_mul, abs_one] at this
      exact Int.eq_one_of_mul_eq_one_left (abs_nonneg _) this
    refine ⟨!![0, a; -a, 0], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      grind
    simp_all
  · set u' := u % b
    set w' := w + u / b * a
    have hLocalDivisibility : b * (u / b) + u % b = u := by rw [Int.emod_def]
                                                            ring
    have hBezoutCombinationEqOne : u' * a + w' * b = 1 := by
      grind
    have hu0 := Int.emod_nonneg u hb
    have hBezoutRemainderLtAbs := Int.emod_lt u hb
    have hu1 : u' < |b| := by aesop
    have hNonzeroSizeLowerBound : 1 ≤ |b| := Int.one_le_abs hb
    have hw : |w'| ≤ |a| + 1 := by
      by_contra hcon
      push_neg at hcon
      have e1 : |w' * b| = |1 - u' * a| := by grind
      have e2 : |1 - u' * a| ≤ 1 + |b| * |a| := by
        calc |1 - u' * a| ≤ |(1 : ℤ)| + |u' * a| := abs_sub _ _
          _ = 1 + |u'| * |a| := by simp
          _ ≤ 1 + |b| * |a| := by
            rw [abs_of_nonneg hu0]
            gcongr
      rw [abs_mul] at e1
      nlinarith
    refine ⟨!![w', a; -u', b], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linear_combination hBezoutCombinationEqOne
    · have hua : |u'| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
        grind
      have hwa : |w'| ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) + 1 := by
        grind
      simp_all

end AffineEvaluationDegrees
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Both integral affine evaluations and primitive integer evaluations satisfy the degree estimate for every sufficiently large constant. -/
theorem exists_integral_evaluation_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasIntegralEvaluationDegreeBound fieldConstant := by
  obtain ⟨c₀, hc₀⟩ := AffineEvaluationDegrees.exists_zero_eval_degree_bound h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun fieldConstant data_const_le_T ↦ ?_⟩
  have base : ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) → h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤
      ∑ v, h.numberFieldFiltrationDegree (E.z v) + max c₀ 0 * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.totalWindowRadius + 1)) := by bound
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.totalWindowRadius : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hAggregateEquality : (0 : ℝ) ≤ E.totalWindowRadius := E.totalWindowRadius.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs ↦ ⟨AffineEvaluationDegrees.output_filtration_is_generated h E hs, ?_⟩, fun p hp hoff ↦ ⟨AffineEvaluationDegrees.output_filtration_is_generated h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with hCoordinateChangeDef
    have hγ : γ.det = 1 := by simp_all
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have hCoordinateChangeHouseBound : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have hSupportEntropySum : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) = ((E.integralNodeMatrices v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.integralNodeMatrices v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        push_cast
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hCoordinateChangeHouseBound 0 j
      have g2 := hCoordinateChangeHouseBound 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have hIntermediateEstimate := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      nlinarith
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have hMovedHeightPositive : 0 < H' := by positivity
    have hb :=
      fun v i j ↦ (hSupportEntropySum v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have hEvaluationPointOffNodes : E.IsOffDivisor (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by simp_all
    have key := base (AffineEvaluationDegrees.move h E γ hγ H' hMovedHeightPositive hb) (AffineEvaluationDegrees.rename_off_block_setoid_eq E γ hγ H' hMovedHeightPositive hb hEvaluationPointOffNodes)
    rw [AffineEvaluationDegrees.move_zero_evaluation_eq_column_eval E γ hγ H' hMovedHeightPositive hb hEvaluationPointOffNodes, hcol, AffineEvaluationDegrees.move_node_family_filtrations_eq, AffineEvaluationDegrees.move_node_family_total_radius_eq,
      AffineEvaluationDegrees.move_digitModel_H] at key
    have log_node_abs_le_sq := AffineEvaluationDegrees.log_shifted_height_le (H' := (H' : ℝ)) (b := (E.totalWindowRadius : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity)
                        linarith)
      (by exact_mod_cast hMovedHeightPositive)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.totalWindowRadius : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left log_node_abs_le_sq (mul_nonneg hc0 hsq)
    have t2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right data_const_le_T hsq) hl
    nlinarith
  ·
    obtain ⟨primitiveColumnCompletion, hWitnessSideConditions, hSecondComponentCondition, hMatrixDetNeZero, hComparisonUpperBound⟩ := AffineEvaluationDegrees.exists_bounded_det_one_with_column hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have hWitnessSecondCondition : p.2 = 0 := by omega
      rw [ha, hWitnessSecondCondition] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := primitiveColumnCompletion.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix primitiveColumnCompletion from rfl, ← RingHom.map_det, hMatrixDetNeZero, map_one]
    have hCoordinateChangeHouseBound : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := hComparisonUpperBound i j
      have e : ((γ i j : 𝓞 L) : L) = ((primitiveColumnCompletion i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have hSupportEntropySum : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) = ((E.integralNodeMatrices v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.integralNodeMatrices v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        push_cast
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hCoordinateChangeHouseBound 0 j
      have g2 := hCoordinateChangeHouseBound 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have hIntermediateEstimate := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      nlinarith
    set H' : ℕ := 2 * E.H * (M + 1)
    have hMovedHeightPositive : 1 ≤ H' := by
      have := E.one_le
      grind
    have hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H' :=
      by grind
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      aesop
    have hEvaluationPointOffNodes : E.IsOffDivisor (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by simp_all
    have key := base (AffineEvaluationDegrees.move h E γ hγ H' hMovedHeightPositive hb) (AffineEvaluationDegrees.rename_off_block_setoid_eq E γ hγ H' hMovedHeightPositive hb hEvaluationPointOffNodes)
    rw [AffineEvaluationDegrees.move_zero_evaluation_eq_column_eval E γ hγ H' hMovedHeightPositive hb hEvaluationPointOffNodes, hcol, AffineEvaluationDegrees.move_node_family_filtrations_eq, AffineEvaluationDegrees.move_node_family_total_radius_eq,
      AffineEvaluationDegrees.move_digitModel_H] at key
    have hPrimitiveHeightCastGeOne : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have log_node_abs_le_sq := AffineEvaluationDegrees.log_point_height_product_le (b := (E.totalWindowRadius : ℝ) + 1) hH hPrimitiveHeightCastGeOne (by linarith)
    have hProjectiveHeightEstimate : ht p = Real.log M := rfl
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.totalWindowRadius : ℝ) + 1)) + Real.log M :=
      by bound
    have t1 := mul_le_mul_of_nonneg_left log_node_abs_le_sq (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right data_const_le_T hsq) hl
    rw [hProjectiveHeightEstimate]
    nlinarith

theorem exists_uniform_level_subspace_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasLevelSubspaceDegreeBound fieldConstant :=
  AffineEvaluationDegrees.exists_uniform_level_subspace_bound h

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta
namespace LocalKernelDefectBounds

/-- Bounds the shift times the rank gap by the relative rank of matrix images under the stated containment of the kernel. -/
theorem rank_gap_mul_shift_le_image_rel {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.IsSaturatedSubspace X) (hY : T.IsSaturatedSubspace Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ ≤ Y ⊔ T.approx_tensor_pow q X) :
    ENNReal.ofReal (q * (T.endomorphismRank X - T.endomorphismRank Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [RelativeRankSubspaceSystem.rel_map_map_eq_rel_sup_inf_kernel T.toRelativeRankSubspaceSystem t hYX]
  refine le_trans ?_ (RelativeRankSubspaceSystem.rel_le_rel_of_right_ge T.toRelativeRankSubspaceSystem X (sup_le le_sup_left hK))
  have hrk : 0 ≤ q * T.endomorphismRank Y := mul_nonneg hq (ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 (by
    rw [← FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul hX hYX hq, ← T.toRelativeRankSubspaceSystem.rel_eq_rel_inf_right Y (T.approx_tensor_pow q (T.o.pow ι)), hY.2.2 q hq, hY.rel_shift_closed_eq hq])


/-- With a fixed matrix image and a split kernel presentation, the enlarged subspace's defect decreases by at least the valuation times the rank gain. -/
theorem local_defect_add_padic_rank_gap_le {A : ArithmeticShukta} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S'}
    (K : A.M.Sub ι') (hExtendedConstraint : S ≤ S') (hImageSetIdentity : ArithmeticShukta.integerMatrixSubspaceImage ev S = ArithmeticShukta.integerMatrixSubspaceImage ev S')
    (hKernelCondition : ArithmeticShukta.integerMatrixKernelPart ev S' = ArithmeticShukta.integerMatrixSubspaceImage (l - u • l') K) (hl : ArithmeticShukta.integerMatrixSubspaceImage l K ≤ S) (hl' : ArithmeticShukta.integerMatrixSubspaceImage l' K ≤ S') :
    A.localMatrixDefectENNReal ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S' - RankedSubspaceSystem.subspaceRank S) ≤ A.localMatrixDefectENNReal ℓ ev S := by
  have hX := A.local_image_pure_and_rank_eq ℓ S'
  have hY := A.local_image_pure_and_rank_eq ℓ S
  have hK0 := (A.local_image_pure_and_rank_eq ℓ K).1
  have hYX := (A.localSubspaceOrderHom ℓ).monotone hExtendedConstraint
  have hLocalKernelEqDifferenceImage : A.localSubspaceOrderHom ℓ S' ⊓ SubspaceSystem.Sub.pullbackTensorValuation ev ⊥ = (A.localSubspaceOrderHom ℓ K).map (l - u • l') := by
    rw [← ArithmeticShukta.loc_int_kernel_part_eq, hKernelCondition, ArithmeticShukta.loc_int_image_of_left_inv ℓ hs]
  have h1 := (A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone hl)
  have h2 := (A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone hl')
  have hCellInEmbeddingRange : (A.localSubspaceOrderHom ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.map_mem_closed _ _ hK0.1
  have hu0 := neg_ne_zero.2 hu
  have rayClassCharacterData : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hNormEstimate := rank_gap_mul_shift_le_image_rel hX.1 hY.1 hYX ev (Nat.cast_nonneg _) (by
    rw [hLocalKernelEqDifferenceImage, hsplit]
    exact (FiniteJetPairings.matrix_map_add_le_sup _ _ _).trans (sup_le_sup h1 (by
    have hMappedStepMeasurable : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hMappedStepMeasurable, ← SubspaceSystem.Sub.subspace_map_map_eq_mul, A.local_scalar_map_eq_valuation_shift ℓ _ hCellInEmbeddingRange _ hu0, rayClassCharacterData]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ hCellInEmbeddingRange hX.1.1).2 h2)))
  rw [hX.2, hY.2] at hNormEstimate
  have hB : (A.localSubspaceOrderHom ℓ S').map ev ≤ A.localSubspaceOrderHom ℓ (S.map (castIntMatrix ℚ ev)) := by
    have := A.local_matrix_image_le ℓ ev S'
    simp_all
  have hm := SubspaceSystem.Sub.subspace_map_mono ev hYX
  unfold ArithmeticShukta.localMatrixDefectENNReal
  have hS : S'.map (castIntMatrix ℚ ev) = S.map (castIntMatrix ℚ ev) := hImageSetIdentity.symm
  rw [hS]
  have hch := RelativeRankSubspaceSystem.rel_eq_sup_add_inf_fixed (A.pl ℓ).T.toRelativeRankSubspaceSystem (hm.trans hB) ((A.localSubspaceOrderHom ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (RankedSubspaceSystem.subspaceRank S' - RankedSubspaceSystem.subspaceRank S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S' - RankedSubspaceSystem.subspaceRank S) := by
    simp
  rw [← hq]
  bound

end LocalKernelDefectBounds
end ShuktaAnalysis.Field
open MeasureTheory
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations PolynomialFiltrations
namespace ShearNodeDegreeBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L) {k} (E : h.IntegralNumberFieldNodeFamily k)

/-- The node defect is bounded by the sum of the node pairings minus the squared norm of a nonzero modified evaluation. -/
theorem node_defect_le_pairing_gap {p : L × L} (hp : p ≠ 0) :
    E.divisorFiltration.degreeDefect ≤ ∑ v, conePairing (E.z v) (E.divisorFiltration.evaluationFiber (-(E.g v 0 1), E.g v 0 0)) - radialNorm (E.divisorFiltration.evaluationFiber p) ^ 2 := by
  have h1 := E.toDivisorFiltrationData.generated_integral_self_eq_pairing
  have h2 := E.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hp
  have h3 :=
    fun v ↦ (slope_pairing_cutoff_bounds (E.det v) E.divisorFiltration (E.z v) (E.R v) (E.int v)).2
  simp [DivisorFiltrationData.divisorDegree] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ h3 v
  linarith

theorem signed_rel_rank_eq_on_level_interval {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.totalWindowRadius : ℝ) - j - 1) (E.totalWindowRadius - j)) :
    E.toDivisorFiltrationData.signedRelRank a = j + 1 := by
  have hc : ⌈a⌉ = (E.totalWindowRadius : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    simp_all
  grind [DivisorFiltrationData.signedRelRank]

/-- The sum of the defects of the truncated node families is bounded by the defect of the modified node family. -/
theorem sum_level_defects_le_node_defect : ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect ≤ E.divisorFiltration.degreeDefect := by
  set f : ℝ → ℝ := fun a ↦ (E.divisorFiltration.step a).degreeDefect with hf
  have hNonnegOrNonzero : ∀ a, 0 ≤ f a := fun a ↦ SaturatedGradedFamily.degree_defect_nonneg _
  have hint := FractionalDegreeApproximation.integrable_finite_filtration_degree E.divisorFiltration
  set s : ℕ → Set ℝ := fun j ↦ Set.Ioc ((E.totalWindowRadius : ℝ) - j - 1) (E.totalWindowRadius - j) with hs
  have rayClassCharacterData : ∀ j, ∫ a in s j, f a = (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect)
      (fun a ha ↦ by simp only [hf]
                     rw [show E.divisorFiltration.step a = E.toDivisorFiltrationData.saturatedDivisorFamily (E.toDivisorFiltrationData.signedRelRank a) from rfl,
        signed_rel_rank_eq_on_level_interval h E    ha])]
    simp [Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect
      = ∑ j ∈ Finset.range (2 * E.totalWindowRadius), ∫ a in s j, f a := by simp_all
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.totalWindowRadius), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) (by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith) fun _ _ ↦ hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall hNonnegOrNonzero)
    _ = E.divisorFiltration.degreeDefect := rfl

theorem local_size_eq (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) v i j :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem shear_nat_point_avoids_nodes (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.IsOffDivisor ((Q : L), 1) := by
  refine ⟨fun h0 ↦ one_ne_zero (congrArg Prod.snd h0), fun v ↦ ?_⟩
  simp only [DivisorFiltrationData.windowLogLinearForm, local_size_eq h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem node_subspace_degree_zero_level : h.normalizedLevelObjective (E.divisorConstrainedLevel 0) = 0 := by
  have : h.e (Fin 0) (E.divisorConstrainedLevel 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp [Ext.normalizedLevelObjective, this, ← ShuktaDegree.adjusted_subspace_degree_trivial h.deg, ShuktaDegree.adjusted_subspace_degree_bot]

/-- Collects the dimension, radius, and node-count inequalities used to absorb the logarithmic errors of the shear estimate. -/
theorem shear_degree_scale_inequalities {d k R : ℝ} (hDerivedBoundOrVanishing : 1 ≤ d) (hCastLower : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have hSecondaryComparison : k ≤ k ^ 2 := by nlinarith
  have hScaleProductBound : 1 ≤ k * R := by nlinarith
  have hNodeCountSqLeRadiusMul : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, hScaleProductBound⟩
  nlinarith

/-- Bounds twice the total radius times the step error by a multiple of the squared radius and the majorizing logarithm. -/
theorem twice_radius_mul_log_error_le {c1 totalWindowRadius K Λ logErrorBudget : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (hAggregateEquality : totalWindowRadius = K) (hRescaledBudget : totalWindowRadius + 1 ≤ 2 * K)
    (hErrorBudgetNonneg : 0 ≤ logErrorBudget) (hLogErrorLeTwiceMajorant : logErrorBudget ≤ 2 * Λ) : 2 * totalWindowRadius * (c1 * (totalWindowRadius + 1) * logErrorBudget) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst hAggregateEquality
  have h1 := mul_le_mul hRescaledBudget hLogErrorLeTwiceMajorant hErrorBudgetNonneg (by linarith)
  have := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

end ShearNodeDegreeBounds
end ShuktaAnalysis.Field
end
end
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta
namespace AffineEvaluationKernels
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The kernel at an affine evaluation point avoiding the nodes is the image of the preceding node subspace under multiplication by the vanishing linear factor. -/
theorem node_affine_eval_kernel_eq_linear_mul {k} (E : h.IntegralNumberFieldNodeFamily k) {x : L} (hp : E.IsOffDivisor (x, 1)) (j : ℕ) :
    E.divisorConstrainedLevel (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).pullbackTensorValuation (PolynomialFiltrations.homogeneousEvaluationMatrix (x, (1 : L)) (j + 1)) =
      (E.divisorConstrainedLevel j).map (PolynomialFiltrations.linearPolynomialMulMatrix (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    simp
  have hKernelCondition := PolynomialFiltrations.pullback_bot_homogeneous_evaluation (M := h.W.M) hp0 j
  rw [hKernelCondition, ← (E.toDivisorFiltrationData.divisor_level_comap_off_divisor (α := (1 : L)) (β := -x) (by simpa using (by
    refine ⟨fun h0 ↦ one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v ↦ ?_⟩
    have := hp.2 v
    grind [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm])) j)]
  aesop

end AffineEvaluationKernels
end ShuktaAnalysis.Field
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.PolynomialFiltrations
namespace ShearSaturationDefects
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem restrict_scalars_int_smul_matrix {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : restrictScalarsMatrix ω ((u : 𝓞 L) • t) = u • restrictScalarsMatrix ω t := by
  ext p q
  simp [restrictScalarsMatrix, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] in
theorem to_field_nat_evaluation_matrix (Q n : ℕ) :
    toF (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) n) = PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) n := rfl

omit [NumberField L] in
theorem to_field_linear_mul_matrix (α β : 𝓞 L) n :
    toF (PolynomialFiltrations.linearPolynomialMulMatrix α β n) = PolynomialFiltrations.linearPolynomialMulMatrix (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp [PolynomialFiltrations.linearPolynomialMulMatrix, Matrix.map_apply]
  aesop

omit [NumberField L] in
theorem int_cast_linear_mul_matrix (α β : ℤ) n :
    (toshiftedReference (PolynomialFiltrations.linearPolynomialMulMatrix α β n) : Matrix _ _ (𝓞 L)) = PolynomialFiltrations.linearPolynomialMulMatrix (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [PolynomialFiltrations.linearPolynomialMulMatrix, Matrix.map_apply]
  simp

omit [NumberField L] in
theorem linear_mul_shear_matrix_sub_formula (Q v n : ℕ) :
    PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • PolynomialFiltrations.linearPolynomialMulMatrix (0 : 𝓞 L) 1 n := by
  ext i j
  simp [PolynomialFiltrations.linearPolynomialMulMatrix, Matrix.add_apply, smul_eq_mul]
  aesop

theorem shear_node_matrix_entries {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toDivisorFiltrationData.g v 0 0 = 1 ∧ E.toDivisorFiltrationData.g v 0 1 = ((v : ℕ) : L) ∧ E.toDivisorFiltrationData.g v 1 0 = 0 ∧ E.toDivisorFiltrationData.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp

theorem shear_scaled_point_avoids_nodes {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toDivisorFiltrationData.IsOffDivisor (c * Q, c) := by
  refine ⟨fun h0 ↦ hc (congrArg Prod.snd h0), fun v ↦ ?_⟩
  obtain ⟨hFirstComponentCondition, hWitnessSideConditions, -, -⟩ := shear_node_matrix_entries E hg v
  simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, hFirstComponentCondition]
  have hSideCondition : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  grind

theorem partial_saturation_mono_multiset {K} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (e : ℕ)
    {m m'} (hm : m ≤ m') : partialSaturationSubspace D e m e ≤ partialSaturationSubspace D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (partial_saturation_le_cons D (by omega) a)

/-- Evaluation at the positive integer point has the same image on a partial saturation as on the original node constraint subspace. -/
theorem partial_saturation_shear_eval_image_eq {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1) {m} (hm : m ≤ saturationNodeMultiset E.toDivisorFiltrationData) :
    (partialSaturationSubspace E.toDivisorFiltrationData e m e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) e) =
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) e) := by
  have hoff : E.toDivisorFiltrationData.IsOffDivisor ((Q : L), 1) := by simpa using shear_scaled_point_avoids_nodes E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toDivisorFiltrationData.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) e) =
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) e) := by
    rw [← E.toDivisorFiltrationData.divisor_generated_eval_eq_diagonal e hoff.1, E.toDivisorFiltrationData.divisor_generated_eval_off_divisor e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← partial_saturation_full_eq_saturated E.toDivisorFiltrationData he]
    exact SubspaceSystem.Sub.subspace_map_mono _ (partial_saturation_mono_multiset E.toDivisorFiltrationData e hm)
  · have := partial_saturation_mono_multiset E.toDivisorFiltrationData e (Multiset.zero_le m)
    rw [partial_saturation_empty_eq_constraint] at this
    exact SubspaceSystem.Sub.subspace_map_mono _ this


theorem restrict_int_matrix_image_eq {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) S :
    ArithmeticShukta.integerMatrixSubspaceImage (restrictScalarsMatrix h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change SubspaceSystem.Sub.map (castIntMatrix ℚ (restrictScalarsMatrix h.ω X)) (h.e ι S) = _
  rw [show castIntMatrix ℚ (restrictScalarsMatrix h.ω X) = restrictScalarsMatrix h.b (toF X) from (restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq X).symm, h.e_map]

/-- Adding a node factor to the saturation decreases the local evaluation defect by at least its prime valuation times the resulting rank gain. -/
theorem local_eval_defect_cons_padic_bound {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.totalWindowRadius + 1) ℓ (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ saturationNodeMultiset E.toDivisorFiltrationData) :
    h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (RankedSubspaceSystem.subspaceRank (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1))) -
          RankedSubspaceSystem.subspaceRank (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1)))) ≤
    h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by simp
  obtain ⟨hFirstComponentCondition, hWitnessSideConditions, hAuxiliaryNumericBound, hSecondComponentCondition⟩ := shear_node_matrix_entries E hg v
  obtain ⟨s0, hs0⟩ := NodeDegreeTelescoping.exists_left_inv_linear_mul_of_coprime (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hX : restrictScalarsMatrix h.ω (PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • restrictScalarsMatrix h.ω (PolynomialFiltrations.linearPolynomialMulMatrix (0 : 𝓞 L) 1 d) =
      restrictScalarsMatrix h.ω (PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [linear_mul_shear_matrix_sub_formula Q v d, restrict_scalars_matrix_add, restrict_scalars_int_smul_matrix, neg_smul, ← sub_eq_add_neg]
  refine LocalKernelDefectBounds.local_defect_add_padic_rank_gap_le ℓ _ (restrictScalarsMatrix h.ω (PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (restrictScalarsMatrix h.ω (PolynomialFiltrations.linearPolynomialMulMatrix (0 : 𝓞 L) 1 d)) _ (by omega) (restrictScalarsMatrix h.ω (toshiftedReference s0)) ?_
    (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toshiftedReference (PolynomialFiltrations.linearPolynomialMulMatrix (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [int_cast_linear_mul_matrix]
      simp
    rw [hX, ← restrict_scalars_matrix_mul, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), restrict_scalars_matrix_one]
  · exact OrderHomClass.mono (h.e _) (partial_saturation_le_cons E.toDivisorFiltrationData (by omega) v)
  · rw [restrict_int_matrix_image_eq, restrict_int_matrix_image_eq, to_field_nat_evaluation_matrix, partial_saturation_shear_eval_image_eq E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      partial_saturation_shear_eval_image_eq E hg hQ hd hm]
  · rw [hX, restrict_int_matrix_image_eq, to_field_linear_mul_matrix]
    simp 
    change h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1)) ⊓
      SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show castIntMatrix ℚ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        restrictScalarsMatrix h.b (toF (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq _).symm,
      to_field_nat_evaluation_matrix]
    have hb : SubspaceSystem.Sub.pullbackTensorValuation (restrictScalarsMatrix h.b (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.restriction_embedding_comap, map_bot]
    rw [hb, ← map_inf]
    rw [pullback_bot_homogeneous_evaluation (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    rw [← (partial_saturation_pullback_transverse E.toDivisorFiltrationData (α := (1 : L)) (β := -(Q : L)) (by
      simpa using shear_scaled_point_avoids_nodes E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)) hcard), SubspaceSystem.Sub.map_pullback_eq_range_inf, inf_comm]
  · rw [restrict_int_matrix_image_eq, to_field_linear_mul_matrix]
    apply OrderHomClass.mono (h.e _)
    rw [partial_saturation_cons_eq_pullback E.toDivisorFiltrationData (d + 1) v m d, hFirstComponentCondition, hWitnessSideConditions]
    exact SubspaceSystem.Sub.matrix_map_comap_le _ _
  · rw [restrict_int_matrix_image_eq, to_field_linear_mul_matrix]
    apply OrderHomClass.mono (h.e _)
    exact partial_saturation_map_linear_le E.toDivisorFiltrationData hcard 0 1


/-- The partial saturation rank gain splits into nonnegative node weights whose valuation-weighted sum bounds the decrease of each local evaluation defect. -/
theorem exists_padic_defect_weights_of_saturation {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.totalWindowRadius + 1) (m : Multiset (Fin k))
    (hm : m ≤ saturationNodeMultiset E.toDivisorFiltrationData) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = RankedSubspaceSystem.subspaceRank (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))) - RankedSubspaceSystem.subspaceRank (h.e _ (E.divisorConstrainedLevel (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.divisorConstrainedLevel (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ ↦ le_rfl, ?_, fun ℓ ↦ ?_⟩
    · simp [partial_saturation_empty_eq_constraint]
    · simp [partial_saturation_empty_eq_constraint]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    set Δ : ℝ := RankedSubspaceSystem.subspaceRank (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1))) -
      RankedSubspaceSystem.subspaceRank (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))) with hΔ
    have hRankGainNonneg : 0 ≤ Δ := by linarith [RankedSubspaceSystem.subspace_rank_mono (OrderHomClass.mono (h.e (Fin (d + 1)))
      (partial_saturation_le_cons E.toDivisorFiltrationData (e := d + 1) (N := d + 1) (m := m) (by omega) v))]
    refine ⟨fun w ↦ c w + if w = v then Δ else 0, fun w ↦ ?_, ?_, fun ℓ ↦ ?_⟩
    · grind
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have hPrimaryStepRepresentation := local_eval_defect_cons_padic_bound h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        simp
      calc _ ≤ h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]
            exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            ring
        _ ≤ h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add hPrimaryStepRepresentation le_rfl
        _ ≤ _ := hτ ℓ


/-- The normalized logarithmic evaluation defect bounds the saturation rank gain times the logarithm of the positive integer evaluation point. -/
theorem log_q_mul_saturation_rank_gain_le {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.totalWindowRadius) :
    Real.log Q * (RankedSubspaceSystem.subspaceRank (E.toDivisorFiltrationData.divisorGeneratedFamily e e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) ≤
      h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.divisorConstrainedLevel e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := by simpa
  have hd : d + 1 ≤ 2 * E.totalWindowRadius + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := exists_padic_defect_weights_of_saturation h E hg hQ hd (saturationNodeMultiset E.toDivisorFiltrationData) le_rfl
  rw [partial_saturation_full_eq_saturated E.toDivisorFiltrationData hd, h.restriction_embedding_rank, h.restriction_embedding_rank] at hcs
  have hShearConstraintGenerated : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel (d + 1)) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
      SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)
  have hE := h.deg.summable (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ (h.is_generated_restriction_image _ hShearConstraintGenerated)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.localMatrixDefectReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.divisorConstrainedLevel (d + 1))) := fun ℓ ↦ (ENNReal.ofReal_le_iff_le_toReal (ArithmeticShukta.localMatrixDefect_ne_top_of_logSum ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k ↦
    (NodeDegreeTelescoping.finite_prime_divisors_of_ne_zero (hu v)).toFinset with hs
  have log_node_abs_le_sq : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ ↦
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ ↦ by
      aesop)]
    apply Real.log_le_log (by simpa)
    push_cast
    grind
  have h3 :=
    Summable.sum_le_tsum s (fun ℓ _ ↦ mul_nonneg (log_node_abs_le_sq ℓ) (ENNReal.toReal_nonneg))
      (ArithmeticShukta.summable_log_mul_localMatrixDefect hE)
  rw [le_div_iff₀ (by
    haveI := h.ω.index_nonempty
    positivity)]
  calc Real.log Q * (RankedSubspaceSystem.subspaceRank (E.toDivisorFiltrationData.divisorGeneratedFamily (d + 1) (d + 1)) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]
                                    ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        by bound
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        grind
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.localMatrixDefectReal ℓ (restrictScalarsMatrix h.ω (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.divisorConstrainedLevel (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (h1 ℓ) (log_node_abs_le_sq ℓ)
    _ ≤ _ := h3

end ShearSaturationDefects
end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta
namespace LinearFactorLeftInverse

/-- Returns the triangular geometric-series coefficient in the rational left inverse of multiplication by the affine vanishing factor. -/
def linearFactorLeftInverseEntry (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

/-- The rational matrix formed from the triangular geometric-series entries for the left inverse of linear multiplication. -/
def linearFactorLeftInverseMatrix (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j ↦ linearFactorLeftInverseEntry Q i j

theorem linear_factor_left_inverse_mul_eq_one {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    linearFactorLeftInverseMatrix Q e * PolynomialFiltrations.linearPolynomialMulMatrix (1 : ℚ) (-Q) e = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  simp [linearFactorLeftInverseMatrix, PolynomialFiltrations.linearPolynomialMulMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ linearFactorLeftInverseEntry Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold linearFactorLeftInverseEntry
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · grind
  · aesop
  grind

theorem abs_linear_left_inverse_entry_le {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((linearFactorLeftInverseMatrix (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := by simp
  simp only [linearFactorLeftInverseMatrix, linearFactorLeftInverseEntry]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 (inv_le_one_of_one_le₀ (by simp_all)) (by omega)
  simp

/-- Bounds the dimension-log term after restricting a linear multiplication matrix by a multiple of the field degree and coefficient dimension. -/
theorem restricted_linear_mul_dim_log_le (d e : ℕ) (hd : 1 ≤ d) :
    2 * mulLogTwiceNat ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by simp_all
  unfold mulLogTwiceNat
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by simp
  rw [hc]
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have hPositiveLimitOrScale := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Multiplication by the affine vanishing factor decreases the degree by the rank times the logarithm of the evaluation point, up to a dimension-log error. -/
theorem exists_linear_factor_degree_drop : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.IsGeneratedSubspace S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.normalizedLevelObjective (S.map (PolynomialFiltrations.linearPolynomialMulMatrix (1 : L) (-(Q : L)) e)) ≤
      h.normalizedLevelObjective S - RankedSubspaceSystem.subspaceRank S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have hBasisIndexCardGeOne : 1 ≤ Fintype.card h.D := by
    haveI := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by simpa
  have hWeightNonnegative : (Q : ℚ) ≠ 0 := by positivity
  have hEvaluationScalePos : (0 : ℝ) < 1 / (Q : ℝ) := by simpa
  set m : Matrix (Fin (e + 1)) (Fin e) L := PolynomialFiltrations.linearPolynomialMulMatrix (1 : L) (-(Q : L)) e with hm
  have hMatrixOrIndexCompatibility : m = (PolynomialFiltrations.linearPolynomialMulMatrix (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [PolynomialFiltrations.linear_polynomial_mul_matrix_map]
    simp_all
  set integralLinearFactorMatrix : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := PolynomialFiltrations.linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e with hIntegralLinearFactorMatrixDef
  have hFieldMatrixOrFilterSpec : m = toF integralLinearFactorMatrix := by
    simp only [toF]
    rw [PolynomialFiltrations.linear_polynomial_mul_matrix_map]
    simp_all
  have hIntegralPresentation : integralLinearFactorMatrix = (PolynomialFiltrations.linearPolynomialMulMatrix (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [PolynomialFiltrations.linear_polynomial_mul_matrix_map]
    simp_all
  obtain ⟨sZ, hLeftInverseOrBranchCondition⟩ := NodeDegreeTelescoping.exists_left_inv_linear_mul_of_coprime (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set restrictedLinearFactorMatrix := restrictScalarsMatrix h.ω integralLinearFactorMatrix with hRestrictedLinearFactorMatrixDef
  set M := restrictScalarsMatrix h.b m with hM
  have hMatrixOrScalarRelation : M = castIntMatrix ℚ restrictedLinearFactorMatrix := by rw [hM, hFieldMatrixOrFilterSpec]
                                                                                        exact restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq integralLinearFactorMatrix
  set T := restrictScalarsMatrix h.b ((linearFactorLeftInverseMatrix (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have hMatrixOrScaleLowerRelation : T * M = 1 := by
    rw [hT, hM, ← restrict_scalars_matrix_mul, hMatrixOrIndexCompatibility, ← Matrix.map_mul, linear_factor_left_inverse_mul_eq_one hWeightNonnegative,
      Matrix.map_one _ (map_zero _) (map_one _), restrict_scalars_matrix_one]
  have hEntryOrPresentationBound : HasBoundedRatMatrixEntries T (1 / (Q : ℝ)) := by
    intro p q
    have rayClassCharacterData : T p q = linearFactorLeftInverseMatrix (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      show h.b.repr (algebraMap ℚ L (linearFactorLeftInverseMatrix (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := abs_linear_left_inverse_entry_le hQ e p.1 q.1
    rw [rayClassCharacterData, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 (by
      rw [Finsupp.single_apply]
      split_ifs <;> simp) (abs_nonneg _) hEvaluationScalePos.le
      _ = _ := mul_one _
  have hw1 := h.is_generated_restriction_image S hS
  have hCompanionIdentity := ArithmeticShukta.isGeneratedSubspace_map M hw1
  have hS2 := h.e_map m S
  have hmul := h.deg.rat_degree_defect_comp_with_kernel hw1 T M
  rw [hMatrixOrScaleLowerRelation, SubspaceSystem.Sub.subspace_pullback_one, inf_bot_eq, h.deg.rat_degree_defect_one hw1,
    h.deg.rat_degree_defect_zero_of_image_bot ArithmeticShukta.isGeneratedSubspace_bot (SubspaceSystem.Sub.subspace_map_bot M)] at hmul
  have statusFlagWeight : h.deg.rationalMatrixDegreeDefect (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have hKernelCondition : h.e (Fin e) S ⊓ SubspaceSystem.Sub.pullbackTensorValuation M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc SubspaceSystem.Sub.pullbackTensorValuation M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ SubspaceSystem.Sub.pullbackTensorValuation M (SubspaceSystem.Sub.pullbackTensorValuation T ⊥) := SubspaceSystem.Sub.subspace_pullback_mono M bot_le
        _ = ⊥ := by rw [SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, hMatrixOrScaleLowerRelation, SubspaceSystem.Sub.subspace_pullback_one]
    rw [hMatrixOrScalarRelation, h.deg.rat_degree_defect_int_cast hw1]
    unfold ShuktaDegree.integerMatrixDegreeDefect
    simp [ArithmeticShukta.integerMatrixSubspaceImage, ArithmeticShukta.integerMatrixKernelPart]
    rw [← hMatrixOrScalarRelation, hKernelCondition, h.deg.shukta_degree_bot, HasRoutingSizeBound.matrix_log_defect_zero_of_left_inverse (by
    rw [hRestrictedLinearFactorMatrixDef, ← restrict_scalars_matrix_mul, hIntegralPresentation, ← Matrix.map_mul, hLeftInverseOrBranchCondition, Matrix.map_one _ (map_zero _) (map_one _), restrict_scalars_matrix_one])]
    ring
  have hle := h.deg.rat_degree_defect_le_of_entry_bound hCompanionIdentity hEvaluationScalePos hEntryOrPresentationBound
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hMatrixOrScaleLowerRelation, SubspaceSystem.Sub.subspace_map_one, h.restriction_embedding_rank] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := restricted_linear_mul_dim_log_le (Fintype.card h.D) e hBasisIndexCardGeOne
  unfold Ext.normalizedLevelObjective
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end LinearFactorLeftInverse
namespace ShearEvaluationStepDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem node_subspace_is_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem to_field_nat_evaluation_matrix (Q e : ℕ) :
    toF (PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) e) = PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : L), (1 : L)) e := rfl

omit [IsGalois ℚ L] in
theorem house_nat_eval_matrix_entry_le {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((PolynomialFiltrations.homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi := Nat.lt_succ_iff.1 i.2
  have hRationalPointArithmetic : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simp_all
  simp [PolynomialFiltrations.homogeneousEvaluationMatrix, one_pow]
  rw [NumberField.house_pow, hRationalPointArithmetic]
  bound

theorem evaluation_step_eq_node_constraint_map {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {p : L × L} (hp : E.IsOffDivisor p) (j : ℕ) :
    (E.evaluationFiber p).step ((E.totalWindowRadius : ℝ) - j) = (E.divisorConstrainedLevel (j + 1)).map (PolynomialFiltrations.homogeneousEvaluationMatrix p (j + 1)) := by
  rw [E.toDivisorFiltrationData.divisor_evaluation_filtration_step hp, ShearNodeDegreeBounds.signed_rel_rank_eq_on_level_interval h E (j := j) (a := (E.totalWindowRadius : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem evaluation_step_rank_eq_asymp_slope {k} (E : h.IntegralNumberFieldNodeFamily k) {p : L × L} (hp : E.IsOffDivisor p) (j : ℕ) :
    RankedSubspaceSystem.subspaceRank ((E.evaluationFiber p).step ((E.totalWindowRadius : ℝ) - j)) = E.asymptoticSlope (j + 1) := by
  rw [evaluation_step_eq_node_constraint_map h E hp j, ← E.toDivisorFiltrationData.divisor_generated_eval_off_divisor (j + 1) hp, (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).rank_evaluation_fiber_eq_asymptotic hp.1,
    E.toDivisorFiltrationData.divisor_generated_rank_eq_slope]

theorem node_constraint_rank_succ_eq_add_slope {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (j : ℕ) :
    RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel (j + 1)) = RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel j) + E.asymptoticSlope (j + 1) := by
  simp [PolynomialFiltrations.DivisorFiltrationData.asymptoticSlope]

/-- The saturated rank plus the truncated node defect is at least the level times the asymptotic slope. -/
theorem saturated_node_rank_ge_slope_sub_defect {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) :
    e * E.asymptoticSlope e - (E.toDivisorFiltrationData.saturatedDivisorFamily e).degreeDefect ≤ RankedSubspaceSystem.subspaceRank (E.toDivisorFiltrationData.divisorGeneratedFamily e e) := by
  have hm := (E.toDivisorFiltrationData.saturatedDivisorFamily e).level_deficit_monotone
  have := hm.ge_of_tendsto ((E.toDivisorFiltrationData.divisor_generated_has_bounded_defect e).tendsto_defect_sequence) e
  rw [E.toDivisorFiltrationData.divisor_generated_rank_eq_slope] at this
  have hb : (E.toDivisorFiltrationData.saturatedDivisorFamily e).b e = E.toDivisorFiltrationData.divisorGeneratedFamily e e := rfl
  grind

theorem field_unit_rank_le_one (S : h.W.M.Sub Unit) : RankedSubspaceSystem.subspaceRank S ≤ 1 := by
  calc _ ≤ RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
    _ = 1 := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]
                simp

/-- Each shear evaluation step has degree bounded below by the successive node degree difference minus the rank defect logarithm and a uniform error. -/
theorem exists_shear_step_degree_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.totalWindowRadius →
    h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) - h.normalizedLevelObjective (E.divisorConstrainedLevel j) - Real.log Q * (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect -
        c * ((E.totalWindowRadius : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.totalWindowRadius : ℝ) + 1)) ≤
      h.normalizedLevelObjective ((E.evaluationFiber ((Q : L), 1)).step ((E.totalWindowRadius : ℝ) - j)) := by
  obtain ⟨hSpectralSequenceData, hChosenConstantNonneg, hLocalDivisibility⟩ := LinearFactorLeftInverse.exists_linear_factor_degree_drop h
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hLogMatrixConstantNonneg := Real.log_nonneg data_const_le_T
  refine ⟨Real.log fieldConstant + 8 + 4 * hSpectralSequenceData, by positivity, fun {k} E {Q} hQ hg {j} hj ↦ ?_⟩
  have hp := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  have hEvaluationScalePos : (0 : ℝ) < Q := by simpa
  have hPositiveNormOrScale : 0 < fieldConstant * (Q : ℝ) ^ j := by positivity
  have hN :=
    hnorm _ _ (fun u i ↦ house_nat_eval_matrix_entry_le hQ j u i)
  have hvol := h.toExt.field_degree_matrix_defect_le (E.divisorConstrainedLevel (j + 1)) (node_subspace_is_generated h E (j + 1)) _ hPositiveNormOrScale hN
  rw [to_field_nat_evaluation_matrix, AffineEvaluationKernels.node_affine_eval_kernel_eq_linear_mul h E hp j, ← evaluation_step_eq_node_constraint_map h E hp j] at hvol
  have hKernelCondition := hLocalDivisibility (E.divisorConstrainedLevel j) (node_subspace_is_generated h E j) hQ
  have hDefectEstimate := ShearSaturationDefects.log_q_mul_saturation_rank_gain_le h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := evaluation_step_rank_eq_asymp_slope h E hp j
  have h3 := saturated_node_rank_ge_slope_sub_defect h E (j + 1)
  have h4 := node_constraint_rank_succ_eq_add_slope h E j
  have hL : 0 ≤ Real.log Q := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have hLocalOperationComplexity := congrArg (Real.log Q * ·) h4
  have hLogPowerProductExpansion : Real.log (fieldConstant * (Q : ℝ) ^ j) = Real.log fieldConstant + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos hEvaluationScalePos j).ne', Real.log_pow]
  rw [hLogPowerProductExpansion, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 hLocalOperationComplexity
  have hρ : E.asymptoticSlope (j + 1) ≤ 1 := by rw [← hlg]
                                                exact field_unit_rank_le_one h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.totalWindowRadius : ℝ) + 1 := by simp
  have hj0 : (0 : ℝ) ≤ j := by simp
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.totalWindowRadius := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.totalWindowRadius : ℝ) + 1) := by nlinarith
  have hLogRadiusMajorantBound : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.totalWindowRadius : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hLogFourLowerBound : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hLogMajorantGeOne : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.totalWindowRadius : ℝ) + 1)) := le_trans hLogFourLowerBound hLogRadiusMajorantBound
  set m : ℝ := (E.totalWindowRadius : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have hRadiusLogProductBound := one_le_mul_of_one_le_of_one_le hm1 hLogMajorantGeOne
  have hScaleLowerOrLogTermBound : Real.log fieldConstant * E.asymptoticSlope (j + 1) ≤ Real.log fieldConstant * m * ℓ := by
    rw [mul_assoc]
    bound
  have hLogarithmicErrorBound : mulLogTwiceNat (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold mulLogTwiceNat
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    bound
  have hLogDimensionComparison : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hLogBasisDegreeNonneg := Real.log_nonneg hd
  have hCoordinateBound :=
    mul_le_mul hjm hLogDimensionComparison hLogBasisDegreeNonneg (by linarith)
  have hLinearFactorErrorLeRadiusBound : hSpectralSequenceData * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * hSpectralSequenceData * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have hBasisCardMulRadiusGeOne := mul_le_mul hd hm1 zero_le_one (by linarith)
    have hDegreeScaleLowerBound : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have hBasisCardMulLevelGeOne : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    calc hSpectralSequenceData * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ hSpectralSequenceData * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 hChosenConstantNonneg) (by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]
                                                                    push_cast
                                                                    ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 hDegreeScaleLowerBound
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring) (Real.log_nonneg (by linarith)) (by positivity)
      _ = 4 * hSpectralSequenceData * m * ℓ := by ring
  linarith

end ShearEvaluationStepDegrees
namespace ShearEvaluationDegreeSums
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The degree at a positive integer shear evaluation point is the sum of negative step degrees over the integral support interval. -/
theorem shear_evaluation_degree_eq_step_sum {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.numberFieldFiltrationDegree (E.evaluationFiber ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.evaluationFiber ((Q : L), 1)).step ((E.totalWindowRadius : ℝ) - j)) := by
  have hoff := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  have hI : PolynomialFiltrations.IsBoundedIntegralFiltration (E.evaluationFiber ((Q : L), 1)) E.totalWindowRadius := by
    rw [← E.toDivisorFiltrationData.generated_fiber_eq_of_avoids_nodes hoff]
    exact E.toDivisorFiltrationData.convolution_fiber_has_integral_cutoff hoff.1
  show -∫ a, h.normalizedLevelObjective ((E.evaluationFiber ((Q : L), 1)).step a) = _
  rw [hI.intervalIntegral_ite_neg_eq (fun S ↦ h.normalizedLevelObjective S) h.field_degree_bot_eq_zero h.field_degree_top_eq_zero, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ ↦ ((E.totalWindowRadius : ℤ) - i).toNat) (fun j _ ↦ (E.totalWindowRadius : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · grind
  · grind
  · simp_all
  · simp
  · intro i hi
    have hz : ((((E.totalWindowRadius : ℤ) - i).toNat : ℤ) : ℝ) = (((E.totalWindowRadius : ℤ) - i : ℤ) : ℝ) := by
      simp_all
    have h2 : (E.totalWindowRadius : ℝ) - (((E.totalWindowRadius : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    simp_all

end ShearEvaluationDegreeSums
end ShuktaAnalysis.Field
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

end NumberFieldLocalShuktaData

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The shear evaluation degree estimate holds for every constant above a threshold. -/
theorem exists_uniform_shear_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasShearEvaluationDegreeBound fieldConstant := by
  classical
  obtain ⟨c1, hc1, hPrimaryStepRepresentation⟩ := ShearEvaluationStepDegrees.exists_shear_step_degree_lower_bound h
  obtain ⟨c2, hSecondaryRatePos, htop⟩ := FullNodeSubspaceDegrees.exists_full_node_subspace_degree_lower h
  refine ⟨c2 + 8 * c1, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]
                                      exact Module.finrank_pos
    bound
  have hAggregateEquality : E.totalWindowRadius = k * R := by
    simp_all [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
  have hL : 0 ≤ Real.log Q := by positivity
  set m : ℝ := c1 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (4 * d * ((E.totalWindowRadius : ℝ) + 1)) with hm
  have hD := ShearEvaluationDegreeSums.shear_evaluation_degree_eq_step_sum h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.evaluationFiber ((Q : L), 1)).step ((E.totalWindowRadius : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (-(h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) - h.normalizedLevelObjective (E.divisorConstrainedLevel j)) +
        Real.log Q * (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect + m) :=
    Finset.sum_le_sum fun j hj ↦ by
      grind
  have hAccumulatedBound : ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) - h.normalizedLevelObjective (E.divisorConstrainedLevel j)) =
      h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) - h.normalizedLevelObjective (E.divisorConstrainedLevel 0) := Finset.sum_range_sub (fun j ↦ h.normalizedLevelObjective (E.divisorConstrainedLevel j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (-(h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) - h.normalizedLevelObjective (E.divisorConstrainedLevel j)) +
        Real.log Q * (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect + m) =
      -(h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) - h.normalizedLevelObjective (E.divisorConstrainedLevel 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect +
        ((2 * E.totalWindowRadius : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hAccumulatedBound, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, ShearNodeDegreeBounds.node_subspace_degree_zero_level h E] at hsum
  have hΓ := htop E
  have hDiagonalOrDecayFormula := ShearNodeDegreeBounds.sum_level_defects_le_node_defect h E
  have hoff := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  have hNormPairingGapBound := ShearNodeDegreeBounds.node_defect_le_pairing_gap h E (p := ((Q : L), 1)) hoff.1
  rw [E.toDivisorFiltrationData.generated_fiber_eq_of_avoids_nodes hoff] at hNormPairingGapBound
  have transportSlotNode : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v ↦ by
    simp [ShearNodeDegreeBounds.local_size_eq h E hg]
  simp only [transportSlotNode] at hNormPairingGapBound
  have hLogScaledPairingGapBound := mul_le_mul_of_nonneg_left (hDiagonalOrDecayFormula.trans hNormPairingGapBound) hL
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hRadiusOrIntegralLowerBound : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hTotalRadiusCastEqCountMulRadius : (E.totalWindowRadius : ℝ) = k * R := by exact_mod_cast hAggregateEquality
  have hHeightCastComparison : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨hDegreeScaleLowerBound, hSupportingCondition, hB0, three_le_node_count, hRescaledBudget, hScaleProductBound⟩ := ShearNodeDegreeBounds.shear_degree_scale_inequalities hDerivedBoundOrVanishing hCastLower hRadiusOrIntegralLowerBound
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have hPenaltyNonneg := Real.log_nonneg hDegreeScaleLowerBound
  have hLogHeightMajorant : Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) ≤ Λ := by
    rw [hHeightCastComparison, hTotalRadiusCastEqCountMulRadius]
    bound
  have hLogErrorLeTwiceMajorant : Real.log (4 * d * ((E.totalWindowRadius : ℝ) + 1)) ≤ 2 * Λ := by
    rw [hTotalRadiusCastEqCountMulRadius, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    simp_all
  have hcast : ((2 * E.totalWindowRadius : ℕ) : ℝ) = 2 * (E.totalWindowRadius : ℝ) := by push_cast
                                                                                         ring
  rw [hcast] at hsum
  have hsq : (E.totalWindowRadius : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [hTotalRadiusCastEqCountMulRadius]
                                                                             ring
  have hQuantityNonneg : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right three_le_node_count (by positivity)
  have hA : c2 * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    bound
  have hB1 := ShearNodeDegreeBounds.twice_radius_mul_log_error_le hc1 (by positivity) hTotalRadiusCastEqCountMulRadius (by rw [hTotalRadiusCastEqCountMulRadius]
                                                                                                                           exact hRescaledBudget) (by bound) hLogErrorLeTwiceMajorant
  have hCountMulRadiusSq : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [hCountMulRadiusSq] at hB1
  have hB : 2 * (E.totalWindowRadius : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    bound
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ fieldConstant * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    by bound
  linarith

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
open NumberField

namespace ShuktaAnalysis.Field

variable (L : Type*) [Field L] [NumberField L]

open InfinitePlace mixedEmbedding MeasureTheory in
/-- Minkowski's bound gives a nonzero ideal element whose absolute values at all infinite places are bounded uniformly in terms of the ideal norm. -/
theorem exists_small_nonzero_ideal_element :
    ∃ c : ℝ, 0 < c ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ α ∈ 𝔞, α ≠ 0 ∧
      ∀ w : InfinitePlace L,
        w (α : L) < c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  set V : ENNReal := volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    2 ^ Module.finrank ℝ (mixedSpace L) with hMinkowskiDimFactorDef
  have hV : V ≠ ⊤ := (ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
    (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)).ne
  set lam : ℝ := V.toReal + 1 with hConstructionWitness
  have hScaleSign : 0 < lam := by positivity
  refine ⟨lam ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity, fun 𝔞 weighted_point_bound ↦ ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using weighted_point_bound)
  let J : nonZeroDivisors (Ideal (𝓞 L)) := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero weighted_point_bound⟩
  let t : NNReal := ⟨(lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity⟩
  have htd : (t : ℝ) ^ Module.finrank ℚ L = lam * Ideal.absNorm 𝔞 := by
    change ((lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L)) ^ Module.finrank ℚ L = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  obtain ⟨_, ⟨α, hα, rfl⟩, hSideCondition, hlt⟩ :=
    exists_ne_zero_mem_ideal_lt L (FractionalIdeal.mk0 L J) (f := fun _ ↦ t) (by
      rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, mul_assoc, ← hMinkowskiDimFactorDef,
        Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.coe_mul,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by
          rw [NNReal.coe_mul, NNReal.coe_pow, htd]
          exact mul_pos (by exact_mod_cast (convexBodyLTFactor_ne_zero L).bot_lt) (by positivity))]
      have h1 : (1 : ℝ) ≤ convexBodyLTFactor L := by exact_mod_cast one_le_convexBodyLTFactor L
      have shift_scale_tendsto_atTop : ((Ideal.absNorm (J : Ideal (𝓞 L)) : ℚ) : ℝ) = Ideal.absNorm 𝔞 := rfl
      rw [shift_scale_tendsto_atTop, NNReal.coe_mul, NNReal.coe_pow, htd, hConstructionWitness]
      have h2 :=
        le_mul_of_one_le_left (by positivity) h1
      nlinarith)
  refine ⟨α, hα, fun h ↦ hSideCondition (by simp_all), fun w ↦ ?_⟩
  rw [← (Real.mul_rpow hScaleSign.le hN.le)]
  aesop

/-- Every nonzero ideal admits an integral spanning family indexed by the field degree. -/
theorem exists_ideal_integral_spanning_family (𝔟 : Ideal (𝓞 L)) (hApproximationComparison : 𝔟 ≠ ⊥) :
    ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
      Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ := by
  let b₀ := Module.finBasisOfFinrankEq ℤ (𝓞 L) (RingOfIntegers.rank L)
  let B := Ideal.selfBasis b₀ 𝔟 hApproximationComparison
  refine ⟨fun i ↦ (B i : 𝓞 L), fun i ↦ (B i).2, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  · intro x hx
    change ((⟨x, hx⟩ : 𝔟) : 𝓞 L) ∈ _
    rw [← B.sum_repr ⟨x, hx⟩, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower]
    bound

/-- Ideals of bounded norm have integral spanning families with a uniform bound on the houses of their elements. -/
theorem exists_bounded_house_basis_of_norm_le (n : ℕ) :
    ∃ K : ℝ, ∀ 𝔟 : Ideal (𝓞 L), 𝔟 ≠ ⊥ → Ideal.absNorm 𝔟 ≤ n →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
  have key : ∀ 𝔟 : Ideal (𝓞 L), ∃ K : ℝ, 𝔟 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
    intro 𝔟
    by_cases hApproximationComparison : 𝔟 = ⊥
    · simp_all
    obtain ⟨b, hb, hSpanningFamily⟩ := exists_ideal_integral_spanning_family L 𝔟 hApproximationComparison
    exact ⟨∑ i, house (b i : L), fun _ ↦ ⟨b, hb, hSpanningFamily, fun i ↦
      Finset.single_le_sum (f := fun i ↦ house (b i : L)) (fun j _ ↦ house_nonneg _)
        (Finset.mem_univ i)⟩⟩
  choose chosenWitnessBound hKf using key
  obtain ⟨K, hK⟩ := ((Ideal.finite_setOfPred_absNorm_le n).image chosenWitnessBound).bddAbove
  refine ⟨K, fun 𝔟 hApproximationComparison hn ↦ ?_⟩
  obtain ⟨b, hb, hSpanningFamily, hh⟩ := hKf 𝔟 hApproximationComparison
  exact ⟨b, hb, hSpanningFamily, fun i ↦ (hh i).trans (hK ⟨𝔟, hn, rfl⟩)⟩

/-- When a principal ideal factors into two ideals, the product of their norms is bounded by the common infinite-place bound raised to the field degree. -/
theorem ideal_norm_mul_le_of_place_bounds {α : 𝓞 L} {r : ℝ}
    (hα : ∀ w : InfinitePlace L, w (α : L) ≤ r) {𝔞 𝔠 : Ideal (𝓞 L)}
    (h : Ideal.span {α} = 𝔞 * 𝔠) :
    (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 ≤ r ^ Module.finrank ℚ L := by
  have h1 : (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 =
      ∏ w : InfinitePlace L, w (α : L) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Nat.cast_mul, ← map_mul, ← h,
      Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp
  rw [h1, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (apply_nonneg w _) _)
    (fun w _ ↦ pow_le_pow_left₀ (apply_nonneg w _) (hα w) _)

/-- A coordinate in the integral basis is bounded by the canonical coordinate operator norm times the house of the element. -/
theorem abs_integral_basis_coord_le_house (y : 𝓞 L) i :
    |((RingOfIntegers.basis L).repr y i : ℝ)| ≤
      ‖LinearMap.toContinuousLinearMap ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        house (y : L) := by
  have h := (LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)).le_opNorm (canonicalEmbedding L (y : L))
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    canonicalEmbedding.integralBasis_repr_apply, integralBasis_repr_apply] at h
  aesop

/-- Every nonzero ideal has an integral spanning family whose houses are bounded by a uniform constant times the field-degree root of its norm. -/
theorem exists_ideal_basis_house_le_norm_root :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔞) ∧
        Submodule.span ℤ (Set.range b) = 𝔞.restrictScalars ℤ ∧
        ∀ i, house (b i : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, hc, hMinimizerCondition⟩ := exists_small_nonzero_ideal_element L
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨K, hK⟩ :=
    exists_bounded_house_basis_of_norm_le L (⌈c ^ Module.finrank ℚ L⌉₊ ^ Module.finrank ℚ L)
  refine ⟨c * max K 1, by positivity, fun 𝔞 weighted_point_bound ↦ ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using weighted_point_bound)
  set r := c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrd : r ^ Module.finrank ℚ L = c ^ Module.finrank ℚ L * Ideal.absNorm 𝔞 := by
    rw [hr, mul_pow, ← Real.rpow_natCast ((Ideal.absNorm 𝔞 : ℝ) ^ _), ← Real.rpow_mul hN.le,
      one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨α, hSmallElementMemIdeal, hα0, hSmallElementInfinitePlaceBound⟩ := hMinimizerCondition 𝔞 weighted_point_bound
  have hSmallElementHouseLe : house (α : L) ≤ r := by
    rw [house, canonicalEmbedding.norm_le_iff]
    exact fun φ ↦ (hSmallElementInfinitePlaceBound (InfinitePlace.mk φ)).le
  obtain ⟨𝔠, hLiftedWitness⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔞).mpr hSmallElementMemIdeal)
  have hnorm := ideal_norm_mul_le_of_place_bounds L (fun w ↦ (hSmallElementInfinitePlaceBound w).le) hLiftedWitness
  rw [hrd] at hnorm
  set k := Ideal.absNorm 𝔠 with hk
  have hIndexLeConstantPowDegree : (k : ℝ) ≤ c ^ Module.finrank ℚ L := by
    nlinarith
  have hIndexBound : k ≤ ⌈c ^ Module.finrank ℚ L⌉₊ := by exact_mod_cast hIndexLeConstantPowDegree.trans (Nat.le_ceil _)
  have hComplementIdealNeBot : 𝔠 ≠ ⊥ := by
    aesop
  have hIndexNeZero : k ≠ 0 := by rwa [hk, Ne, Ideal.absNorm_eq_zero_iff]
  have hIndexPos : (k : 𝓞 L) ≠ 0 := by exact_mod_cast hIndexNeZero
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hIndexNeZero
  have hIndexMemComplementIdeal := Ideal.absNorm_mem 𝔠
  have hka : ∀ x ∈ 𝔞, ∃ y, α * y = k * x := by
    intro x hx
    have := hLiftedWitness ▸ Ideal.mul_mem_mul hx hIndexMemComplementIdeal
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨y, by grind⟩
  let 𝔟 : Ideal (𝓞 L) :=
    Submodule.comap (LinearMap.mulLeft (𝓞 L) α) (Ideal.span {(k : 𝓞 L)} * 𝔞)
  have hRescaledIdealMemIff : ∀ y, y ∈ 𝔟 ↔ ∃ z ∈ 𝔞, (k : 𝓞 L) * z = α * y := fun y ↦ by
    simp only [𝔟, Submodule.mem_comap, LinearMap.mulLeft_apply, Ideal.mem_span_singleton_mul]
  have hIndexMemRescaledIdeal := (hRescaledIdealMemIff _).mpr ⟨α, hSmallElementMemIdeal, mul_comm _ _⟩
  have hRescaledIdealNeBot : 𝔟 ≠ ⊥ := fun h ↦ hIndexPos (by simp_all)
  obtain ⟨b, hRescaledBasisMem, hRescaledBasisSpans, hRemainingWitnessProperty⟩ := hK 𝔟 hRescaledIdealNeBot (by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem 𝔟).mpr hIndexMemRescaledIdeal)
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)) k,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hIndexNeZero) _) h1).trans
      (Nat.pow_le_pow_left hIndexBound _))
  have hab := fun i ↦ (hRescaledIdealMemIff _).mp (hRescaledBasisMem i)
  choose a hLiftedBasisElementsMem hak using hab
  refine ⟨a, hLiftedBasisElementsMem, le_antisymm ?_ ?_, fun i ↦ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hLiftedBasisElementsMem i
  · intro x hx
    obtain ⟨y, hy⟩ := hka x hx
    have hRepresentativeMemSpan : y ∈ Submodule.span ℤ (Set.range b) := by
      simp_all
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hRepresentativeMemSpan
    have hx' : (k : 𝓞 L) * x = (k : 𝓞 L) * ∑ i, m i • a i := by
      rw [← hy, ← hm, Finset.mul_sum, Finset.mul_sum]
      grind
    rw [mul_left_cancel₀ hIndexPos hx']
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have h1 := congrArg (fun z : 𝓞 L ↦ (z : L)) (hak i)
    push_cast at h1
    calc house (a i : L) ≤ k * house (a i : L) := le_mul_of_one_le_left (house_nonneg _) hCastLower
      _ = house ((α : L) * b i) := by rw [← house_nat_mul, h1]
      _ ≤ house (α : L) * house (b i : L) := house_mul_le _ _
      _ ≤ r * max K 1 := mul_le_mul hSmallElementHouseLe ((hRemainingWitnessProperty i).trans (le_max_left _ _)) (house_nonneg _) hr0
      _ = c * max K 1 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
        linarith

/-- Every ideal coset has a representative of house bounded by a uniform constant times the field-degree root of the ideal norm. -/
theorem exists_ideal_coset_rep_house_le :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        house (y : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨C, hC, h1⟩ := exists_ideal_basis_house_le_norm_root L
  refine ⟨Module.finrank ℚ L * C, mul_pos (by exact_mod_cast Module.finrank_pos) hC,
    fun 𝔞 weighted_point_bound x ↦ ?_⟩
  obtain ⟨b, hIdealBasisMem, hSpanningFamily, hRemainingWitnessProperty⟩ := h1 𝔞 weighted_point_bound
  have hPositiveNormOrScale : 0 < Ideal.absNorm 𝔞 := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (by
    rw [hSpanningFamily]
    exact 𝔞.mul_mem_right x (Ideal.absNorm_mem 𝔞))
  refine ⟨x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ ↦ zsmul_mem (hIdealBasisMem i) _
  set y := x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i with hy
  have key : (Ideal.absNorm 𝔞 : L) * (y : L) =
      ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : L) * (b i : L) := by
    have h : (Ideal.absNorm 𝔞 : 𝓞 L) * y =
        ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : 𝓞 L) * b i := by
      rw [hy, mul_sub, ← hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Int.emod_def]
      push_cast
      ring
    have h' := congrArg (fun z : 𝓞 L ↦ (z : L)) h
    push_cast at h'
    simp_all
  have hsum : house ((Ideal.absNorm 𝔞 : L) * (y : L)) ≤ ∑ _i : Fin (Module.finrank ℚ L),
      (Ideal.absNorm 𝔞 : ℝ) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) := by
    rw [key]
    refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    have hlt : m i % (Ideal.absNorm 𝔞 : ℤ) < Ideal.absNorm 𝔞 :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hPositiveNormOrScale)
    exact mul_le_mul (by
      rw [abs_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hPositiveNormOrScale.ne'))]
      exact_mod_cast hlt.le) (hRemainingWitnessProperty i) (house_nonneg _) (Nat.cast_nonneg _)
  rw [house_nat_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine le_of_mul_le_mul_left (hsum.trans_eq ?_) (by simp_all)
  ring

/-- Every ideal coset has a representative whose integral basis coordinates are bounded by a uniform multiple of the field-degree root of the ideal norm. -/
theorem exists_bounded_ideal_coset_coords {κ : Type*} [Fintype κ] (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        ∀ j, (|ω.repr y j| : ℝ) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  obtain ⟨C, hC, h2⟩ := exists_ideal_coset_rep_house_le L
  set E : ℝ := ∑ j, ∑ i, ‖LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)‖ *
      |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| with hE
  have hLeadingTermCondition : 0 ≤ E := by positivity
  refine ⟨(E + 1) * C, by positivity, fun 𝔞 weighted_point_bound x ↦ ?_⟩
  obtain ⟨y, hxy, hy⟩ := h2 𝔞 weighted_point_bound x
  refine ⟨y, hxy, fun j ↦ ?_⟩
  have hrep : ω.repr y j =
      ∑ i, (RingOfIntegers.basis L).repr y i * ω.repr (RingOfIntegers.basis L i) j := by
    conv_lhs => rw [← (RingOfIntegers.basis L).sum_repr y]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hBasisCoordinateExpansion : (ω.repr y j : ℝ) =
      ∑ i, ((RingOfIntegers.basis L).repr y i : ℝ) * (ω.repr (RingOfIntegers.basis L i) j : ℝ) := by
    simp_all
  have hj : ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| ≤ E :=
    Finset.single_le_sum (f := fun j ↦ ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  calc |(ω.repr y j : ℝ)|
      ≤ ∑ i, |((RingOfIntegers.basis L).repr y i : ℝ)| *
          |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| := by
        rw [hBasisCoordinateExpansion]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp))
    _ ≤ ∑ i, (‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ * house (y : L)) *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_integral_basis_coord_le_house L y i) (abs_nonneg _)
    _ = (∑ i, ‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|) * house (y : L) := by
        rw [Finset.sum_mul]
        grind
    _ ≤ (E + 1) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) :=
        mul_le_mul (by linarith) hy (house_nonneg _) (by positivity)
    _ = (E + 1) * C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by ring

end ShuktaAnalysis.Field
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace ShuktaAnalysis.Field

variable (L : Type*) [Field L] [NumberField L]

private theorem principal_ideal_norm_eq_place_prod (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) = ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
  rw [prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  simp

/-- A uniform constant at least one gives a nonzero element in each nonzero ideal with all infinite-place values controlled by its norm. -/
private theorem exists_short_element_bound_ge_one :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ π ∈ 𝔞, π ≠ 0 ∧ ∀ w : InfinitePlace L,
      w (π : L) < B * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  set M := minkowskiBound L (1 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) with hM
  have hMinkowskiBoundFinite : M ≠ ⊤ := (minkowskiBound_lt_top L _).ne
  have hNormNonzeroOrSign : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  refine ⟨M.toReal + 1, by linarith, fun 𝔞 weighted_point_bound ↦ ?_⟩
  set d := Module.finrank ℚ L with hd
  have hDenominatorCondition : d ≠ 0 := Module.finrank_pos.ne'
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have hPositiveNormOrScale : 0 < N := by
    rw [hN]
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr weighted_point_bound)
  set B := M.toReal + 1 with hB
  have hB1 : 1 ≤ B := by linarith
  set s := N ^ ((1 : ℝ) / d) with hs
  have hRepresentativeReconstruction : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow hPositiveNormOrScale.le hDenominatorCondition]
  set t := B * s with ht
  have hPositiveOrNonneg : 0 < t := by positivity
  let I : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    Units.mk0 (𝔞 : FractionalIdeal (𝓞 L)⁰ L) (FractionalIdeal.coeIdeal_ne_zero.mpr weighted_point_bound)
  let f : InfinitePlace L → NNReal := fun _ ↦ t.toNNReal
  have hI : minkowskiBound L I = ENNReal.ofReal N * M := by
    simp only [hM, minkowskiBound]
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis L I,
      volume_fundamentalDomain_fractionalIdealLatticeBasis L 1]
    simp only [I, Units.val_one, Units.val_mk0, FractionalIdeal.absNorm_one,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      hN, mul_assoc]
  have hvol : ENNReal.ofReal (t ^ d) ≤ MeasureTheory.volume (convexBodyLT L f) := by
    rw [convexBodyLT_volume]
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq, ← hd, ENNReal.ofReal_pow hPositiveOrNonneg.le]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_convexBodyLTFactor L)
  obtain ⟨a, ha, ha0, haw⟩ := exists_ne_zero_mem_ideal_lt L I (by
    refine lt_of_lt_of_le ?_ hvol
    rw [hI, ← ENNReal.ofReal_toReal hMinkowskiBoundFinite, ← ENNReal.ofReal_mul hPositiveNormOrScale.le,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    calc N * M.toReal < N * B ^ d := mul_lt_mul_of_pos_left (lt_of_lt_of_le (by linarith) (le_self_pow₀ hB1 hDenominatorCondition)) hPositiveNormOrScale
      _ = t ^ d := by rw [ht, mul_pow, hRepresentativeReconstruction, mul_comm])
  obtain ⟨π, hπ, rfl⟩ := ha
  refine ⟨π, hπ, ?_, fun w ↦ ?_⟩
  · simp_all
  · have := haw w
    simp [f, Real.coe_toNNReal _ hPositiveOrNonneg.le] at this
    simp_all

/-- Every nonzero ideal contains an element with comparable normalized sizes at all embeddings and a uniformly bounded complementary factor dividing a fixed principal ideal. -/
theorem exists_balanced_ideal_element_factor :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ π ∈ 𝔞, π ≠ 0 ∧
        (∀ σ : L →+* ℂ,
          c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
          ‖σ (π : L)‖ ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
        ∃ 𝔪 : Ideal (𝓞 L), Ideal.span {π} = 𝔞 * 𝔪 ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ C ∧
          𝔪 ∣ Ideal.span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} := by
  classical
  obtain ⟨B, hB1, hB⟩ := exists_short_element_bound_ge_one L
  set d := Module.finrank ℚ L with hd
  have hDenominatorCondition : d ≠ 0 := Module.finrank_pos.ne'
  have hB0 : 0 < B := by linarith
  have hComparisonWitness := pow_pos hB0 d
  have hUniformBoundLeDegreePow := le_self_pow₀ hB1 hDenominatorCondition
  refine ⟨1 / B ^ d, B ^ d, by positivity, hComparisonWitness, fun 𝔞 weighted_point_bound ↦ ?_⟩
  obtain ⟨π, hπ, hNonzeroOrNonnegativeWitness, hShortElementPlaceBound⟩ := hB 𝔞 weighted_point_bound
  set N : ℝ := (Ideal.absNorm 𝔞 : ℝ) with hN
  have hPositiveNormOrScale : 0 < N := by
    rw [hN]
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr weighted_point_bound)
  set s := N ^ ((1 : ℝ) / d) with hs
  have hs0 : 0 < s := by positivity
  have hRepresentativeReconstruction : s ^ d = N := by rw [hs, one_div, Real.rpow_inv_natCast_pow hPositiveNormOrScale.le hDenominatorCondition]
  set t := B * s with ht
  have hPositiveOrNonneg := mul_pos hB0 hs0
  have htd : t ^ d = B ^ d * N := by rw [ht, mul_pow, hRepresentativeReconstruction]
  have hP := principal_ideal_norm_eq_place_prod L π
  have hnn : ∀ (w : InfinitePlace L) (x : L), 0 ≤ w x := by simp
  have hT : ∏ w : InfinitePlace L, t ^ mult w = t ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hPrincipalIdealLeOriginal := (Ideal.span_singleton_le_iff_mem _).mpr hπ
  have hNormOrProductLowerBound : N ≤ ∏ w : InfinitePlace L, w (π : L) ^ mult w := by
    rw [← hP, hN]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa using hNonzeroOrNonnegativeWitness))) (Ideal.absNorm_dvd_absNorm_of_le hPrincipalIdealLeOriginal)
  obtain ⟨𝔪, hPrincipalIdealEqMulOfDvd⟩ := Ideal.dvd_iff_le.mpr hPrincipalIdealLeOriginal
  have hm : (Ideal.absNorm 𝔪 : ℝ) ≤ B ^ d := by
    have h1 : N * Ideal.absNorm 𝔪 ≤ N * B ^ d := by
      calc N * Ideal.absNorm 𝔪 = Ideal.absNorm (Ideal.span {π}) := by
            rw [hPrincipalIdealEqMulOfDvd, map_mul, Nat.cast_mul]
        _ ≤ t ^ d := hP ▸ (by
    rw [← hT]
    exact Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hnn _ _) _)
      (fun w _ ↦ pow_le_pow_left₀ (hnn _ _) (hShortElementPlaceBound w).le _))
        _ = N * B ^ d := by rw [htd, mul_comm]
    exact le_of_mul_le_mul_left h1 hPositiveNormOrScale
  have hAuxiliaryIdealNeBot : 𝔪 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hPrincipalIdealEqMulOfDvd
    exact hNonzeroOrNonnegativeWitness hPrincipalIdealEqMulOfDvd
  refine ⟨π, hπ, hNonzeroOrNonnegativeWitness, fun σ ↦ ⟨?_, ?_⟩, 𝔪, hPrincipalIdealEqMulOfDvd, hm, ?_⟩
  · rw [← InfinitePlace.apply]
    set w := InfinitePlace.mk σ
    by_contra hle
    have hlt := not_le.mp hle
    have hx0 : 0 ≤ w (π : L) := hnn _ _
    have hm0 : mult w ≠ 0 := mult_pos.ne'
    set E := ∏ w' ∈ Finset.univ.erase w, t ^ mult w' with hE
    have hLeadingTermCondition : 0 < E := Finset.prod_pos (fun _ _ ↦ pow_pos hPositiveOrNonneg _)
    have hsplit : t ^ mult w * E = t ^ d := by
      rw [← hT]
      exact Finset.mul_prod_erase _ (fun w' ↦ t ^ mult w') (Finset.mem_univ w)
    have hc1 : 1 / B ^ d ≤ 1 := by rw [div_le_one hComparisonWitness]
                                   exact one_le_pow₀ hB1
    have key : w (π : L) ^ mult w < 1 / B ^ d * s ^ mult w := by
      calc w (π : L) ^ mult w < (1 / B ^ d * s) ^ mult w := pow_lt_pow_left₀ hlt hx0 hm0
        _ = (1 / B ^ d) ^ mult w * s ^ mult w := mul_pow _ _ _
        _ ≤ 1 / B ^ d * s ^ mult w := by
          gcongr
          exact pow_le_of_le_one (by positivity) hc1 hm0
    have hsB : s ^ mult w ≤ t ^ mult w :=
      pow_le_pow_left₀ hs0.le (le_mul_of_one_le_left hs0.le hB1) _
    have := calc
      N ≤ ∏ w' : InfinitePlace L, w' (π : L) ^ mult w' := hNormOrProductLowerBound
      _ = w (π : L) ^ mult w * ∏ w' ∈ Finset.univ.erase w, w' (π : L) ^ mult w' :=
          (Finset.mul_prod_erase _ (fun w' : InfinitePlace L ↦ w' (π : L) ^ mult w')
            (Finset.mem_univ w)).symm
      _ ≤ w (π : L) ^ mult w * E := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w' _ ↦ pow_nonneg (hnn _ _) _)
        (fun w' _ ↦ pow_le_pow_left₀ (hnn _ _) (hShortElementPlaceBound w').le _)) (pow_nonneg hx0 _)
      _ < 1 / B ^ d * s ^ mult w * E := mul_lt_mul_of_pos_right key hLeadingTermCondition
      _ ≤ 1 / B ^ d * t ^ mult w * E := by gcongr
      _ = N := by grind
    exact lt_irrefl _ this
  · calc InfinitePlace.mk σ (π : L) ≤ B * s := by grind
      _ ≤ B ^ d * s := by simp_all
  · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hAuxiliaryIdealNeBot)) (by
      have := hm.trans (Nat.le_ceil (B ^ d))
      exact_mod_cast this)
    rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔪)

end ShuktaAnalysis.Field
end
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace ShuktaAnalysis.Field

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem basis_card_cast_eq_finrank : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

/-- The ideal coset representative bound holds for all sufficiently large constants. -/
theorem exists_uniform_ideal_coset_cover : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasBoundedIdealCosetRepresentatives fieldConstant := by
  classical
  choose C hGrowthOrNonneg hC using fun τ ↦ exists_bounded_ideal_coset_coords L (h.binaryFormBasisPolynomial τ)
  refine ⟨∑ τ, C τ, fun fieldConstant data_const_le_T τ 𝔞 weighted_point_bound x ↦ ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 weighted_point_bound x
  refine ⟨y, hy, fun j ↦ (hyb j).trans ?_⟩
  rw [basis_card_cast_eq_finrank]
  gcongr
  exact (Finset.single_le_sum (fun τ _ ↦ (hGrowthOrNonneg τ).le) (Finset.mem_univ τ)).trans data_const_le_T

/-- The basis coordinate and house comparison holds for every sufficiently large constant. -/
theorem exists_uniform_basis_house_comparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasBasisHouseComparison fieldConstant := by
  classical
  choose c hc0 hc using fun τ ↦ exists_integral_basis_coord_bound (L := L) (h.binaryFormBasisPolynomial τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ ↦ c τ + ∑ j, house ((h.binaryFormBasisPolynomial τ j : 𝓞 L) : L) with hK
  have hScaledSizeComparison : ∀ τ, 0 ≤ ∑ j, house ((h.binaryFormBasisPolynomial τ j : 𝓞 L) : L) := fun τ ↦
    Finset.sum_nonneg fun j _ ↦ house_nonneg _
  have hK0 := fun τ ↦ add_nonneg (hc0 τ) (hScaledSizeComparison τ)
  refine ⟨∑ τ, K τ, fun fieldConstant data_const_le_T τ a ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · have hcc : c τ ≤ fieldConstant := le_trans (by simp_all) ((Finset.single_le_sum (fun τ _ ↦ hK0 τ) (Finset.mem_univ τ)).trans data_const_le_T)
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ fieldConstant := (Finset.single_le_sum (fun τ _ ↦ hK0 τ) (Finset.mem_univ τ)).trans data_const_le_T
    have hBasisHouseSumBound :=
      le_trans (by simp only [hK]
                   linarith [hc0 τ]) hKc
    have ha : (h.binaryFormBasisPolynomial τ).equivFun.symm (fun j ↦ (h.binaryFormBasisPolynomial τ).repr a j) = a :=
      (h.binaryFormBasisPolynomial τ).equivFun.symm_apply_apply a
    have h1 := house_basis_combination_le_sum (L := L) (h.binaryFormBasisPolynomial τ) (fun j ↦ (h.binaryFormBasisPolynomial τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.binaryFormBasisPolynomial τ).repr a j : ℝ)| * house ((h.binaryFormBasisPolynomial τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.binaryFormBasisPolynomial τ).repr a j : ℝ)| * fieldConstant := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ ↦ house_nonneg ((h.binaryFormBasisPolynomial τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans hBasisHouseSumBound
      _ = fieldConstant * ∑ j, (|(h.binaryFormBasisPolynomial τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]
          grind

/-- A positive clearing integer and a uniform constant suffice for the balanced short element estimate across all nonzero ideals. -/
theorem exists_uniform_balanced_ideal_elements : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ fieldConstant ≥ c, h.HasBalancedShortIdealElements fieldConstant m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := exists_balanced_ideal_element_factor L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun fieldConstant data_const_le_T 𝔞 weighted_point_bound ↦ ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, hSpanningFamily, -, hdvd⟩ := hS 𝔞 weighted_point_bound
  refine ⟨π, hπ, 𝔪, hSpanningFamily, Ideal.le_of_dvd hdvd, fun φ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci := inv_pos.2 hc
  rw [basis_card_cast_eq_finrank]
  refine ⟨h2.trans ?_, ?_⟩
  · bound
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]
      simp_all
    exact h3.trans (by bound)

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galois_subspace_unit_top_eq (σ : L ≃ₐ[ℚ] L) : h.galoisSubspaceAction σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.galoisSubspaceAction (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.galois_subspace_action_one]
    _ = h.galoisSubspaceAction σ Unit (h.galoisSubspaceAction σ⁻¹ Unit ⊤) := h.galois_subspace_action_mul _ _ _
    _ ≤ h.galoisSubspaceAction σ Unit ⊤ := h.galois_subspace_action_mono σ le_top

/-- Acts on a filtration by applying the Galois automorphism to every subspace step. -/
def galoisActOnFiltration (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  ValuedFiltration.mapValuationPreserving ⟨h.galoisSubspaceAction σ Unit, fun _ _ hS ↦ h.galois_subspace_action_mono σ hS⟩ (fun S ↦ h.galois_subspace_action_rank σ S) (h.galois_subspace_unit_top_eq σ) y

theorem galois_filtration_step_eq (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.galoisActOnFiltration σ y).step a = h.galoisSubspaceAction σ Unit (y.step a) :=
  rfl

theorem dist_galois_filtration_eq (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.galoisActOnFiltration σ y) (h.galoisActOnFiltration σ z) = dist y z :=
  (ValuedFiltration.isometry_map_of_preserves_inf (L := h.W.M.Sub Unit) ⟨h.galoisSubspaceAction σ Unit, fun _ _ hS ↦ h.galois_subspace_action_mono σ hS⟩
    (fun S ↦ h.galois_subspace_action_rank σ S) (h.galois_subspace_unit_top_eq σ) (fun a b ↦ h.galois_subspace_action_inf σ a b)).dist_eq y z

theorem galois_filtration_mean_zero_preserved (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.galoisActOnFiltration σ y).slopeMoment = y.slopeMoment ∧ h.galoisActOnFiltration σ 0 = 0 := by
  refine ⟨?_, ValuedFiltration.map_valuation_preserving_zero _ _ _⟩
  have hip := ValuedFiltration.pairing_map_of_preserves_inf (L := h.W.M.Sub Unit) ⟨h.galoisSubspaceAction σ Unit, fun _ _ hS ↦ h.galois_subspace_action_mono σ hS⟩
    (fun S ↦ h.galois_subspace_action_rank σ S) (h.galois_subspace_unit_top_eq σ) (fun a b ↦ h.galois_subspace_action_inf σ a b) (ValuedFiltration.unitStep ⊤) y
  rw [ValuedFiltration.map_valuation_preserving_unit_step] at hip
  have ht : ((⟨h.galoisSubspaceAction σ Unit, fun _ _ hS ↦ h.galois_subspace_action_mono σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.galois_subspace_unit_top_eq σ
  rw [ht] at hip
  rw [← ValuedFiltration.pairing_unit_step_top_eq_moment, ← ValuedFiltration.pairing_unit_step_top_eq_moment]
  simpa

theorem galois_filtration_mul_and_one (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.galoisActOnFiltration (σ * τ) y = h.galoisActOnFiltration σ (h.galoisActOnFiltration τ y) ∧ h.galoisActOnFiltration 1 y = y := by
  refine ⟨ValuedFiltration.ext ?_, ValuedFiltration.ext ?_⟩ <;> funext a
  · rw [h.galois_filtration_step_eq, h.galois_filtration_step_eq, h.galois_filtration_step_eq, h.galois_subspace_action_mul]
  · rw [h.galois_filtration_step_eq, h.galois_subspace_action_one]

theorem galois_filtration_commutes_renaming (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) : h.galoisActOnFiltration σ (g • y) = g • h.galoisActOnFiltration σ y := by
  refine ValuedFiltration.ext ?_
  funext a
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, h.galois_filtration_step_eq, FilteredSubspaceSystem.filtration_action_step, FilteredSubspaceSystem.filtration_action_step,
    h.galois_filtration_step_eq, h.galois_action_commutes_renaming]

end Ext

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- Restriction of scalars takes a subspace generated on a finite coordinate support to an ambient subspace generated on the same support. -/
theorem restrict_supported_generated_subspace (I : Finset RichIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) κ S) :
    SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.extended_realization_step x a hx, h.embed_scalar_extension_eq_copies]
    exact SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦ SubspaceSystem.IsGeneratedSubspace.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]
             exact SubspaceSystem.IsGeneratedSubspace.bot _
  | inf _ _ hFirstSubterm hSecondSubterm => rw [map_inf]
                                            exact SubspaceSystem.IsGeneratedSubspace.inf hFirstSubterm hSecondSubterm
  | sup _ _ hFirstSubterm hSecondSubterm => rw [map_sup]
                                            exact SubspaceSystem.IsGeneratedSubspace.sup hFirstSubterm hSecondSubterm
  | map t _ ih => rw [h.e_map]
                  exact SubspaceSystem.IsGeneratedSubspace.map _ ih
  | comap t _ ih => rw [h.restriction_embedding_comap]
                    exact SubspaceSystem.IsGeneratedSubspace.comap _ ih

end ShuktaAnalysis.Field.GaloisAveragedPairings
open scoped BigOperators
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

/-- Returns the basis dual to a rational basis under the algebra trace pairing. -/
def traceDualBasis (b : Module.Basis D ℚ L) : Module.Basis D ℚ L :=
  (Algebra.traceForm ℚ L).dualBasis (traceForm_nondegenerate ℚ L) b

def thetaSeries (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (L ≃ₐ[ℚ] L)) ((Unit × D) × (Unit × D)) ℚ :=
  fun p q ↦ b.repr (p.2 (b q.2.2) * b q.1.2) p.1.2

/-- Uses the trace dual basis to invert the matrix expressing the Galois splitting of the tensor product. -/
def inverseGaloisTensorMatrix (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (Unit × D)) ((Unit × D) × (L ≃ₐ[ℚ] L)) ℚ :=
  fun q p ↦ b.repr (p.2 (traceDualBasis b q.2.2) * b p.1.2) q.1.2

theorem sum_repr_mul_eq_repr_mul_left (b : Module.Basis D ℚ L) a z i :
    ∑ p, b.repr z p * b.repr (a * b p) i = b.repr (a * z) i := by
  conv_rhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem trace_dual_basis_mul_eq_ite (b : Module.Basis D ℚ L) (c c' : D) :
    Algebra.trace ℚ L (traceDualBasis b c * b c') = if c' = c then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

/-- The sum over automorphisms of the products of conjugated basis and dual basis vectors gives the product of the two coordinate Kronecker deltas. -/
theorem sum_galois_trace_dual_coords (b : Module.Basis D ℚ L) (c c' i j : D) :
    ∑ σ : L ≃ₐ[ℚ] L, b.repr (σ (traceDualBasis b c) * (σ (b c') * b j)) i =
      (if c' = c then 1 else 0) * (if j = i then 1 else 0) := by
  have h : ∑ σ : L ≃ₐ[ℚ] L, σ (traceDualBasis b c) * (σ (b c') * b j) =
      algebraMap ℚ L (Algebra.trace ℚ L (traceDualBasis b c * b c')) * b j := by
    rw [trace_eq_sum_automorphisms, Finset.sum_mul]
    grind
  rw [← Finsupp.finset_sum_apply, ← map_sum, h, trace_dual_basis_mul_eq_ite, ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]

theorem inverse_galois_tensor_mul_eq_one (b : Module.Basis D ℚ L) : inverseGaloisTensorMatrix b * thetaSeries b = 1 := by
  ext ⟨⟨u, i⟩, ⟨u', c⟩⟩ ⟨⟨v, j⟩, ⟨v', c'⟩⟩
  simp [Matrix.mul_apply, thetaSeries, inverseGaloisTensorMatrix, Matrix.one_apply]
  simp [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (b.repr (_ * b _) i), sum_repr_mul_eq_repr_mul_left, sum_galois_trace_dual_coords]
  aesop

open Classical in
theorem galois_tensor_mul_inverse_eq_one (b : Module.Basis D ℚ L) : thetaSeries b * inverseGaloisTensorMatrix b = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ (by
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul]
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis b])).mpr (inverse_galois_tensor_mul_eq_one b)

end ShuktaAnalysis.Field.GaloisTensorSplitting
end
noncomputable section
open scoped BigOperators NumberField Kronecker
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace GaloisTensorMatrixActions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem restrict_scalar_action_unit_apply (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    generated_subspace_action W (restrictScalarsMatrix b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [generated_subspace_action_apply, Fintype.sum_prod_type]
  simp [restrictScalarsMatrix]

theorem galois_tensor_action_apply (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    generated_subspace_action W (thetaSeries b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [generated_subspace_action_apply, Fintype.sum_prod_type]
  simp [thetaSeries, Fintype.sum_prod_type]

theorem sum_galois_basis_repr_eq (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- The component indexed by an automorphism is the sum of restricted scalar actions weighted by the corresponding conjugated basis elements. -/
theorem galois_tensor_component_eq_scalar_sum (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r ↦ generated_subspace_action W (thetaSeries b) x (r, σ)) =
      ∑ c : D, generated_subspace_action W (restrictScalarsMatrix b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i ↦ x (i, ((), c))) := by
  funext p
  rw [galois_tensor_action_apply, Finset.sum_apply]
  simp [restrict_scalar_action_unit_apply]
  exact Finset.sum_comm

/-- The automorphism-indexed tensor component factors through the Galois automorphism matrix applied to a sum of restricted scalar actions. -/
theorem galois_tensor_component_eq_twisted_sum (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r ↦ generated_subspace_action W (thetaSeries b) x (r, σ)) =
      generated_subspace_action W ((1 : Matrix Unit Unit ℚ) ⊗ₖ galoisAutomorphismMatrix b σ)
        (∑ i : D, generated_subspace_action W (restrictScalarsMatrix b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k ↦ x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [galois_tensor_action_apply, generated_subspace_action_apply, Fintype.sum_prod_type]
  simp [Finset.sum_apply, restrict_scalar_action_unit_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, galoisAutomorphismMatrix, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul, sum_galois_basis_repr_eq, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end GaloisTensorMatrixActions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace GaloisTensorMatrixActions

theorem unit_subspace_scalar_matrix_le (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  intro v statusFlagWeight
  obtain ⟨u, hu, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 statusFlagWeight
  rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
  aesop

theorem restrict_scalar_action_mem (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    generated_subspace_action _ (restrictScalarsMatrix h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (unit_subspace_scalar_matrix_le h S a)) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨z, hz, rfl⟩)

end GaloisTensorMatrixActions

/-- The tensor splitting maps the restricted tensor box into the product of the restrictions of Galois-twisted intersections. -/
theorem galois_tensor_box_image_le_product (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).subspaceTensorBox (h.e Unit T)).map (thetaSeries h.b) ≤
      SubspaceSystem.Sub.indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  obtain ⟨hcol, hCoordinateFormula⟩ := SubspaceSystem.Sub.mem_tensor_subspace_iff.1 hx
  refine SubspaceSystem.Sub.mem_indexed_subspace_product.2 fun σ ↦ ?_
  rw [map_inf, SubspaceSystem.Sub.coe_subspace_inf, h.embed_galois_action_eq_matrix_map]
  refine ⟨?_, ?_⟩
  · rw [GaloisTensorMatrixActions.galois_tensor_component_eq_scalar_sum]
    exact Submodule.sum_mem _ fun c _ ↦ GaloisTensorMatrixActions.restrict_scalar_action_mem h S _ (hcol ((), c))
  · rw [GaloisTensorMatrixActions.galois_tensor_component_eq_twisted_sum]
    exact SubspaceSystem.Sub.mem_subspace_map.2
      ⟨_, Submodule.sum_mem _ fun i _ ↦ GaloisTensorMatrixActions.restrict_scalar_action_mem h T _ (hCoordinateFormula ((), i)), rfl⟩

end ShuktaAnalysis.Field.GaloisTensorSplitting
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace TraceDualTensorIdentities

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem basis_repr_eq_trace_dual (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * traceDualBasis b i) := by
  have h1 : (traceDualBasis b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := traceDualBasis b) z i
  simp_all

theorem sum_basis_mul_repr_eq (b : Module.Basis D ℚ L) x y i :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z ↦ b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  grind

theorem jetCoefficientProduct (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (traceDualBasis b c) * σ (b q)) i = b.repr (σ.symm (traceDualBasis b i) * b q) c := by
  rw [basis_repr_eq_trace_dual, basis_repr_eq_trace_dual]
  have : σ (traceDualBasis b c) * σ (b q) * traceDualBasis b i = σ (traceDualBasis b c * b q * σ.symm (traceDualBasis b i)) := by
    simp
  rw [this, Algebra.trace_eq_of_algEquiv]
  field_simp

end TraceDualTensorIdentities

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem TraceDualTensorIdentities.restrict_unit_subspace_scalar_map_le (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (restrictScalarsMatrix h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hx
  rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
  aesop

/-- The inverse splitting maps the product of restricted Galois-twisted intersections into the restricted tensor box. -/
theorem inverse_galois_product_image_le_box (S T : h.W.M.Sub Unit) :
    (SubspaceSystem.Sub.indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T)).map (inverseGaloisTensorMatrix h.b) ≤
      (h.e Unit S).subspaceTensorBox (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ galoisAutomorphismMatrix h.b σ) := fun σ ↦ by
    rw [map_inf, h.embed_galois_action_eq_matrix_map]
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hx
  rw [SubspaceSystem.Sub.mem_indexed_subspace_product] at hy
  have hComponentConditions := fun σ ↦ by
    have := hy σ
    rw [hσ, SubspaceSystem.Sub.coe_subspace_inf] at this
    exact this.1
  have hGaloisCoordinateWitnessExists := fun σ ↦ by
    have := hy σ
    rw [hσ, SubspaceSystem.Sub.coe_subspace_inf] at this
    exact SubspaceSystem.Sub.mem_subspace_map.1 this.2
  choose w hRightExtremizer hw using hGaloisCoordinateWitnessExists
  rw [SubspaceSystem.Sub.mem_tensor_subspace_iff]
  constructor
  · intro k
    have hk : (fun i ↦ generated_subspace_action _ (inverseGaloisTensorMatrix h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, generated_subspace_action _ (restrictScalarsMatrix h.b (σ (traceDualBasis h.b k.2) • (1 : Matrix Unit Unit L))) (fun p ↦ y (p, σ)) := by
      funext i
      simp [generated_subspace_action_apply, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [inverseGaloisTensorMatrix, restrictScalarsMatrix]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ ↦
      TraceDualTensorIdentities.restrict_unit_subspace_scalar_map_le h S _ (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hComponentConditions σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k ↦ generated_subspace_action _ (inverseGaloisTensorMatrix h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, generated_subspace_action _ (restrictScalarsMatrix h.b (σ.symm (traceDualBasis h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      simp [generated_subspace_action_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ galoisAutomorphismMatrix h.b σ) p q • w σ q := fun p ↦ by
        rw [← congrFun (hw σ) p, generated_subspace_action_apply]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_smul]
      rw [Fintype.sum_prod_type]
      simp [inverseGaloisTensorMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, galoisAutomorphismMatrix, restrictScalarsMatrix, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [TraceDualTensorIdentities.sum_basis_mul_repr_eq, TraceDualTensorIdentities.jetCoefficientProduct]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ ↦
      TraceDualTensorIdentities.restrict_unit_subspace_scalar_map_le h T _ (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hRightExtremizer σ, rfl⟩)

end ShuktaAnalysis.Field.GaloisTensorSplitting
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- The rank of the restricted tensor box is the basis cardinality times the sum of the ranks of the Galois-twisted intersections. -/
theorem restrict_tensor_box_rank_eq_galois_sum (S T : h.W.M.Sub Unit) :
    RankedSubspaceSystem.subspaceRank ((h.e Unit S).subspaceTensorBox (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, RankedSubspaceSystem.subspaceRank (S ⊓ h.galoisSubspaceAction σ Unit T) := by
  classical
  have hActionCompatibility : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp [generated_subspace_action_mul_comp, Submodule.map_comp]
  have hBaseChangeRel : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    simp
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB ↦ Submodule.map_mono hAB
  have heq : ((h.e Unit S).subspaceTensorBox (h.e Unit T)).map (GaloisTensorSplitting.thetaSeries h.b) =
      SubspaceSystem.Sub.indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T) := by
    refine le_antisymm (GaloisTensorSplitting.galois_tensor_box_image_le_product h S T) ?_
    calc (SubspaceSystem.Sub.indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T))
        = ((SubspaceSystem.Sub.indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T)).map
            (GaloisTensorSplitting.inverseGaloisTensorMatrix h.b)).map (GaloisTensorSplitting.thetaSeries h.b) := by
          rw [hActionCompatibility, GaloisTensorSplitting.galois_tensor_mul_inverse_eq_one, hBaseChangeRel]
      _ ≤ _ := hmono _ (GaloisTensorSplitting.inverse_galois_product_image_le_box h S T)
  rw [← ScalarRestrictionCalculus.rank_matrix_map_of_left_inverse (GaloisTensorSplitting.inverse_galois_tensor_mul_eq_one h.b) ((h.e Unit S).subspaceTensorBox (h.e Unit T)), heq,
    RankedSubspaceSystem.subspace_rank_product_eq_sum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ h.restriction_embedding_rank _

end ShuktaAnalysis.Field.GaloisAveragedPairings
open MeasureTheory

namespace ShuktaAnalysis.Field.GaloisAveragedPairings.StepIntegralIdentities
open Shukta MetricCone ContinuousValuedLattice NormalizedCompleteValuedLattice

variable {Λ : Type*} [NormalizedCompleteValuedLattice Λ]

theorem step_integral_finset_sum {ι} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : ValuedFiltration Λ} (hx : (Set.range x.step).Finite) :
    ValuedFiltration.integratedFiltrationDegree (fun S ↦ ∑ i ∈ s, f i S) x = ∑ i ∈ s, ValuedFiltration.integratedFiltrationDegree (f i) x := by
  rw [FiltrationDegreeTheory.integrated_degree_eq_centered_integral (FiltrationDegreeTheory.integrable_centered_degree_finite_range (by simp_all) hx),
    Finset.sum_congr rfl fun i _ ↦ FiltrationDegreeTheory.integrated_degree_eq_centered_integral (FiltrationDegreeTheory.integrable_centered_degree_finite_range (h0 i) hx),
    ← integral_finset_sum s fun i _ ↦ FiltrationDegreeTheory.integrable_centered_degree_finite_range (h0 i) hx]
  simp

theorem step_integral_congr {f g : Λ → ℝ} {x : ValuedFiltration Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    ValuedFiltration.integratedFiltrationDegree f x = ValuedFiltration.integratedFiltrationDegree g x := by
  unfold ValuedFiltration.integratedFiltrationDegree
  simp_all

theorem step_integral_valuation_eq_mean (x : ValuedFiltration Λ) : ValuedFiltration.integratedFiltrationDegree (fun S ↦ val S) x = x.slopeMoment := by
  have h := ValuedFiltration.pairing_eq_integrated_step_degree x (ValuedFiltration.unitStep ⊤)
  simp [ValuedFiltration.pairing_unit_step_unit_step] at h
  rw [← h, cone_pairing_comm, ValuedFiltration.pairing_unit_step_top_eq_moment]

end ShuktaAnalysis.Field.GaloisAveragedPairings.StepIntegralIdentities

namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ContinuousValuedLattice NormalizedCompleteValuedLattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem step_integral_galois_action (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    ValuedFiltration.integratedFiltrationDegree f (h.galoisActOnFiltration σ u) = ValuedFiltration.integratedFiltrationDegree (fun T ↦ f (h.galoisSubspaceAction σ Unit T)) u := by
  unfold ValuedFiltration.integratedFiltrationDegree Ext.galoisActOnFiltration
  simp [h.galois_subspace_unit_top_eq σ]
  rfl

theorem val_galois_bot_inf_eq_zero (σ : L ≃ₐ[ℚ] L) S : val (h.galoisSubspaceAction σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((val_le_val_of_le inf_le_left).trans ?_) (val_nonneg_of_normalized _)
  rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, h.galois_subspace_action_rank, ← RankedSubspaceSystem.lattice_val_eq_subspace_rank, val_bot]

/-- The disjoint-support Galois rank identity lifts to the product of the filtration means after summing their Galois pairings. -/
theorem sum_galois_pairing_eq_mean_mul_of_rank
    (hLineNormSqIneq : ∀ (I J : Finset RichIndex), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit S → SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, RankedSubspaceSystem.subspaceRank (S ⊓ h.galoisSubspaceAction σ Unit T) = Fintype.card h.D * RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank T)
    (I J : Finset RichIndex) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.IsFinitelyGeneratedFiltration y) (hu : h.IsFinitelyGeneratedFiltration u)
    (hyI : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit (y.step a))
    (hEnlargedSupportFixed : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ u) = Fintype.card h.D * y.slopeMoment * u.slopeMoment := by
  classical
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := FiltrationConstructions.exists_step_eq_top_of_finite_range hy.1
  obtain ⟨boundWitness, hWitnessSecondCondition⟩ := FiltrationConstructions.exists_step_eq_top_of_finite_range hu.1
  have hRightSupportGeneratesTop := hWitnessSecondCondition ▸ hEnlargedSupportFixed boundWitness
  have hst : ∀ S T, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit S → SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit T →
      ∑ σ, val (h.galoisSubspaceAction σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ ↦ by rw [inf_comm, RankedSubspaceSystem.lattice_val_eq_subspace_rank], ← finsum_eq_sum_of_fintype,
      RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
    aesop
  have inner : ∀ S, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit S →
      ∑ σ, ValuedFiltration.integratedFiltrationDegree (fun T ↦ val (h.galoisSubspaceAction σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.slopeMoment := by
    intro S hS
    rw [← (StepIntegralIdentities.step_integral_finset_sum Finset.univ (fun σ T ↦ val (h.galoisSubspaceAction σ Unit T ⊓ S))
      (fun σ ↦ val_galois_bot_inf_eq_zero h σ S) hu.1), StepIntegralIdentities.step_integral_congr (g := fun T ↦ (Fintype.card h.D * val S) * val T)
      (fun a ↦ hst S _ hS (hEnlargedSupportFixed a)) (hst S ⊤ hS hRightSupportGeneratesTop), ValuedFiltration.filtration_integral_const_mul, StepIntegralIdentities.step_integral_valuation_eq_mean]
  have hip : ∀ σ S, conePairing (ValuedFiltration.unitStep S) (h.galoisActOnFiltration σ u) = ValuedFiltration.integratedFiltrationDegree (fun T ↦ val (h.galoisSubspaceAction σ Unit T ⊓ S)) u := by
    intro σ S
    rw [cone_pairing_comm, ValuedFiltration.pairing_eq_integrated_step_degree, step_integral_galois_action]
    simp [ValuedFiltration.pairing_unit_step_unit_step]
  rw [Finset.sum_congr rfl fun σ _ ↦ ValuedFiltration.pairing_eq_integrated_step_degree y (h.galoisActOnFiltration σ u)]
  simp_rw [hip]
  have key := StepIntegralIdentities.step_integral_finset_sum Finset.univ
    (fun σ S ↦ ValuedFiltration.integratedFiltrationDegree (fun T ↦ val (h.galoisSubspaceAction σ Unit T ⊓ S)) u) (by
    simp [ValuedFiltration.integratedFiltrationDegree, val_bot]) hy.1
  rw [← key, StepIntegralIdentities.step_integral_congr (g := fun S ↦ (Fintype.card h.D * u.slopeMoment) * val S)
    (fun a ↦ by grind) (by grind),
    ValuedFiltration.filtration_integral_const_mul, StepIntegralIdentities.step_integral_valuation_eq_mean]
  ring

end ShuktaAnalysis.Field.GaloisAveragedPairings
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace GeneratedSubspaceTransport

theorem generated_subspace_mono_generators {R} [CommRing R] {M : SubspaceSystem R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem hom_app_is_generated {R} [CommRing R] {M N : SubspaceSystem R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S}
    (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]
             exact .bot ι
  | inf _ _ ha hb => rw [map_inf]
                     exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]
                     exact .sup ha hb
  | map t _ ha => rw [φ.app_map_eq]
                  exact .map t ha
  | comap t _ hb => rw [φ.app_pullback_eq]
                    exact .comap t hb

end GeneratedSubspaceTransport

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- Any filtration can be approximated arbitrarily closely by a finitely generated filtration whose steps have a common finite coordinate support. -/
theorem exists_finitely_supported_filtration_near (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset RichIndex) (y' : h.W.M.F), dist y y' < ε ∧ h.IsFinitelyGeneratedFiltration y' ∧
      ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit (y'.step a) := by
  classical
  have hD := ValuedFiltration.dense_finite_range_steps_in_dense_set (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.IsGeneratedSubspace S})
    (SubspaceSystem.IsGeneratedSubspace.gen h.W.top_mem_generating_filtration_steps) (SubspaceSystem.IsGeneratedSubspace.bot Unit) (fun _ ha _ hb ↦ SubspaceSystem.IsGeneratedSubspace.sup ha hb)
    (fun a ε hε ↦ by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      aesop)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit S.1 := fun S ↦ by
    obtain ⟨a, ha⟩ := S.2
    exact exists_finite_support_of_generated (W := h.W) (ha ▸ hw a)
  choose J shift_scale_tendsto_atTop using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a ↦ ?_⟩
  exact GeneratedSubspaceTransport.generated_subspace_mono_generators
    (generating_steps_mono_support (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (shift_scale_tendsto_atTop ⟨y'.step a, a, rfl⟩)

/-- The disjoint-support pairing formula extends by approximation to the pairing with a renaming-invariant filtration. -/
theorem sum_galois_pairing_with_fixed_eq
    (hip : ∀ (I J : Finset RichIndex), Disjoint I J → ∀ (y u : h.W.M.F), h.IsFinitelyGeneratedFiltration y → h.IsFinitelyGeneratedFiltration u →
      (∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit (y.step a)) →
      (∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ u) = Fintype.card h.D * y.slopeMoment * u.slopeMoment)
    (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ p) = Fintype.card h.D * y.slopeMoment * p.slopeMoment := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q ↦
    ∑ σ : L ≃ₐ[ℚ] L, conePairing q.1 (h.galoisActOnFiltration σ q.2) - Fintype.card h.D * q.1.slopeMoment * q.2.slopeMoment
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ ↦ ?_).sub ?_
    · exact continuous_cone_pairing.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.dist_galois_filtration_eq σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (ValuedFiltration.continuous_filtration_mean.comp continuous_fst)).mul
        (ValuedFiltration.continuous_filtration_mean.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨I, y', hyy', hLeftApproxFinitelyGenerated, hLeftApproxStepsSupported⟩ := exists_finitely_supported_filtration_near h y hε
    obtain ⟨J, q, hpq, hApproximationProperty, hSampleRateLeCard⟩ := exists_finitely_supported_filtration_near h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := IndependentDecoupling.exists_disjoint_copy_renaming (I ∪ J)
    have huF : h.IsFinitelyGeneratedFiltration (g • q) := by
      refine ⟨(hApproximationProperty.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a ↦ ?_⟩
      · rintro _ ⟨a, rfl⟩
        aesop
      · rw [step_smul_action]
        exact (hApproximationProperty.2 a).generated_subspace_action g
    have hDisjointCoordinateSupports := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' hDisjointCoordinateSupports y' (g • q) hLeftApproxFinitelyGenerated huF hLeftApproxStepsSupported (fun a ↦ by
      rw [step_smul_action]
      exact GeneratedSubspaceTransport.hom_app_is_generated _ (fun S hS ↦ map_generated_steps_of_move hf ho hS)
        (GeneratedSubspaceTransport.generated_subspace_mono_generators (generating_steps_mono_support Finset.subset_union_right) (hSampleRateLeCard a)))
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · aesop
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        simp
      rw [Prod.dist_eq]
      simp_all
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end ShuktaAnalysis.Field.GaloisAveragedPairings
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset RichIndex) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit S) (hT : SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, RankedSubspaceSystem.subspaceRank (S ⊓ h.galoisSubspaceAction σ Unit T) = Fintype.card h.D * RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI := h.b.index_nonempty
    positivity
  have h1 := GaloisAveragedPairings.restrict_tensor_box_rank_eq_galois_sum h S T
  rw [(HasIndependentSupports.indep_generated_of_disjoint_supports h.A.prod hIJ (h.e Unit S) (GaloisAveragedPairings.restrict_supported_generated_subspace h I S hS) (h.e Unit T)
    (GaloisAveragedPairings.restrict_supported_generated_subspace h J T hT)), h.restriction_embedding_rank, h.restriction_embedding_rank] at h1
  nlinarith

/-- For finitely generated filtrations on disjoint supports, the sum of Galois pairings equals the basis cardinality times the product of their means. -/
theorem sum_galois_pairing_of_disjoint_support (I J : Finset RichIndex) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.IsFinitelyGeneratedFiltration y) (hu : h.IsFinitelyGeneratedFiltration u)
    (hyI : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit (y.step a))
    (hEnlargedSupportFixed : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ u) = Fintype.card h.D * y.slopeMoment * u.slopeMoment := GaloisAveragedPairings.sum_galois_pairing_eq_mean_mul_of_rank h (fun I J hIJ S T hS hT ↦ h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI hEnlargedSupportFixed

/-- The sum of Galois pairings with a renaming-invariant filtration equals the basis cardinality times the product of the means. -/
theorem sum_galois_pairing_of_renaming_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ p) = Fintype.card h.D * y.slopeMoment * p.slopeMoment := GaloisAveragedPairings.sum_galois_pairing_with_fixed_eq h (fun I J hIJ y u hy hu hyI hEnlargedSupportFixed ↦ h.sum_galois_pairing_of_disjoint_support I J hIJ y u hy hu hyI hEnlargedSupportFixed) p hp y

theorem mean_fold_box_eq_zero (l : List h.W.M.F) (hl : ∀ x ∈ l, x.slopeMoment = 0) :
    (l.foldr (· ⊞₂ ·) 0).slopeMoment = 0 := by
  induction l with
  | nil => exact ValuedFiltration.slope_moment_zero
  | cons a l ih =>
    rw [List.foldr_cons, ValuedFiltration.slope_moment_box_add, hl a List.mem_cons_self,
      ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem renaming_slope_shift_comm (g : finiteRenamingGroup RichIndex) (y : h.W.M.F) (c : ℝ) :
    g • y.translateLevels c = (g • y).translateLevels c := rfl

/-- A centered renaming-invariant filtration has an invariant convolution inverse that cancels its cone pairing against every filtration. -/
theorem exists_centered_invariant_box_inverse (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (hm : p.slopeMoment = 0) :
    ∃ p' : h.W.M.F, IsGloballyDigitFixed p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, conePairing y p + conePairing y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, IsGloballyDigitFixed (h.galoisActOnFiltration σ p) := fun σ g ↦ by rw [← h.galois_filtration_commutes_renaming, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := finsetBoxFold s (fun σ ↦ h.galoisActOnFiltration σ p) with hp'
  have hinv : IsGloballyDigitFixed p' := (globally_fixed_is_closed_cone (X := h.W.M.F)).1.finsetBoxFold (fun σ _ ↦ hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, conePairing y (h.galoisActOnFiltration σ p) = 0 := by
    intro y
    have e := h.sum_galois_pairing_of_renaming_fixed p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    simp_all
  have h1 : ∀ y : h.W.M.F, 0 ≤ conePairing y p + conePairing y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.galois_filtration_mul_and_one 1 1 p).2] at e
    have e2 := pairing_finset_box_fold y s (fun σ ↦ h.galoisActOnFiltration σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have hAllPairingsNonneg := fun y ↦ (h1 y).trans (pairing_sum_le_pairing_box y p p')
  have hThresholdBelowBudget : q.slopeMoment = 0 := by
    rw [hq, ValuedFiltration.slope_moment_box_add, hm, zero_add, hp']
    apply h.mean_fold_box_eq_zero
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.galois_filtration_mean_zero_preserved σ p).1, hm]
  have hsq : ∑ σ, conePairing q (h.galoisActOnFiltration σ q) = 0 := by
    have e := h.sum_galois_pairing_of_renaming_fixed q ((globally_fixed_is_closed_cone (X := h.W.M.F)).1.box p hp p' hinv) q
    simp only [finsum_eq_sum_of_fintype, hThresholdBelowBudget, mul_zero] at e
    exact e
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ ↦ by
    rw [cone_pairing_comm]
    simp_all)).1 hsq 1 (Finset.mem_univ _)
  rw [(h.galois_filtration_mul_and_one 1 1 q).2, cone_pairing_self] at h0
  have hScalarSignOrAnnihilation := radial_norm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, hScalarSignOrAnnihilation, fun y ↦ le_antisymm (pairing_sum_nonpos_of_box_eq_zero hScalarSignOrAnnihilation y) (h1 y)⟩

/-- Every invariant filtration admits an invariant antipode with opposite pairing against every filtration. -/
theorem exists_invariant_box_antipode (p : h.W.M.F) (hp : IsGloballyDigitFixed p) :
    ∃ p' : h.W.M.F, IsGloballyDigitFixed p' ∧ ValuedFiltration.IsOppositeFiltration p p' ∧ ∀ y : h.W.M.F, conePairing y p + conePairing y p' = 0 := by
  have hTotalValuationComparison : totalValuation (h.W.M.Sub Unit) = 1 := h.W.mass
  set m : ℝ := p.slopeMoment with hScaleDef
  set c : h.W.M.F := p.centerBySlopeMoment with hCenteredTermDef
  have hp_eq : p = c.translateLevels m := by
    rw [hCenteredTermDef, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.translate_levels_translate_levels, neg_add_cancel, ValuedFiltration.translate_levels_zero]
  obtain ⟨q', hAntipodeRenamingFixed, hPreservedCondition, hip⟩ := h.exists_centered_invariant_box_inverse c (fun g ↦ by
    rw [hCenteredTermDef, ValuedFiltration.centerBySlopeMoment, h.renaming_slope_shift_comm, hp g]) (by rw [hCenteredTermDef, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.slope_moment_translate, hTotalValuationComparison]
                                                                                                        ring)
  refine ⟨q'.translateLevels (-m), fun g ↦ by rw [h.renaming_slope_shift_comm, hAntipodeRenamingFixed g], ?_, fun y ↦ ?_⟩
  · show p ⊞₂ q'.translateLevels (-m) = 0
    rw [hp_eq, ValuedFiltration.translate_levels_box, cone_box_comm c, ValuedFiltration.translate_levels_box, ValuedFiltration.translate_levels_translate_levels, cone_box_comm q', hPreservedCondition,
      neg_add_cancel, ValuedFiltration.translate_levels_zero]
  · have e1 := ValuedFiltration.pairing_translate_right y c m
    have e2 := ValuedFiltration.pairing_translate_right y q' (-m)
    grind

/-- Convolution with a renaming-invariant filtration is isometric, associates with other convolutions, and gives additive pairings against invariant test filtrations. -/
theorem box_pairing_assoc_dist_of_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (x y : h.W.M.F) :
    conePairing (x ⊞₂ y) p = conePairing x p + conePairing y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, hPreservedCondition, hip⟩ := h.exists_invariant_box_antipode p hp
  have hAntipodeIdentity := hPreservedCondition
  have hx := hip x
  have hy := hip y
  refine ⟨?_, ?_, FlatLocus.dist_box_le_sum_dist hAntipodeIdentity hx hy⟩
  · rw [cone_pairing_comm, FlatLocus.pairing_box_eq_add_of_flat_locus hAntipodeIdentity hx hy, cone_pairing_comm p x, cone_pairing_comm p y]
  · rw [cone_box_comm (x ⊞₂ p) y, ← FlatLocus.box_assoc_on_compatible_points hAntipodeIdentity hy hx, cone_box_comm y x]

end Ext

end ShuktaAnalysis.Field
end
end
end
