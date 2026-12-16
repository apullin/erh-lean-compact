module

public import NumberFieldTransfer.Scalars.PrimeComponents
public import ShuktaDegree.LatticeDegrees
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import PolynomialFiltration.GeneratedPairings
public import PolynomialFiltration.DivisorGeneration
public import RankedSubspace.Tensor.IntervalMaps
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import NumberFieldTransfer.Nodes.ConstraintMatrices
public import Filtration.Geometry.CatZeroSpaces

/-! Bounds degrees of node step boxes, pullbacks, shifted spans, and saturations using estimates for the houses of node factor coefficients. -/

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace AffineEvaluationDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem output_filtration_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) {p} (hp : E.IsOffDivisor p) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber p) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.totalWindowRadius)).image
      (fun e ↦ (E.divisorConstrainedLevel e).map (PolynomialFiltrations.homogeneousEvaluationMatrix p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [E.divisor_evaluation_filtration_step hp]
    by_cases he : E.signedRelRank a ≤ 2 * E.totalWindowRadius
    · aesop
    · exact Or.inr (E.divisor_level_eval_eq_top hp (by omega))
  · rw [E.divisor_evaluation_filtration_step hp]
    exact SubspaceSystem.IsGeneratedSubspace.map _ (E.divisor_families_are_generated (fun v b ↦ (E.fin v).2 b) 0 (E.signedRelRank a)).2

end AffineEvaluationDegrees
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- Applies the node's symmetric power matrix to the box of filtration steps at the specified shifted levels. -/
def nodeFrameSubspace (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) e : h.W.M.Sub (Fin e) :=
  SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (PolynomialFiltrations.coordinateProduct fun i : Fin e ↦ (E.z v).step ((a : ℝ) - (i : ℝ)))

/-- Intersects the node frame subspaces with the level scaled by each node's integer weight. -/
def commonLevelSubspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) e : h.W.M.Sub (Fin e) :=
  ⨅ v, nodeFrameSubspace E v (n * s v) e

open Polynomial in
/-- Pulls back a coefficient subspace through multiplication by a power of the indeterminate. -/
def monomialTailSubspace (h : NumberFieldLocalShuktaData L) q {r} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  SubspaceSystem.Sub.pullbackTensorValuation (toF (PolynomialFiltrations.polynomialMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def localAssociatedGradedSubspace (h : NumberFieldLocalShuktaData L) (i : ℕ) {r} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  SubspaceSystem.Sub.map (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) (r - i) 0)) (monomialTailSubspace h i G)


theorem to_field_tensor_functional_zero e :
    (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0) : Matrix Unit (Fin e) L) = PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0 <;> simp [PolynomialFiltrations.tensorFunctional, PolynomialFiltrations.homogeneousEvaluationMatrix, hj]


theorem is_generated_common_level_subspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) n e : h.W.IsGeneratedSubspace (commonLevelSubspace E s n e) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)

theorem common_level_subspace_neg_radius_top (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) e : commonLevelSubspace E s (-(m : ℤ)) e = ⊤ := by
  simp only [commonLevelSubspace, nodeFrameSubspace]
  refine iInf_eq_top.mpr fun v ↦ ?_
  have : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := fun i ↦
    (hm v).has_bounded_filtration_support.low _ (by simp)
  simp only [this, PolynomialFiltrations.coordinate_product_top]
  apply SubspaceSystem.Sub.matrix_map_top_of_mul_vec_surj
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (PolynomialFiltrations.homogeneous_substitution_det_ne_zero (E.det v) e)

/-- Rebuilds a node family with alternative radii certified to bound the same node filtrations. -/
def nodeFamilyWithRadii (E : h.IntegralNumberFieldNodeFamily k) (R : Fin k → ℕ) (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (R v)) : PolynomialFiltrations.DivisorFiltrationData h.W.M k where
  g := E.g
  det := E.det
  pairwise_distinct_directions := E.pairwise_distinct_directions
  z := E.z
  R := R
  int := hR

theorem zero_evaluation_change_radii_eq (E : h.IntegralNumberFieldNodeFamily k) (R : Fin k → ℕ) hR
    (h₀ : E.IsOffDivisor (0, 1)) : (nodeFamilyWithRadii E R hR).evaluationFiber (0, 1) = E.evaluationFiber (0, 1) := by
  rw [← (nodeFamilyWithRadii E R hR).generated_fiber_eq_of_avoids_nodes h₀, ← E.generated_fiber_eq_of_avoids_nodes h₀]
  have key := PolynomialFiltrations.generated_fiber_shift_of_embedding E.toDivisorFiltrationData (nodeFamilyWithRadii E R hR) (Function.Embedding.refl _) (fun _ ↦ 0)
    (fun v ↦ ⟨1, by aesop⟩) (fun v ↦ by aesop)
    (fun w hw ↦ (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simp_all

theorem zero_evaluation_finitely_generated (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber (0, 1)) := AffineEvaluationDegrees.output_filtration_is_generated h E h₀

/-- The support radius at `(0, 1)` is bounded by the common scale times the sum of the node weights. -/
theorem zero_evaluation_support_of_node_scales (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {m}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.evaluationFiber (0, 1)) (m * ∑ v, s v) := by
  have key := (nodeFamilyWithRadii E (fun v ↦ m * s v) hm).convolution_fiber_has_integral_cutoff (p := ((0 : L), (1 : L)))
    (by simp)
  rw [(nodeFamilyWithRadii E (fun v ↦ m * s v) hm).generated_fiber_eq_of_avoids_nodes h₀, zero_evaluation_change_radii_eq E _ hm h₀] at key
  simpa [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum] using key
theorem field_step_degree_eq_zero_outside {y : h.W.M.F} {R : ℕ} (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R) x
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.normalizedLevelObjective (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · rw [hy.has_bounded_filtration_support.low _ (by exact_mod_cast (by omega : x ≤ -(R : ℤ))), h.field_degree_top_eq_zero]
  · rw [hy.has_bounded_filtration_support.high _ (by exact_mod_cast (by omega : (R : ℤ) < x)), h.field_degree_bot_eq_zero]

/-- The degree of an integral bounded filtration is the negative sum of its step degrees over the support window. -/
theorem integral_filtration_degree_eq_neg_sum {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) {R} (hR : PolynomialFiltrations.IsBoundedIntegralFiltration y R) :
    h.numberFieldFiltrationDegree y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.normalizedLevelObjective (y.step i) :=
  congrArg Neg.neg (hR.intervalIntegral_ite_neg_eq (fun S ↦ h.normalizedLevelObjective S) h.field_degree_bot_eq_zero h.field_degree_top_eq_zero)

theorem unit_subspace_rank_le_one (S : h.W.M.Sub Unit) : RankedSubspaceSystem.subspaceRank S ≤ 1 := by
  exact (RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top).trans (by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp)

end LevelSubspaceEstimates
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights
variable {L : Type} [Field L] [NumberField L]

theorem field_house_zero_eq : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

/-- Multiplies the first-row node polynomials with multiplicities given by twice the node radii. -/
def integralNodeFactorProduct {k} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) :=
  ∏ v, PolynomialFiltrations.rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

end ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace NodeStepBoxDegree

/-- The node step box is generated and its negative degree is bounded by the sum of the node filtration degrees. -/
theorem node_step_box_generated_and_degree_le {k} (E : h.IntegralNumberFieldNodeFamily k) :
    h.W.IsGeneratedSubspace (IntegralNodeDegreeEstimates.lam E.z E.R) ∧ -h.normalizedLevelObjective (IntegralNodeDegreeEstimates.lam E.z E.R) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) := by
  have hw := fun i : IntegralNodeDegreeEstimates.NodeStepIndices E.R ↦ (E.fin i.1).2 ((E.R i.1 : ℝ) - i.2)
  refine ⟨PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product hw, le_of_eq ?_⟩
  unfold IntegralNodeDegreeEstimates.lam
  rw [h.field_degree_box_eq_sum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LevelSubspaceEstimates.integral_filtration_degree_eq_neg_sum (E.fin v) (E.int v), IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range (E.R v)
    (fun a ↦ h.normalizedLevelObjective ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j ↦ h.normalizedLevelObjective ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end NodeStepBoxDegree

namespace TraceCoordinateBounds

open NumberField in
/-- For a fixed basis, a uniform bound on the houses of matrix entries controls the rational entries after restriction of scalars. -/
theorem exists_restrict_scalars_house_bound : ∃ fieldConstant : ℝ, 1 ≤ fieldConstant ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (N : ℝ),
    (∀ i j, NumberField.house ((t i j : 𝓞 L) : L) ≤ N) → HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) (fieldConstant * N) := by
  obtain ⟨c, hc, hω⟩ := exists_integral_basis_coord_bound h.ω
  obtain ⟨S, hS⟩ := Finite.exists_le fun q ↦ house ((h.ω q : 𝓞 L) : L)
  refine ⟨max 1 (c * S), le_max_left _ _, fun t N hN p q ↦ ?_⟩
  have h0 := (house_nonneg _).trans (hN p.1 q.1)
  rw [restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]
  simp only [Matrix.map_apply, Rat.cast_intCast, restrictScalarsMatrix]
  have h1 : house ((t p.1 q.1 * h.ω q.2 : 𝓞 L) : L) ≤ N * S := by
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (hN _ _) (hS q.2) (house_nonneg _) h0)
  nlinarith [hω (t p.1 q.1 * h.ω q.2) p.2, le_max_right 1 (c * S), mul_le_mul_of_nonneg_left h1 hc]

end TraceCoordinateBounds

namespace ModifiedNodeEvaluation.NodeEvaluationEstimates

namespace NodePullbackLogBounds

/-- Bounds the logarithmic matrix entry and dimension contributions by a quadratic radius times the logarithmic node height. -/
theorem node_entry_log_term_le {R H : ℕ} (hH : 1 ≤ H) {a : ℝ} (ha : 0 ≤ a) {e p j m : ℕ} (he : 1 ≤ e) (he' : e ≤ 2 * R)
    (hp : p ≤ 4 * R) (hj : j ≤ 2 * R) (hm : m ≤ 10 * R) :
    p * (a + j * Real.log (2 * H)) + 3 * mulLogTwiceNat m + 3 * m * Real.log (Fintype.card h.D) ≤
      (4 * a + 608 + 30 * Real.log (Fintype.card h.D)) * (((R : ℝ) + 1) ^ 2 * Real.log (2 * H * ((R : ℝ) + 1))) := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hp' : (p : ℝ) ≤ 4 * R := by exact_mod_cast hp
  have hj' : (j : ℝ) ≤ 2 * R := by exact_mod_cast hj
  have hm' : (m : ℝ) ≤ 10 * R := by exact_mod_cast hm
  have hg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hgℓ : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
  have hℓ : 1 ≤ Real.log (2 * H * ((R : ℝ) + 1)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_one_lt_d9]
  have hq : mulLogTwiceNat m ≤ m * (2 * m) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (Nat.cast_nonneg _)
  have hd : 0 ≤ Real.log (Fintype.card h.D) := by positivity
  have h1 := (by nlinarith : (R : ℝ) ≤ ((R : ℝ) + 1) ^ 2).trans (le_mul_of_one_le_right (by positivity) hℓ)
  nlinarith [mul_le_mul hp' (mul_le_mul hj' hgℓ hg (by linarith)) (by positivity) (by linarith), mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1 hd, mul_le_mul hm' hm' (Nat.cast_nonneg m) (by linarith)]

end NodePullbackLogBounds

/-- A uniform constant bounds the negative degree of each node constraint subspace in the specified range of levels. -/
theorem exists_node_pullback_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorConstrainedLevel e) ≤ nodePullbackDegreeBound h c E := by
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have ha := Real.log_nonneg data_const_le_T
  refine ⟨4 * Real.log fieldConstant + 608 + 30 * Real.log (Fintype.card h.D), by positivity, fun E e he1 hSecondLevelBound ↦ ?_⟩
  obtain ⟨hw, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hc : Fintype.card (IntegralNodeDegreeEstimates.NodeStepIndices E.R) = 2 * E.totalWindowRadius := IntegralNodeDegreeEstimates.card_node_step_indices E.R
  have key := h.toExt.field_degree_pullback_lower_bound _ hw _ (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith)))
    (hnorm _ _ (house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e))
  rw [← node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e, hc, Fintype.card_fin,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at key
  have := NodePullbackLogBounds.node_entry_log_term_le h E.one_le ha (p := 2 * E.totalWindowRadius) (j := e - 1) (m := e + 2 * (2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) (by omega) (by omega)
  push_cast at key this
  unfold nodePullbackDegreeBound
  linarith

namespace ShiftedNodeSubspaceDegrees

theorem node_subspace_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v ↦
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ (E.fin v).2 _)

omit [NumberField L] in
theorem to_field_monomial_mul_matrix (i e e' : ℕ) :
    (toF (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, PolynomialFiltrations.polynomial_mul_matrix_map]
  simp

theorem sum_le_sum_add_of_ordered_entries {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' i : ℕ) :
      -h.normalizedLevelObjective ((E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + (2 * mulLogTwiceNat (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := node_subspace_is_generated h E e
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le _ hG (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos (by
    rw [to_field_monomial_mul_matrix]
    intro p q
    simp only [restrictScalarsMatrix, PolynomialFiltrations.polynomialMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
    split_ifs
    · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
      aesop
    simp)
  rw [to_field_monomial_mul_matrix] at statusFlagWeight
  have hk := h.toExt.field_degree_nonpos_of_generated _
    (SubspaceSystem.IsGeneratedSubspace.inf hG (SubspaceSystem.IsGeneratedSubspace.comap (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e') (SubspaceSystem.IsGeneratedSubspace.bot (Fin e'))))
  have ht : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.divisorConstrainedLevel e)) / Fintype.card h.D := by
    unfold ArithmeticShukta.matrixDefectLogSum ArithmeticShukta.localMatrixDefectReal; positivity
  simp at statusFlagWeight
  linarith

theorem relTendsto_sup_left {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.IsGeneratedSubspace (T i)) {B} (hB : ∀ i, -h.normalizedLevelObjective (T i) ≤ B) :
    -h.normalizedLevelObjective (⨆ i, T i) ≤ Fintype.card ι * (B + 4 * Fintype.card κ) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ (α := ι)]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [h.toExt.field_degree_bot_eq_zero]
  | insert a s ha ih =>
    have hw := SubspaceSystem.IsGeneratedSubspace.generated_finset_sup s fun j _ ↦ hT j
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    have h1 := h.field_degree_sup_inf_with_local_defect (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.inf (hT a) hw)
    grind

end ShiftedNodeSubspaceDegrees

open ShiftedNodeSubspaceDegrees in
/-- The negative degree of the span of shifted node subspaces is controlled by the original negative degree and a uniform step error. -/
theorem exists_shifted_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) ≤ (2 * (E.totalWindowRadius : ℝ) + 1) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + nodeStepDegreeBound h c E 1 := by
  have hc : 0 ≤ 624 + 30 * Real.log (Fintype.card h.D) := by positivity
  refine ⟨2 * (624 + 30 * Real.log (Fintype.card h.D)), by positivity, fun E e he1 hSecondLevelBound ↦ ?_⟩
  have key := relTendsto_sup_left h (fun i : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.totalWindowRadius)))
    (fun _ ↦ SubspaceSystem.IsGeneratedSubspace.map _ (node_subspace_is_generated h E e)) (fun i ↦ sum_le_sum_add_of_ordered_entries h E e _ i)
  have hB := NodePullbackLogBounds.node_entry_log_term_le h E.one_le (a := 4) (by norm_num) (p := e + 2 * E.totalWindowRadius) (j := 0)
    (m := e + (e + 2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) (by omega) (by omega)
  push_cast [Fintype.card_fin, Nat.add_sub_cancel_left] at key hB
  have hS := sum_node_degrees_nonneg h E
  have hℓ := node_height_radius_log_nonneg h E
  have h2 : (0 : ℝ) ≤ 2 * E.totalWindowRadius + 1 := by positivity
  unfold nodeStepDegreeBound PolynomialFiltrations.DivisorFiltrationData.monomialGeneratedLevel
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  nlinarith [mul_log_twice_nat_nonneg (e + (e + 2 * E.totalWindowRadius)), (by positivity : (0 : ℝ) ≤ (e + (e + 2 * E.totalWindowRadius)) * Real.log (Fintype.card h.D)),
    mul_nonneg hc (mul_nonneg (sq_nonneg ((E.totalWindowRadius : ℝ) + 1)) hℓ), mul_nonneg hc hS]

namespace NodeFactorProductHeights


theorem node_constraint_subspace_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e


theorem node_factor_matrix_eq_integral_cast {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    PolynomialFiltrations.polynomialMulMatrix E.divisorVanishingPolynomial e e' = toF (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e') := by
  rw [toF, PolynomialFiltrations.polynomial_mul_matrix_map]
  simp [integralNodeFactorProduct, Polynomial.map_prod, E.cast, PolynomialFiltrations.rowLinearPolynomial, PolynomialFiltrations.DivisorFiltrationData.divisorVanishingPolynomial]

/-- Bounds the house of every multiplication matrix entry of the integral node factor product by an exponential in the total radius. -/
theorem house_node_factor_mul_entry_le {k} (E : h.IntegralNumberFieldNodeFamily k) e e' r j :
    NumberField.house ((PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e' r j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  have hσ v a b : ‖(τ.comp (algebraMap (𝓞 L) L)) (E.integralNodeMatrices v a b)‖ ≤ E.H := (NumberField.norm_embedding_le_house _ τ).trans (E.bound v a b)
  have key (s : Finset (Fin k)) n : ‖((∏ v ∈ s, PolynomialFiltrations.rowLinearPolynomial (E.integralNodeMatrices v) 0 ^ (2 * E.R v)).map (τ.comp (algebraMap (𝓞 L) L))).coeff n‖ ≤
      (2 * (E.H : ℝ)) ^ (∑ v ∈ s, 2 * E.R v) := by
    induction s using Finset.induction_on generalizing n with
    | empty => by_cases hn : n = 0 <;> simp [Polynomial.coeff_one, hn]
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, Finset.sum_insert hw, pow_add, mul_comm (_ ^ _) (Finset.prod s _), mul_comm ((2 * (E.H : ℝ)) ^ _)]
      simpa [PolynomialFiltrations.rowLinearPolynomial] using norm_coeff_mul_linear_pow_le ih (hσ w 0 0) (hσ w 0 1) (2 * E.R w) n
  have := key Finset.univ (r - j)
  rw [← Finset.mul_sum, Polynomial.coeff_map] at this
  simp only [PolynomialFiltrations.polynomialMulMatrix, Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact this
  · simp

end NodeFactorProductHeights


open NodeFactorProductHeights in
/-- The negative degree of a saturated node subspace is bounded by that of its shifted span plus a uniform step error. -/
theorem exists_saturated_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) ≤ -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) + nodeStepDegreeBound h c E 1 := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have ha := Real.log_nonneg data_const_le_T
  have hc : 0 ≤ 4 * Real.log fieldConstant + 608 + 30 * Real.log (Fintype.card h.D) := by positivity
  refine ⟨_, hc, fun E e he1 hSecondLevelBound ↦ ?_⟩
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have key := h.toExt.field_degree_pullback_lower_bound (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))
    (PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iSup fun _ ↦ SubspaceSystem.IsGeneratedSubspace.map _ (node_constraint_subspace_generated h E e)) _
    (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith))) (hreg _ _ (house_node_factor_mul_entry_le h E e _))
  rw [← node_factor_matrix_eq_integral_cast h E, Real.log_mul (by positivity) (by positivity), Real.log_pow] at key
  have := NodePullbackLogBounds.node_entry_log_term_le h E.one_le ha (p := e + 2 * E.totalWindowRadius) (j := 2 * E.totalWindowRadius)
    (m := e + 2 * (e + 2 * E.totalWindowRadius)) he1 hSecondLevelBound (by omega) le_rfl (by omega)
  push_cast [Fintype.card_fin] at key this
  have hS := sum_node_degrees_nonneg h E
  have hℓ := node_height_radius_log_nonneg h E
  simp only [nodeStepDegreeBound, Nat.cast_one, Real.log_one, mul_zero, add_zero, PolynomialFiltrations.DivisorFiltrationData.divisorGeneratedFamily,
    min_eq_left (by omega : e ≤ 2 * E.totalWindowRadius + 1)]
  nlinarith [mul_nonneg hc hS, mul_nonneg hc (mul_nonneg (sq_nonneg ((E.totalWindowRadius : ℝ) + 1)) hℓ), (Nat.cast_nonneg E.totalWindowRadius : (0 : ℝ) ≤ _)]

end ModifiedNodeEvaluation.NodeEvaluationEstimates
end ShuktaAnalysis.Field
end
end
end
