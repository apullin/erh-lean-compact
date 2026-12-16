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
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- Applies the node's symmetric power matrix to the box of filtration steps at the specified shifted levels. -/
def nodeFrameSubspace (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (PolynomialFiltrations.coordinateProduct fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

/-- Intersects the node frame subspaces with the level scaled by each node's integer weight. -/
def commonLevelSubspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, nodeFrameSubspace E v (n * s v) e

open Polynomial in
/-- Pulls back a coefficient subspace through multiplication by a power of the indeterminate. -/
def monomialTailSubspace (h : NumberFieldLocalShuktaData L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  SubspaceSystem.Sub.pullbackTensorValuation (toF (PolynomialFiltrations.polynomialMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def localAssociatedGradedSubspace (h : NumberFieldLocalShuktaData L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  SubspaceSystem.Sub.map (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) (r - i) 0)) (monomialTailSubspace h i G)

theorem to_field_tensor_functional_zero (e : ℕ) :
    (toF (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0) : Matrix Unit (Fin e) L) = PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, PolynomialFiltrations.tensorFunctional, PolynomialFiltrations.homogeneousEvaluationMatrix, hj]
  · simp [toF, PolynomialFiltrations.tensorFunctional, PolynomialFiltrations.homogeneousEvaluationMatrix, hj, zero_pow hj]

end LevelSubspaceEstimates
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace AffineEvaluationDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem output_filtration_is_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {p : L × L} (hp : E.IsOffDivisor p) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.totalWindowRadius)).image
      (fun e => (E.divisorConstrainedLevel e).map (PolynomialFiltrations.homogeneousEvaluationMatrix p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [PolynomialFiltrations.DivisorFiltrationData.divisor_evaluation_filtration_step E.toDivisorFiltrationData hp]
    by_cases he : E.signedRelRank a ≤ 2 * E.totalWindowRadius
    · exact Or.inl ⟨E.signedRelRank a, he, rfl⟩
    · exact Or.inr (PolynomialFiltrations.DivisorFiltrationData.divisor_level_eval_eq_top E.toDivisorFiltrationData hp (by omega))
  · rw [PolynomialFiltrations.DivisorFiltrationData.divisor_evaluation_filtration_step E.toDivisorFiltrationData hp]
    exact SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorFiltrationData.divisor_families_are_generated E.toDivisorFiltrationData (fun v b => (E.fin v).2 b) 0 (E.signedRelRank a)).2

end AffineEvaluationDegrees
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

theorem is_generated_common_level_subspace (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.IsGeneratedSubspace (commonLevelSubspace E s n e) := by
  unfold commonLevelSubspace nodeFrameSubspace
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

theorem common_level_subspace_neg_radius_top (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) (e : ℕ) : commonLevelSubspace E s (-(m : ℤ)) e = ⊤ := by
  simp only [commonLevelSubspace, nodeFrameSubspace]
  refine iInf_eq_top.mpr fun v => ?_
  have hPrimaryStepRepresentation : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [hPrimaryStepRepresentation, PolynomialFiltrations.coordinate_product_top]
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

theorem zero_evaluation_change_radii_eq (E : h.IntegralNumberFieldNodeFamily k) (R : Fin k → ℕ) (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (R v))
    (h₀ : E.IsOffDivisor (0, 1)) : (nodeFamilyWithRadii E R hR).evaluationFiber (0, 1) = E.evaluationFiber (0, 1) := by
  have h₀' : (nodeFamilyWithRadii E R hR).IsOffDivisor (0, 1) := h₀
  rw [← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ h₀', ← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ h₀]
  have key := PolynomialFiltrations.generated_fiber_shift_of_embedding E.toDivisorFiltrationData (nodeFamilyWithRadii E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [nodeFamilyWithRadii]⟩) (fun v => by simp [nodeFamilyWithRadii])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem zero_evaluation_finitely_generated (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) : h.IsFinitelyGeneratedFiltration (E.evaluationFiber (0, 1)) := by
  exact AffineEvaluationDegrees.output_filtration_is_generated h E h₀

/-- The support radius at `(0, 1)` is bounded by the common scale times the sum of the node weights. -/
theorem zero_evaluation_support_of_node_scales (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (m * s v)) : PolynomialFiltrations.IsBoundedIntegralFiltration (E.evaluationFiber (0, 1)) (m * ∑ v, s v) := by
  have key := PolynomialFiltrations.DivisorFiltrationData.convolution_fiber_has_integral_cutoff (nodeFamilyWithRadii E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (nodeFamilyWithRadii E (fun v => m * s v) hm).IsOffDivisor (0, 1) := h₀
  rw [PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ h₀', zero_evaluation_change_radii_eq E _ hm h₀] at key
  have hAggregateEquality : (nodeFamilyWithRadii E (fun v => m * s v) hm).totalWindowRadius = m * ∑ v, s v := by
    simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum]
  rwa [hAggregateEquality] at key

theorem field_step_degree_eq_zero_outside {y : h.W.M.F} {R : ℕ} (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.normalizedLevelObjective (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.field_degree_top_eq_zero]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.field_degree_bot_eq_zero]

/-- The degree of an integral bounded filtration is the negative sum of its step degrees over the support window. -/
theorem integral_filtration_degree_eq_neg_sum {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) {R : ℕ} (hR : PolynomialFiltrations.IsBoundedIntegralFiltration y R) :
    h.numberFieldFiltrationDegree y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.normalizedLevelObjective (y.step i) := by
  show -∫ a, h.normalizedLevelObjective (y.step a) = _
  rw [hR.intervalIntegral_ite_neg_eq (fun S => h.normalizedLevelObjective S) h.field_degree_bot_eq_zero h.field_degree_top_eq_zero]

theorem unit_subspace_rank_le_one (S : h.W.M.Sub Unit) : RankedSubspaceSystem.subspaceRank S ≤ 1 := by
  calc _ ≤ RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
    _ = 1 := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp

end LevelSubspaceEstimates
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

namespace NodeStepBoxDegree
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The node step box is generated and its negative degree is bounded by the sum of the node filtration degrees. -/
theorem node_step_box_generated_and_degree_le {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) :
    h.W.IsGeneratedSubspace (IntegralNodeDegreeEstimates.lam E.z E.R) ∧ -h.normalizedLevelObjective (IntegralNodeDegreeEstimates.lam E.z E.R) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) := by
  have hw : ∀ i : IntegralNodeDegreeEstimates.NodeStepIndices E.R, h.W.IsGeneratedSubspace ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product hw, le_of_eq ?_⟩
  unfold IntegralNodeDegreeEstimates.lam
  rw [h.field_degree_box_eq_sum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LevelSubspaceEstimates.integral_filtration_degree_eq_neg_sum (E.fin v) (E.int v), IntegralNodeDegreeEstimates.sum_ioc_eq_reverse_range (E.R v)
    (fun a => h.normalizedLevelObjective ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.normalizedLevelObjective ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end NodeStepBoxDegree

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section


noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

namespace TraceCoordinateBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem basis_repr_eq_trace_dual {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L) (y : L) (a : D) :
    b.repr y a = Algebra.trace ℚ L
      (y * (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b a) := by
  have hb := LinearMap.BilinForm.dualBasis_dualBasis_flip (traceForm_nondegenerate ℚ L) b
  have := congrArg (fun e : Module.Basis D ℚ L => e.repr y a) hb
  rw [← this, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

/-- The absolute trace of a product is bounded by the number of embeddings times the product of the houses. -/
theorem abs_trace_mul_le_house_mul (y z : L) :
    |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| ≤
      (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) * (NumberField.house z * NumberField.house y) := by
  have ht := trace_eq_sum_embeddings (K := ℚ) (L := L) (E := ℂ) (x := y * z)
  have h1 : |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ L (y * z))‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [h1, ht]
  calc ‖∑ σ : L →ₐ[ℚ] ℂ, σ (y * z)‖ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (y * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, NumberField.house z * NumberField.house y := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [map_mul, norm_mul, mul_comm]
      have hz := NumberField.norm_embedding_le_house z σ.toRingHom
      have hy := NumberField.norm_embedding_le_house y σ.toRingHom
      exact mul_le_mul hz hy (norm_nonneg _) (NumberField.house_nonneg _)
    _ = _ := by simp

/-- For a fixed basis, a uniform bound on the houses of matrix entries controls the rational entries after restriction of scalars. -/
theorem exists_restrict_scalars_house_bound : ∃ fieldConstant : ℝ, 1 ≤ fieldConstant ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (N : ℝ),
    (∀ i j, NumberField.house ((t i j : 𝓞 L) : L) ≤ N) → HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF t)) (fieldConstant * N) := by
  classical
  haveI := h.basisIndexFintype
  set b := h.b
  set d := (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b
  set n : ℝ := (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ)
  set C : ℝ := n * (∑ a, NumberField.house (d a)) * (∑ c, NumberField.house (b c))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hSd : ∀ a, NumberField.house (d a) ≤ ∑ a', NumberField.house (d a') := fun a =>
    Finset.single_le_sum (f := fun a' => NumberField.house (d a')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ a)
  have hPointwiseUpperBound : ∀ c, NumberField.house (b c) ≤ ∑ c', NumberField.house (b c') := fun c =>
    Finset.single_le_sum (f := fun c' => NumberField.house (b c')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ c)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro κ κ' _ _ t N hN p q
  have hScalarNeZero : 0 ≤ N := (NumberField.house_nonneg _).trans (hN p.1 q.1)
  have hx := hN p.1 q.1
  set x : L := ((t p.1 q.1 : 𝓞 L) : L)
  show |((b.repr (x * b q.2) p.2 : ℚ) : ℝ)| ≤ max 1 C * N
  rw [basis_repr_eq_trace_dual b]
  refine (abs_trace_mul_le_house_mul _ _).trans ?_
  have hxb : NumberField.house (x * b q.2) ≤ N * ∑ c', NumberField.house (b c') :=
    (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hPointwiseUpperBound q.2) (NumberField.house_nonneg _) hScalarNeZero)
  calc n * (NumberField.house (d p.2) * NumberField.house (x * b q.2))
      ≤ n * ((∑ a, NumberField.house (d a)) * (N * ∑ c', NumberField.house (b c'))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hSd p.2) hxb (NumberField.house_nonneg _) ?_) hn
        exact Finset.sum_nonneg fun _ _ => NumberField.house_nonneg _
    _ = C * N := by simp only [C]; ring
    _ ≤ max 1 C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hScalarNeZero

end TraceCoordinateBounds

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

namespace NodePullbackLogBounds

theorem log_two_mul_le_log_height_product (H totalWindowRadius : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) := by
  have hSizeComparedToOne : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusCastNonneg : (0 : ℝ) ≤ totalWindowRadius := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem le_mul_node_height_log_div_log_two (H totalWindowRadius : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) := by
  have hLowerEstimate : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_two_mul_le_log_height_product H totalWindowRadius hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ hLowerEstimate.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx hLowerEstimate.le)

/-- Bounds the logarithmic matrix entry contribution by a quadratic radius times the logarithmic node height. -/
theorem node_entry_log_term_le (H totalWindowRadius e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * totalWindowRadius) {fieldConstant : ℝ} (data_const_le_T : 1 ≤ fieldConstant) :
    ((2 * totalWindowRadius : ℕ) : ℝ) * Real.log (fieldConstant * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log fieldConstant / Real.log 2) * (((totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1))) +
        4 * (((totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1))) := by
  have hSizeComparedToOne : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusCastNonneg : (0 : ℝ) ≤ totalWindowRadius := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) with hℓ
  have hBasePos : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_mul_le_log_height_product H totalWindowRadius hH)
  have hLogScaleNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  have hLogScaleAbsorbed := le_mul_node_height_log_div_log_two H totalWindowRadius hH hLogScaleNonneg
  rw [← hℓ] at hLogScaleAbsorbed
  have hLogPowerProductExpansion : Real.log (fieldConstant * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * totalWindowRadius := by exact_mod_cast he
  have hLogTwiceHeightNonneg : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hLogHeightLeRadiusLog : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hResidueModulusGeTwo : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * totalWindowRadius) * ℓ :=
    mul_le_mul he1 hLogHeightLeRadiusLog hLogTwiceHeightNonneg (by positivity)
  have hUpperEstimate := mul_le_mul_of_nonneg_left hResidueModulusGeTwo (by positivity : (0 : ℝ) ≤ 2 * totalWindowRadius)
  have firstCoordinate := mul_le_mul_of_nonneg_left hLogScaleAbsorbed (by positivity : (0 : ℝ) ≤ 2 * totalWindowRadius)
  have hSupportingCondition : 0 ≤ Real.log fieldConstant / Real.log 2 := div_nonneg hLogScaleNonneg (Real.log_pos (by norm_num)).le
  have fourVertexTensor : (totalWindowRadius : ℝ) * (Real.log fieldConstant / Real.log 2 * ℓ) ≤ ((totalWindowRadius : ℝ) + 1) ^ 2 * (Real.log fieldConstant / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hSizeEstimate : (totalWindowRadius : ℝ) * totalWindowRadius * ℓ ≤ ((totalWindowRadius : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hBasePos
  rw [hLogPowerProductExpansion]; push_cast
  linarith only [firstCoordinate, hUpperEstimate, fourVertexTensor, hSizeEstimate]

theorem dimension_error_le_log_bound (H totalWindowRadius e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (hSecondLevelBound : e ≤ 2 * totalWindowRadius) :
    3 * mulLogTwiceNat (e + 2 * (2 * totalWindowRadius)) ≤ 72 * (((totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1))) := by
  have hSizeComparedToOne : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hRadiusCastNonneg : (0 : ℝ) ≤ totalWindowRadius := Nat.cast_nonneg _
  have hLogTwoLeNodeHeightLog := log_two_mul_le_log_height_product H totalWindowRadius hH
  set ℓ := Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) with hℓ
  have hBasePos : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) hLogTwoLeNodeHeightLog
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * totalWindowRadius) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have hDimensionLeSixRadius : (e : ℝ) + 2 * (2 * totalWindowRadius) ≤ 6 * ((totalWindowRadius : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * totalWindowRadius := by exact_mod_cast hSecondLevelBound
    linarith
  have hPositiveMargin : Real.log (8 * (2 * H * ((totalWindowRadius : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * totalWindowRadius))) ≤ Real.log (8 * (2 * H * ((totalWindowRadius : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have log_node_abs_le_sq : Real.log (2 * ((e : ℝ) + 2 * (2 * totalWindowRadius))) ≤ 4 * ℓ := by linarith
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * totalWindowRadius))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * totalWindowRadius)) * Real.log (2 * ((e : ℝ) + 2 * (2 * totalWindowRadius))) ≤
      (6 * ((totalWindowRadius : ℝ) + 1)) * (4 * ℓ) := mul_le_mul hDimensionLeSixRadius log_node_abs_le_sq hLogArgumentGeOne (by linarith)
  have hnl : ((totalWindowRadius : ℝ) + 1) * ℓ ≤ ((totalWindowRadius : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hBasePos
  simp only [mulLogTwiceNat]; push_cast
  linarith only [hmul, hnl]

/-- Bounds the ambient dimension term multiplied by a nonnegative scalar by a common logarithmic node majorant. -/
theorem dim_mul_le_scaled_node_height_log (H totalWindowRadius e : ℕ) (hH : 1 ≤ H) (hSecondLevelBound : e ≤ 2 * totalWindowRadius) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * totalWindowRadius)) * x ≤
      18 * (x / Real.log 2) * (((totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * H * ((totalWindowRadius : ℝ) + 1))) := by
  have hRadiusCastNonneg : (0 : ℝ) ≤ totalWindowRadius := Nat.cast_nonneg _
  have hxB := le_mul_node_height_log_div_log_two H totalWindowRadius hH hx
  set ℓ := Real.log (2 * H * ((totalWindowRadius : ℝ) + 1)) with hℓ
  have hBasePos : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_mul_le_log_height_product H totalWindowRadius hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have hDimensionLeSixRadius : (e : ℝ) + 2 * (2 * totalWindowRadius) ≤ 6 * ((totalWindowRadius : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * totalWindowRadius := by exact_mod_cast hSecondLevelBound
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * totalWindowRadius)) * x ≤ (6 * ((totalWindowRadius : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul hDimensionLeSixRadius hxB hx (by linarith)
  have r2 : ((totalWindowRadius : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((totalWindowRadius : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end NodePullbackLogBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- A uniform constant bounds the negative degree of each node constraint subspace in the specified range of levels. -/
theorem exists_node_pullback_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorConstrainedLevel e) ≤ nodePullbackDegreeBound h c E := by
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hLowerEstimate : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogBasisSizeNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogScaleNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  have hSupportingCondition : 0 ≤ Real.log fieldConstant / Real.log 2 := div_nonneg hLogScaleNonneg hLowerEstimate.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg hLogBasisSizeNonneg hLowerEstimate.le
  refine ⟨2 * (Real.log fieldConstant / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 hSecondLevelBound
  obtain ⟨hw, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
  have hSectionSpaceEq : E.divisorConstrainedLevel e =
      (IntegralNodeDegreeEstimates.lam E.z E.R).pullbackTensorValuation ((integralNodeConstraintMatrix E.integralNodeMatrices E.R e).map (algebraMap (𝓞 L) L)) :=
    node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e
  have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hPowerOrMembershipBound : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ fieldConstant * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le data_const_le_T hPowerOrMembershipBound
  have hnt : HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))) (fieldConstant * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e i j)
  have key := Ext.field_degree_pullback_lower_bound h.toExt _ hw (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) hN hnt
  have hG : h.normalizedLevelObjective ((IntegralNodeDegreeEstimates.lam E.z E.R).pullbackTensorValuation (toF (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))) = h.normalizedLevelObjective (E.divisorConstrainedLevel e) := by
    rw [hSectionSpaceEq]
  have hNodeIndexCard : Fintype.card (IntegralNodeDegreeEstimates.NodeStepIndices E.R) = 2 * E.totalWindowRadius := IntegralNodeDegreeEstimates.card_node_step_indices E.R
  rw [hG, hNodeIndexCard, Fintype.card_fin] at key
  have l1 := NodePullbackLogBounds.node_entry_log_term_le E.H E.totalWindowRadius e E.one_le (by omega) data_const_le_T
  have scaled_q_le_row_capacity := NodePullbackLogBounds.dimension_error_le_log_bound E.H E.totalWindowRadius e E.one_le he1 hSecondLevelBound
  have code_count_le_two_pow_time := NodePullbackLogBounds.dim_mul_le_scaled_node_height_log E.H E.totalWindowRadius e E.one_le hSecondLevelBound hLogBasisSizeNonneg
  unfold nodePullbackDegreeBound
  push_cast at key l1
  linarith only [key, hConstructionWitness, l1, scaled_q_le_row_capacity, code_count_le_two_pow_time]

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace ShiftedNodeSubspaceDegrees

theorem node_subspace_is_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := by
  unfold PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

theorem defect_nonneg_of_generated {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.matrixDefectLogSum t S := by
  unfold ArithmeticShukta.matrixDefectLogSum ArithmeticShukta.localMatrixDefectReal
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem to_field_monomial_mul_matrix (i e e' : ℕ) :
    (toF (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, PolynomialFiltrations.polynomial_mul_matrix_map]
  simp

theorem restrict_monomial_matrix_entries_le_one (i e e' : ℕ) :
    HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [to_field_monomial_mul_matrix]
  intro p q
  simp only [restrictScalarsMatrix, PolynomialFiltrations.polynomialMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem sum_le_sum_add_of_ordered_entries {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' i : ℕ) :
    h.W.IsGeneratedSubspace ((E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.normalizedLevelObjective ((E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + (2 * mulLogTwiceNat (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := node_subspace_is_generated h E e
  refine ⟨SubspaceSystem.IsGeneratedSubspace.map _ hG, ?_⟩
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le (E.divisorConstrainedLevel e) hG (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (restrict_monomial_matrix_entries_le_one h i e e')
  rw [to_field_monomial_mul_matrix] at statusFlagWeight
  have hk := h.toExt.field_degree_nonpos_of_generated
    (E.divisorConstrainedLevel e ⊓ (⊥ : h.W.M.Sub (Fin e')).pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e'))
    (SubspaceSystem.IsGeneratedSubspace.inf hG (SubspaceSystem.IsGeneratedSubspace.comap _ (SubspaceSystem.IsGeneratedSubspace.bot _)))
  have ht : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.divisorConstrainedLevel e)) / Fintype.card h.D :=
    div_nonneg (defect_nonneg_of_generated h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at statusFlagWeight
  linarith

theorem relTendsto_sup_left {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.IsGeneratedSubspace (T i)) {B : ℝ} (hB : ∀ i, -h.normalizedLevelObjective (T i) ≤ B) (s : Finset ι) :
    h.W.IsGeneratedSubspace (s.sup T) ∧ -h.normalizedLevelObjective (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨SubspaceSystem.IsGeneratedSubspace.bot _, by rw [h.toExt.field_degree_bot_eq_zero]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨SubspaceSystem.IsGeneratedSubspace.sup (hT a) hw, ?_⟩
    have h1 := h.field_degree_sup_inf_with_local_defect (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem mul_log_twice_nat_le_quadratic (m : ℕ) : mulLogTwiceNat m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold mulLogTwiceNat
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem dimension_error_le_log_bound {x e ld S terminalInputIndex G J dimensionLogTerm : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (hSecondLevelBound : e ≤ 2 * x) (hCoordinateBound : 0 ≤ ld)
    (hS : 0 ≤ S) (hCoordinateCountBound : 1 / 2 ≤ terminalInputIndex) (hLogarithmicErrorBound : dimensionLogTerm ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * dimensionLogTerm + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * terminalInputIndex) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hDimensionLeSixRadius : m ≤ 6 * n := by linarith
  have hSquaredSizeComparison : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have hDimensionLogLeSixRadius : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right hDimensionLeSixRadius hCoordinateBound
  have hA : 2 * dimensionLogTerm + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have hAuxiliaryQuantityCondition : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have hFactorLowerBound : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * dimensionLogTerm + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA hFactorLowerBound
  have hRelTendstoZero : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) hAuxiliaryQuantityCondition
  have hRadiusSqLeCube : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hRadiusSqLogLeCubeLog : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hRadiusSqLeCube hCoordinateBound
  have hScaledErrorComparison : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * terminalInputIndex) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * terminalInputIndex := mul_le_mul_of_nonneg_left hCoordinateCountBound (by positivity)
    linarith
  have hRescaledBudget : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have hPointwiseFormula : (2 * x + 1) * (G + (2 * dimensionLogTerm + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * dimensionLogTerm + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end ShiftedNodeSubspaceDegrees

open ShiftedNodeSubspaceDegrees in
/-- The negative degree of the span of shifted node subspaces is controlled by the original negative degree and a uniform step error. -/
theorem exists_shifted_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) ≤ (2 * (E.totalWindowRadius : ℝ) + 1) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) + nodeStepDegreeBound h c E 1 := by
  have hCoordinateBound : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 hSecondLevelBound => ?_⟩
  have shift_scale_tendsto_atTop : E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius) = Finset.univ.sup (fun i : Fin (e + 2 * E.totalWindowRadius - e + 1) =>
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.totalWindowRadius))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (relTendsto_sup_left h (fun i : Fin (e + 2 * E.totalWindowRadius - e + 1) =>
      (E.divisorConstrainedLevel e).map (PolynomialFiltrations.polynomialMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.totalWindowRadius)))
    (fun i => (sum_le_sum_add_of_ordered_entries h E e _ i).1) (fun i => (sum_le_sum_add_of_ordered_entries h E e _ i).2) Finset.univ).2
  rw [← shift_scale_tendsto_atTop] at key
  have hc : e + 2 * E.totalWindowRadius - e + 1 = 2 * E.totalWindowRadius + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
  have hR : 1 ≤ E.totalWindowRadius := by omega
  have hx : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hR
  have hLevelCastBound : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hLevelCastLeTwiceRadius : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast hSecondLevelBound
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.totalWindowRadius : ℝ) + 1) := by nlinarith
  have hCoordinateCountBound : 1 / 2 ≤ Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hLogarithmicErrorBound := mul_log_twice_nat_le_quadratic (e + (e + 2 * E.totalWindowRadius))
  push_cast at hLogarithmicErrorBound
  unfold nodeStepDegreeBound
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact dimension_error_le_log_bound hx hLevelCastBound hLevelCastLeTwiceRadius hCoordinateBound (sum_node_degrees_nonneg h E) hCoordinateCountBound hLogarithmicErrorBound key

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

namespace NodeFactorProductHeights

variable {L : Type} [Field L] [NumberField L]

theorem field_house_zero_eq : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem house_coeff_mul_linear_le (p : (𝓞 L)[X]) (a b : 𝓞 L) {B H : ℝ}
    (hB : ∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((p * (C a * X + C b)).coeff i : 𝓞 L) : L) ≤ 2 * H * B := by
  have hB0 : 0 ≤ B := le_trans (NumberField.house_nonneg _) (hB 0)
  have hOriginOrSign : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have hsplit : p * (C a * X + C b) = C a * (p * X) + C b * p := by ring
  rw [hsplit, coeff_add, coeff_C_mul, coeff_C_mul]
  have hConstantTermHouseBound : NumberField.house (((b * p.coeff i : 𝓞 L)) : L) ≤ H * B := by
    push_cast
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul hb (hB i) (NumberField.house_nonneg _) hOriginOrSign)
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, mul_zero, zero_add]
    nlinarith
  | succ n =>
    rw [coeff_mul_X]
    have hap : NumberField.house (((a * p.coeff n : 𝓞 L)) : L) ≤ H * B := by
      push_cast
      exact (NumberField.house_mul_le _ _).trans (mul_le_mul ha (hB n) (NumberField.house_nonneg _) hOriginOrSign)
    have : NumberField.house (((a * p.coeff n + b * p.coeff (n + 1) : 𝓞 L)) : L) ≤
        NumberField.house (((a * p.coeff n : 𝓞 L)) : L) + NumberField.house (((b * p.coeff (n + 1) : 𝓞 L)) : L) := by
      push_cast
      exact NumberField.house_add_le _ _
    linarith

/-- Multiplying by a power of a bounded linear polynomial increases the coefficient house bound by at most the corresponding power of twice its height. -/
theorem house_coeff_mul_linear_pow_le (a b : 𝓞 L) {H : ℝ} (ha : NumberField.house ((a : 𝓞 L) : L) ≤ H)
    (hb : NumberField.house ((b : 𝓞 L) : L) ≤ H) (m : ℕ) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * (C a * X + C b) ^ m).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ m * B := by
  induction m with
  | zero => intro p B hB i; simpa using hB i
  | succ m ih =>
    intro p B hB i
    rw [pow_succ, ← mul_assoc]
    have := house_coeff_mul_linear_le (p * (C a * X + C b) ^ m) a b (ih p hB) ha hb i
    calc _ ≤ 2 * H * ((2 * H) ^ m * B) := this
      _ = (2 * H) ^ (m + 1) * B := by ring

/-- A product of powers of bounded linear polynomials multiplies the coefficient house bound by at most twice the height raised to the total exponent. -/
theorem house_coeff_mul_linear_prod_pow_le {ι : Type} [DecidableEq ι] (a b : ι → 𝓞 L) (m : ι → ℕ) {H : ℝ}
    (ha : ∀ v, NumberField.house ((a v : 𝓞 L) : L) ≤ H) (hb : ∀ v, NumberField.house ((b v : 𝓞 L) : L) ≤ H)
    (s : Finset ι) :
    ∀ (p : (𝓞 L)[X]) {B : ℝ}, (∀ i, NumberField.house ((p.coeff i : 𝓞 L) : L) ≤ B) →
      ∀ i, NumberField.house (((p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v).coeff i : 𝓞 L) : L) ≤
        (2 * H) ^ (∑ v ∈ s, m v) * B := by
  induction s using Finset.induction_on with
  | empty => intro p B hB i; simpa using hB i
  | insert w s hw ih =>
    intro p B hB i
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    have hRealPartFormula : p * ((C (a w) * X + C (b w)) ^ m w * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) =
        (p * ∏ v ∈ s, (C (a v) * X + C (b v)) ^ m v) * (C (a w) * X + C (b w)) ^ m w := by ring
    rw [hRealPartFormula]
    have := house_coeff_mul_linear_pow_le (a w) (b w) (ha w) (hb w) (m w) _ (ih p hB) i
    calc _ ≤ (2 * H) ^ m w * ((2 * H) ^ (∑ v ∈ s, m v) * B) := this
      _ = (2 * H) ^ (m w + ∑ v ∈ s, m v) * B := by ring

/-- Multiplies the first-row node polynomials with multiplicities given by twice the node radii. -/
def integralNodeFactorProduct {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, PolynomialFiltrations.rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

/-- Bounds the house of every coefficient of the integral node factor product by an exponential in the total radius. -/
theorem house_integral_node_product_coeff_le {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H) (i : ℕ) :
    NumberField.house (((integralNodeFactorProduct integralNodeMatrices R).coeff i : 𝓞 L) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  have h1 : ∀ j, NumberField.house ((((1 : (𝓞 L)[X]).coeff j : 𝓞 L)) : L) ≤ 1 := by
    intro j
    rw [coeff_one]
    split_ifs
    · simpa using (NumberField.house_intCast (K := L) (1 : ℤ)).le
    · simp [field_house_zero_eq]
  have := house_coeff_mul_linear_prod_pow_le (fun v => integralNodeMatrices v 0 0) (fun v => integralNodeMatrices v 0 1) (fun v => 2 * R v)
    (fun v => hg v 0 0) (fun v => hg v 0 1) Finset.univ 1 h1 i
  rw [one_mul, mul_one, ← Finset.mul_sum] at this
  simpa [integralNodeFactorProduct, PolynomialFiltrations.rowLinearPolynomial] using this

/-- Bounds the house of every multiplication matrix entry of the integral node factor product by the corresponding coefficient majorant. -/
theorem house_node_factor_mul_entry_le {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hg : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ H) (e e' : ℕ) (r : Fin e')
    (j : Fin e) :
    NumberField.house (((PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct integralNodeMatrices R) e e' r j : 𝓞 L)) : L) ≤ (2 * H) ^ (2 * ∑ v, R v) := by
  simp only [PolynomialFiltrations.polynomialMulMatrix, coeff_mul_X_pow']
  split_ifs
  · exact house_integral_node_product_coeff_le integralNodeMatrices R hg _
  · have : (0 : ℝ) ≤ (2 * H) ^ (2 * ∑ v, R v) := by positivity
    simpa [field_house_zero_eq] using this

end NodeFactorProductHeights

namespace NodeFactorProductHeights

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem node_constraint_subspace_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := by
  unfold PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

theorem is_generated_shifted_node_span {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) : h.W.IsGeneratedSubspace (E.monomialGeneratedLevel e e') := by
  unfold PolynomialFiltrations.DivisorFiltrationData.monomialGeneratedLevel
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (SubspaceSystem.IsGeneratedSubspace.bot _) (fun _ h1 _ h2 => SubspaceSystem.IsGeneratedSubspace.sup h1 h2) ?_
  intro i _
  exact SubspaceSystem.IsGeneratedSubspace.map _ (node_constraint_subspace_generated h E e)

theorem node_factor_matrix_eq_integral_cast {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    PolynomialFiltrations.polynomialMulMatrix E.divisorVanishingPolynomial e e' = toF (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e') := by
  show _ = (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e e').map (algebraMap (𝓞 L) L)
  rw [PolynomialFiltrations.polynomial_mul_matrix_map]
  congr 1
  simp only [PolynomialFiltrations.DivisorFiltrationData.divisorVanishingPolynomial, integralNodeFactorProduct, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v]
  simp [PolynomialFiltrations.rowLinearPolynomial, toF, Matrix.map_apply]

end NodeFactorProductHeights

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open NodeFactorProductHeights in
/-- The negative degree of a saturated node subspace is bounded by that of its shifted span plus a uniform step error. -/
theorem exists_saturated_node_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) ≤ -h.normalizedLevelObjective (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) + nodeStepDegreeBound h c E 1 := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hLogMatrixConstantNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  have hLogFieldDegreeNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D), by positivity, ?_⟩
  intro k E e he1 hSecondLevelBound
  have hF : E.divisorGeneratedFamily e e =
      (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)).pullbackTensorValuation (toF (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e (e + 2 * E.totalWindowRadius))) := by
    rw [← node_factor_matrix_eq_integral_cast h E]
    simp only [PolynomialFiltrations.DivisorFiltrationData.divisorGeneratedFamily, min_eq_left (by omega : e ≤ 2 * E.totalWindowRadius + 1)]
  have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hTotalRadiusEqSum : E.totalWindowRadius = ∑ v, E.R v := rfl
  have hHouseEstimate : ∀ i j, NumberField.house
      (((PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e (e + 2 * E.totalWindowRadius)) i j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius) := by
    intro i j
    have := house_node_factor_mul_entry_le E.integralNodeMatrices E.R hSizeComparedToOne (fun v a b => E.bound v a b) e _ i j
    rwa [← hTotalRadiusEqSum] at this
  have hPowerMajorantLowerBound : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius) := one_le_pow₀ (by linarith)
  have hN : 1 ≤ fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius) := by nlinarith
  have key := h.toExt.field_degree_pullback_lower_bound (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) (is_generated_shifted_node_span h E e _)
    (PolynomialFiltrations.polynomialMulMatrix (integralNodeFactorProduct E.integralNodeMatrices E.R) e (e + 2 * E.totalWindowRadius)) hN (hreg _ _ hHouseEstimate)
  rw [← hF] at key
  simp only [Fintype.card_fin] at key
  push_cast at key
  have hM : ((e : ℝ) + 2 * (E.totalWindowRadius : ℝ)) * Real.log (fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius)) +
      3 * mulLogTwiceNat (e + 2 * (e + 2 * E.totalWindowRadius)) +
      3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.totalWindowRadius : ℝ))) * Real.log (Fintype.card h.D) ≤
      nodeStepDegreeBound h (4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D)) E 1 := by
    have hGrowthOrNonneg : 0 ≤ 4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D) := by positivity
    have hR1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast (by omega : 1 ≤ E.totalWindowRadius)
    have hLevelCastBound : (1 : ℝ) ≤ e := by exact_mod_cast he1
    have hLevelCastLeTwiceRadius : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast hSecondLevelBound
    set x : ℝ := (E.totalWindowRadius : ℝ) + 1 with hx
    set ℓ := Real.log (2 * (E.H : ℝ) * x) with hℓ
    have hx2 : 2 ≤ x := by linarith
    have hHeightRadiusProductGeFour : 4 ≤ 2 * (E.H : ℝ) * x := by nlinarith
    have hLogMajorantGeOne : 1 ≤ ℓ := by
      have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) hHeightRadiusProductGeFour
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      linarith
    have hLogTwiceHeightNonneg : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hLogHeightLeRadiusLog : Real.log (2 * (E.H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
    have hLogPowerProductExpansion : Real.log (fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius)) =
        Real.log fieldConstant + 2 * (E.totalWindowRadius : ℝ) * Real.log (2 * (E.H : ℝ)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (e : ℝ) + 2 * ((e : ℝ) + 2 * E.totalWindowRadius) := by linarith
    have hn2 : (e : ℝ) + 2 * ((e : ℝ) + 2 * E.totalWindowRadius) ≤ 10 * x := by linarith
    have hLogarithmicErrorBound : mulLogTwiceNat (e + 2 * (e + 2 * E.totalWindowRadius)) ≤ 10 * x * (5 * ℓ) := by
      unfold mulLogTwiceNat
      push_cast
      have log_node_abs_le_sq : Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.totalWindowRadius))) ≤ 5 * ℓ := by
        have hFiveMulLogEqLogPow : 5 * ℓ = Real.log ((2 * (E.H : ℝ) * x) ^ 5) := by
          rw [Real.log_pow]; push_cast; ring
        rw [hFiveMulLogEqLogPow]
        apply Real.log_le_log (by linarith)
        have hDoublePowLeQuadPow : (4 : ℝ) ^ 4 ≤ (2 * (E.H : ℝ) * x) ^ 4 := pow_le_pow_left₀ (by norm_num) hHeightRadiusProductGeFour 4
        have h5 : (4 : ℝ) ^ 4 * (2 * (E.H : ℝ) * x) ≤ (2 * (E.H : ℝ) * x) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right hDoublePowLeQuadPow (by linarith)
        nlinarith
      have hLogArgumentGeOne : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * E.totalWindowRadius))) := Real.log_nonneg (by linarith)
      exact mul_le_mul hn2 log_node_abs_le_sq hLogArgumentGeOne (by linarith)
    have hRadiusSqLogGeOne : 1 ≤ x ^ 2 * ℓ := by nlinarith
    have hP1 : x ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_left hRadiusSqLogGeOne (by linarith : (0 : ℝ) ≤ x)
      nlinarith
    have hP2 : x ^ 2 * ℓ ≤ x ^ 3 * ℓ := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (by positivity : (0 : ℝ) ≤ x ^ 2 * ℓ)
      nlinarith
    have hGrowthComparison : x * ℓ ≤ x ^ 3 * ℓ := by
      have hx1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hx1 (by positivity : (0 : ℝ) ≤ x * ℓ)
      nlinarith
    have hA : (e : ℝ) + 2 * (E.totalWindowRadius : ℝ) ≤ 4 * x := by linarith
    have hSupportingCondition : 0 ≤ (e : ℝ) + 2 * (E.totalWindowRadius : ℝ) := by linarith
    have hRestrictionLogErrorBound : ((e : ℝ) + 2 * (E.totalWindowRadius : ℝ)) * Real.log fieldConstant ≤ 4 * Real.log fieldConstant * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hA hLogMatrixConstantNonneg
      have := mul_le_mul_of_nonneg_left hP1 hLogMatrixConstantNonneg
      linarith
    have hFactorDegreeLogError : ((e : ℝ) + 2 * (E.totalWindowRadius : ℝ)) * (2 * (E.totalWindowRadius : ℝ) * Real.log (2 * (E.H : ℝ))) ≤ 8 * (x ^ 3 * ℓ) := by
      have hb : 2 * (E.totalWindowRadius : ℝ) * Real.log (2 * (E.H : ℝ)) ≤ 2 * x * ℓ :=
        mul_le_mul (by linarith) hLogHeightLeRadiusLog hLogTwiceHeightNonneg (by linarith)
      have := mul_le_mul hA hb (mul_nonneg (by linarith) hLogTwiceHeightNonneg) (by linarith)
      linarith
    have hSecondTriangleEstimate : 3 * mulLogTwiceNat (e + 2 * (e + 2 * E.totalWindowRadius)) ≤ 150 * (x ^ 3 * ℓ) := by linarith
    have hFirstTriangleEstimate : 3 * ((e : ℝ) + 2 * ((e : ℝ) + 2 * (E.totalWindowRadius : ℝ))) * Real.log (Fintype.card h.D) ≤
        30 * Real.log (Fintype.card h.D) * (x ^ 3 * ℓ) := by
      have := mul_le_mul_of_nonneg_right hn2 hLogFieldDegreeNonneg
      have := mul_le_mul_of_nonneg_left hP1 hLogFieldDegreeNonneg
      linarith
    have hS := sum_node_degrees_nonneg h E
    have hScaledErrorAndValuationBounds : nodeStepDegreeBound h (4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D)) E 1 =
        (4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.numberFieldFiltrationDegree (E.z v)) +
          (4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D)) * (x ^ 3 * ℓ) := by
      simp only [nodeStepDegreeBound, hx, hℓ, Nat.cast_one, Real.log_one]; ring
    have hCS : 0 ≤ (4 * Real.log fieldConstant + 158 + 30 * Real.log (Fintype.card h.D)) * x * (∑ v, h.numberFieldFiltrationDegree (E.z v)) := by
      have : 0 ≤ x := by linarith
      positivity
    rw [hLogPowerProductExpansion, mul_add, hScaledErrorAndValuationBounds]
    linarith
  linarith

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
end
end
end
