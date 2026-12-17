module

public import ERH.NumberFieldTransfer.PrimeComponentDegrees
public import ERH.Amplification.NodeInterpolationScales

section
@[expose] public section

open Shukta.RankedSubspaceSystem (subspaceRank lattice_val_eq_subspace_rank rel_toReal_eq_lattice_rel)
open Shukta.PolynomialFiltrations (DivisorFiltrationData homogeneousEvaluationMatrix polynomialMulMatrix linearPolynomialMulMatrix)
open Shukta.IntegralNodeDegreeEstimates (graphComparison lam)
open Shukta.SubspaceSystem.Sub (indexedSubspaceProduct subspace_map_map_eq_mul subspace_map_mono subspace_pullback_pullback_eq_mul)
open Shukta.ValuedFiltration (unitStep)
open Shukta.ArithmeticShukta (localMatrixDefect_ne_top_of_logSum)
open Shukta.NodeReductionEstimates (scalar_shift_compat)

noncomputable section
namespace ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

variable (h : NumberFieldLocalShuktaData L)

namespace EvaluationLogBounds

open Real in
/-- Bounds the logarithmic level term by the radius times the logarithmic node height and gives a lower bound on the latter. -/
theorem level_log_le_radius_height_log {e R H} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * log (2 * H * (R + 1)) ∧
      (e + 1) * log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLeMajorant : log 2 ≤ log (2 * H * (R + 1)) := by bound
  have hℓ : 1 ≤ 2 * log (2 * H * (R + 1)) := by linarith [log_two_gt_d9]
  have : log (2 * (e + 1)) ≤ log ((2 * H * (R + 1)) ^ 2) := log_le_log (by positivity) (by nlinarith)
  rw [log_pow] at this
  push_cast at this
  exact ⟨hℓ, by nlinarith⟩

theorem dimension_error_le_log_bound {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hPositiveLimitOrScale : 0 ≤ l := by linarith
  have hGeodesicComparison : 0 ≤ (2 * a + 8 * b + 10) * n := by positivity
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a2 :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPositiveLimitOrScale hn2) hGeodesicComparison
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (by linarith) hx)
  have two_mul_denom_lt_pow := mul_le_mul_of_nonneg_left hl (by positivity)
  nlinarith

end EvaluationLogBounds

end ModifiedNodeEvaluation.NodeEvaluationEstimates
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

variable (h : NumberFieldLocalShuktaData L)

namespace EvaluationRankLossBounds

theorem map_node_evaluation_matrix {A B} [CommRing A] [CommRing B] (φ : A →+* B) x e :
    (homogeneousEvaluationMatrix x e).map φ = homogeneousEvaluationMatrix (φ x.1, φ x.2) e := by
  ext i j
  simp [homogeneousEvaluationMatrix]

open Finset in
private theorem sum_weighted_le_of_prime_fibers (s : Finset (LiftedFiltration L)) (g : LiftedFiltration L → ℝ) (f : Nat.Primes → ℝ)
    (hf : ∀ P ∈ s.image (fun q ↦ q.1.P), ∑ q ∈ s with q.1.P = P, g q ≤ f P) :
    ∑ q ∈ s, g q * h.normalizedPrimeLogWeight q ≤
      (∑ P ∈ s.image (fun q ↦ q.1.P), Real.log ((P : Nat.Primes) : ℕ) * f P) / Fintype.card h.D := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun q : LiftedFiltration L ↦ q.1.P) (t := s.image fun q ↦ q.1.P)
    (fun q hq ↦ mem_image_of_mem _ hq), sum_div]
  refine sum_le_sum fun P hP ↦ ?_
  calc
    _ = (Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, g q) / Fintype.card h.D := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun q hq ↦ ?_
      simp only [Ext.normalizedPrimeLogWeight, (mem_filter.1 hq).2]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf P hP) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

open ENNReal in
/-- Bounds the weighted sum of local matrix defects by the normalized ambient defect. -/
theorem sum_weighted_matrix_defects_le {κ κ' : Type} [Fintype κ] [Fintype κ'] X (hX : h.W.IsGeneratedSubspace X)
    (t : Matrix κ' κ (𝓞 L)) :
    (∀ q : LiftedFiltration L, (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞) ∧
    ∀ s : Finset (LiftedFiltration L),
      ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal * h.normalizedPrimeLogWeight q ≤
        h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE := h.deg.summable (restrictScalarsMatrix h.ω t) _ (h.is_generated_restriction_image _ hX)
  have hfin (q : LiftedFiltration L) : (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞ :=
    ne_top_of_le_ne_top (localMatrixDefect_ne_top_of_logSum _ hE) (by simpa using h.sum_local_defects_le_rational_defect q.1.P {q} (by simp) t X)
  refine ⟨hfin, fun s ↦ ?_⟩
  have hP (P : Nat.Primes) : ∑ q ∈ s with q.1.P = P, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal ≤
      h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ X) := by
    rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal, ← toReal_sum (fun q _ ↦ hfin q)]
    exact toReal_mono (localMatrixDefect_ne_top_of_logSum _ hE)
      (h.sum_local_defects_le_rational_defect P _ (fun q hq ↦ (Finset.mem_filter.1 hq).2) t X)
  refine (sum_weighted_le_of_prime_fibers h s _ _ (fun P _ ↦ hP P)).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (ArithmeticShukta.summable_log_mul_localMatrixDefect hE).sum_le_tsum _
    (fun P _ ↦ mul_nonneg (Real.log_natCast_nonneg _) toReal_nonneg)

end EvaluationRankLossBounds

private theorem matrix_image_rank_loss_le_defect {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 L)) (X : h.W.M.Sub ι) (q : LiftedFiltration L)
    (hfin : (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞) :
    subspaceRank (X.map (toF t)) - subspaceRank (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal := by
  have hq := ENNReal.toReal_mono hfin ((h.res q).reduction_rel_le_local_matrix_defect t X)
  rwa [RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le ((h.res q).reduction_map_le_and_defect_le t X),
    (h.res q).reduction_preserves_rank] at hq

theorem valuation_rel_matrix_image_le {K} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : ContinuousValuedLattice.rel (A.map t) (B.map t) ≤ ContinuousValuedLattice.rel A B := by
  rw [← rel_toReal_eq_lattice_rel, ← rel_toReal_eq_lattice_rel]
  exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ t A B)

theorem residue_eval_image_le_reduce_image {e : ℕ} (X : h.W.M.Sub (Fin e)) (p : 𝓞 L × 𝓞 L) q :
    ((h.res q).red X).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red (X.map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) := by
  simpa only [toF, EvaluationRankLossBounds.map_node_evaluation_matrix] using (h.res q).reduction_map_le_and_defect_le (homogeneousEvaluationMatrix p e) X

protected def evaluationRankLoss {e : ℕ} (X : h.W.M.Sub (Fin e)) (p : 𝓞 L × 𝓞 L) (q : LiftedFiltration L) : ℝ :=
  subspaceRank (X.map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
    subspaceRank (((h.res q).red X).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))

open EvaluationRankLossBounds Real NumberField Fintype in
/-- The same node step bound controls the negative evaluation degree and the weighted evaluation rank loss. -/
theorem exists_weighted_eval_rank_loss_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    house (p.1 : L) ≤ Hp → house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
      -h.normalizedLevelObjective ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤
        nodeStepDegreeBound h c E Hp ∧
      ∀ s : Finset (LiftedFiltration L),
        ∑ q ∈ s, ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q * h.normalizedPrimeLogWeight q ≤
          nodeStepDegreeBound h c E Hp := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  obtain ⟨c1, hc1, H1⟩ := exists_saturated_node_degree_bound h
  obtain ⟨c2, hc2, H2⟩ := exists_shifted_node_degree_bound h
  obtain ⟨c3, -, H3⟩ := exists_node_pullback_degree_bound h
  have hDenominatorCondition : 0 ≤ log (card h.D) := log_natCast_nonneg _
  have hUniformConstantNonneg := log_nonneg data_const_le_T
  refine ⟨2 * log fieldConstant + 8 * log (card h.D) + 10 + (c1 + c2 + 2 * max 1 c3), by positivity,
    fun {k} E p Hp hp hHp h1 h2 e he1 he ↦ ?_⟩
  let t := homogeneousEvaluationMatrix p e
  let X := E.divisorGeneratedFamily e e
  have hX := (E.toDivisorFiltrationData.divisor_families_are_generated (fun v b ↦ (E.fin v).2 b) e e).1
  have hi := h.toExt.field_degree_nonpos_of_generated (X.map (toF t)) (.map _ hX)
  have hτ : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) X) / card h.D :=
    div_nonneg (SubspaceDegreeConstruction.defect_nonneg_of_generated _ (h.is_generated_restriction_image _ hX)) (Nat.cast_nonneg _)
  have hb : h.normalizedLevelObjective X - h.normalizedLevelObjective (X.map (toF t)) +
      h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) X) / card h.D ≤
        nodeStepDegreeBound h (2 * log fieldConstant + 8 * log (card h.D) + 10) E Hp := by
    have hPointHeightCastGeOne : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
    have hRestrictedEntryBound := hreg t _ (by
      intro u i
      calc house ((t u i : 𝓞 L) : L)
          = house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := rfl
        _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := (house_mul_le _ _).trans (by
            rw [house_pow, house_pow]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) h1 _)
              (pow_le_pow_left₀ (house_nonneg _) h2 _)
              (pow_nonneg (house_nonneg _) _) (pow_nonneg (by linarith) _))
        _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega)
    have statusFlagWeight := h.toExt.field_degree_matrix_defect_le X hX t (mul_pos (by linarith) (pow_pos (by linarith) _)) hRestrictedEntryBound
    have hK := h.toExt.field_degree_nonpos_of_generated _ (hX.inf (.comap (toF t) (.bot _)))
    have hlg : subspaceRank (X.map (toF t)) ≤ 1 := (RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top).trans
      (by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp)
    have hLogPowerProductExpansion : log (fieldConstant * (Hp : ℝ) ^ (e - 1)) = log fieldConstant + ((e - 1 : ℕ) : ℝ) * log Hp := by
      rw [log_mul (by linarith) (pow_pos (by linarith) _).ne', log_pow]
    have hLogEvaluationEntryBoundNonneg : 0 ≤ log (fieldConstant * (Hp : ℝ) ^ (e - 1)) := by
      bound
    push_cast [card_fin, card_unit] at statusFlagWeight
    have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hEnumerationBound : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast he
    obtain ⟨hℓ, hLevelLogTermBound⟩ := EvaluationLogBounds.level_log_le_radius_height_log hEnumerationBound (by exact_mod_cast he1) (Nat.cast_nonneg _) hSizeComparedToOne
    have hLogarithmicErrorBound : mulLogTwiceNat (e + 1) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))) := by
      unfold mulLogTwiceNat
      exact_mod_cast hLevelLogTermBound
    have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by exact_mod_cast (by omega)
    have hLogPointHeightNonneg := log_nonneg hPointHeightCastGeOne
    unfold nodeStepDegreeBound
    linarith [mul_le_mul_of_nonneg_right hem hLogPointHeightNonneg, mul_le_mul_of_nonneg_right hlg hLogEvaluationEntryBoundNonneg,
      mul_le_mul_of_nonneg_right (by linarith : 2 * ((e : ℝ) + 1) ≤ 4 * ((E.totalWindowRadius : ℝ) + 1)) hDenominatorCondition,
      EvaluationLogBounds.dimension_error_le_log_bound (le_add_of_nonneg_left (Nat.cast_nonneg E.totalWindowRadius)) hℓ
        (sum_node_degrees_nonneg h E) hUniformConstantNonneg hDenominatorCondition hLogPointHeightNonneg]
  have hneg : -h.normalizedLevelObjective X ≤ nodeStepDegreeBound h (c1 + c2 + 2 * max 1 c3) E Hp := by
    rw [← node_step_bound_add, ← node_step_bound_add]
    linarith [H1 E e he1 he, H2 E e he1 he, mul_le_mul_of_nonneg_left (H3 E e he1 he) (by positivity : (0 : ℝ) ≤ 2 * E.totalWindowRadius + 1),
      pullback_bound_mul_le_node_step_bound h (c := c3) E hHp, node_step_bound_one_le h hc1 E hHp, node_step_bound_one_le h hc2 E hHp]
  rw [← node_step_bound_add]
  refine ⟨?_, fun s ↦ ?_⟩
  · change -h.normalizedLevelObjective (X.map (toF t)) ≤ _
    linarith
  obtain ⟨hf, hs⟩ := sum_weighted_matrix_defects_le h X hX t
  refine (Finset.sum_le_sum fun q _ ↦ ?_).trans ((hs s).trans ?_)
  · have hq := matrix_image_rank_loss_le_defect h t X q (hf q)
    dsimp only [t] at hq
    rw [map_node_evaluation_matrix] at hq
    exact mul_le_mul_of_nonneg_right hq (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  · linarith

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData

variable (h : NumberFieldLocalShuktaData L)

/-- The total change in constraint ranks over all levels of a node family. -/
def nodeConstraintRankGain {k : ℕ} {K} [Field K] {M' : RankedSubspaceSystem.{0} K} (E : h.IntegralNumberFieldNodeFamily k) (E' : DivisorFiltrationData M' k) :=
  ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e))

variable {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L)
  (E' : DivisorFiltrationData (h.A.res p.1.P).M k)

theorem reduce_node_subspace_le_reduced_node (hE : E.IsNodeFamilyReduction p E') (e : ℕ) : (h.res p).red (E.divisorConstrainedLevel e) ≤ E'.divisorConstrainedLevel e := by
  have hConstructionWitness : (h.res p).red (lam E.z E.R) = lam E'.z E.R := by
    simp [lam, SubspaceReduction.red_box_subspace_eq]
    congr 1
    funext i
    rw [hE.2.1]
    rfl
  rw [node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e,
    node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hE.1 E.one e, hE.2.2, ← hConstructionWitness]
  exact (h.res p).red_inf_comap_le _ _

private theorem constraint_rank_gain_nonneg (hE : E.IsNodeFamilyReduction p E') (e : ℕ) :
    0 ≤ subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e) := by
  apply sub_nonneg.mpr
  rw [← (h.res p).reduction_preserves_rank (E.divisorConstrainedLevel e)]
  exact RankedSubspaceSystem.subspace_rank_mono (h.reduce_node_subspace_le_reduced_node E p E' hE e)

end NumberFieldLocalShuktaData

namespace GenericEvaluationReduction
variable (h : NumberFieldLocalShuktaData L)

end GenericEvaluationReduction

open Shukta

namespace RestrictedBlockMatrices


theorem restrict_scalars_matrix_minus_identity {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] t :
    restrictScalarsMatrix ω (graphComparison t) =
      (graphComparison (restrictScalarsMatrix ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases j with j | j
  · rfl
  · by_cases h : i = j <;> by_cases h' : a = b <;>
      simp [restrictScalarsMatrix, graphComparison, h, h']

end RestrictedBlockMatrices

namespace NodeConstraintRankGains

theorem map_matrix_minus_identity_block {R S} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (graphComparison t).map f = graphComparison (t.map f) := by
  ext i j
  rcases j with j | j
  · rfl
  · by_cases hij : i = j <;> simp [graphComparison, hij]

theorem rank_comap_eq_rank_add_ker {K} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] t (Λ : M.Sub κ) :
    subspaceRank (Λ.pullbackTensorValuation t) = subspaceRank ((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ) -
      subspaceRank (((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ).map (graphComparison t)) := by
  have h1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (graphComparison t) ((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ)
  have h2 := IntegralNodeDegreeEstimates.endomorphism_graph_rank_eq_unit_rank t Λ
  simp_all

variable (h : NumberFieldLocalShuktaData L)

open IntegralNodeDegreeEstimates in
/-- At a fixed rational prime, the sum of node constraint rank gains is bounded by the ambient local matrix defect. -/
theorem sum_node_constraint_rank_gains_le P {k} (E : h.IntegralNumberFieldNodeFamily k) (hSubspaceGenerated : h.W.IsGeneratedSubspace (lam E.z E.R))
    (s : Finset (LiftedFiltration L)) (hs : ∀ p ∈ s, p.1.P = P) e (g : LiftedFiltration L → ℝ)
    (hg : ∀ p ∈ s, g p ≠ 0 → ∃ E' : DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' ∧
      g p = subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)) :
    ∑ p ∈ s, g p ≤
      h.A.localMatrixDefectReal P (graphComparison (restrictScalarsMatrix h.ω (integralNodeConstraintMatrix E.integralNodeMatrices E.R e)))
        (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (NodeStepIndices E.R) (lam E.z E.R))) := by
  open ENNReal in
  set t := integralNodeConstraintMatrix E.integralNodeMatrices E.R e
  set Λ := lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated Λ
  have hfin := localMatrixDefect_ne_top_of_logSum P (h.deg.summable (graphComparison (restrictScalarsMatrix h.ω t)) _
    (ArithmeticShukta.isGeneratedSubspace_direct_sum ArithmeticShukta.isGeneratedSubspace_top (h.is_generated_restriction_image _ hSubspaceGenerated)))
  have hA : h.A.localMatrixDefectENNReal P (restrictScalarsMatrix h.ω (graphComparison t)) (h.e _ S) =
      h.A.localMatrixDefectENNReal P (graphComparison (restrictScalarsMatrix h.ω t)) (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (NodeStepIndices E.R) Λ)) := by
    rw [h.restrict_subspace_direct_sum_eq, map_top, RestrictedBlockMatrices.restrict_scalars_matrix_minus_identity]
    exact ArithmeticShukta.localMatrixDefect_submatrix_reindex P (Equiv.sumProdDistrib (Fin e) (NodeStepIndices E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.sum_local_defects_le_rational_defect P s hs (graphComparison t) S
  rw [hA] at hsum
  have hSideCondition := sum_ne_top.mp (ne_top_of_le_ne_top hfin hsum)
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.unitPaddedProduct p).matrixDefectLogSum (graphComparison t) S).toReal := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases h0 : g p = 0
        · exact h0 ▸ toReal_nonneg
        obtain ⟨E', ⟨hg', hz, hR⟩, hgp⟩ := hg p hp h0
        rw [hgp]
        have hΛ : lam E'.z E.R = (h.res p).red (lam E.z E.R) := by
          unfold lam
          rw [SubspaceReduction.red_box_subspace_eq]
          aesop
        have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).degree_direct_sum_of_generated ((h.res p).red Λ) = (h.res p).red S := by
          rw [(h.res p).reduction_preserves_direct_sum, SubspaceReduction.reduction_top_eq_top2]
        have a1 := rank_comap_eq_rank_add_ker (t.map p.1.ι) ((h.res p).red Λ)
        have a2 := rank_comap_eq_rank_add_ker (t.map (algebraMap (𝓞 L) L)) Λ
        rw [hS, ← map_matrix_minus_identity_block] at a1
        rw [← map_matrix_minus_identity_block] at a2
        have hdef := ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.matrix_image_rank_loss_le_defect
          h (graphComparison t) S p (hSideCondition p hp)
        unfold toF at hdef
        rw [node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e,
          node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hg' E.one e, hR, hΛ, a1, a2, (h.res p).reduction_preserves_rank]
        linarith
    _ = (∑ p ∈ s, (h.unitPaddedProduct p).matrixDefectLogSum (graphComparison t) S).toReal := (toReal_sum hSideCondition).symm
    _ ≤ _ := toReal_mono hfin hsum

end NodeConstraintRankGains

open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace WeightedNodeRankGains
variable (h : NumberFieldLocalShuktaData L)

open Real in
theorem dimension_error_le_log_bound {fieldConstant d H} (data_const_le_T : 1 ≤ fieldConstant) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * log (fieldConstant * (2 * H) ^ (e - 1)) + 3 * mulLogTwiceNat (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * log d ≤
      (80 + 20 * (log fieldConstant + log d) / log 2) * (n : ℝ) ^ 2 * log (2 * H * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h2 := log_pos one_lt_two
  set Λ := log (2 * H * n)
  have hl2 : log 2 ≤ Λ := log_le_log two_pos (by nlinarith)
  have hΛ0 := h2.le.trans hl2
  set a := log fieldConstant / log 2 with ha
  set b := log d / log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg (log_nonneg data_const_le_T) h2.le
  have hb0 : 0 ≤ b := div_nonneg (log_nonneg hd) h2.le
  have hm : (e : ℝ) + 2 * (2 * n) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    linarith
  have hlm : log (2 * ((e : ℝ) + 2 * (2 * n))) ≤ log 6 + Λ :=
    (log_le_log (by linarith) (show _ ≤ 6 * (2 * H * n) by nlinarith)).trans_eq (log_mul (by norm_num) (by nlinarith))
  have h6 : log 6 ≤ 3 * log 2 := by
    rw [← log_rpow two_pos]
    bound
  rw [(show 80 + 20 * (log fieldConstant + log d) / log 2 = 80 + 20 * (a + b) by rw [ha, hb]; ring),
    log_mul (by linarith) (by positivity), log_pow, mulLogTwiceNat]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (add_le_add ((div_mul_cancel₀ _ h2.ne').symm.trans_le (mul_le_mul_of_nonneg_left hl2 ha0) : log fieldConstant ≤ a * Λ)
      (mul_le_mul (show ((e - 1 : ℕ) : ℝ) ≤ 2 * n by exact_mod_cast (by omega)) (log_le_log (by positivity) (by nlinarith) : log (2 * H) ≤ Λ)
        (log_nonneg (by linarith)) (by positivity))) (by positivity : (0 : ℝ) ≤ 2 * n),
    mul_le_mul hm (by linarith : log (2 * ((e : ℝ) + 2 * (2 * n))) ≤ 4 * Λ) (log_nonneg (by linarith)) (by positivity),
    mul_le_mul hm ((div_mul_cancel₀ _ h2.ne').symm.trans_le (mul_le_mul_of_nonneg_left hl2 hb0) : log d ≤ b * Λ) (log_nonneg hd) (by positivity),
    mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ) ≤ n ^ 2) (by positivity : 0 ≤ (2 * a + 18 * b + 72) * Λ),
    (by positivity : 0 ≤ (n : ℝ) ^ 2 * ((4 + 18 * a + 2 * b) * Λ))]

open Real in
/-- A uniform expression in the node degrees, total radius, and height bounds the weighted total of the node constraint rank gains. -/
theorem exists_weighted_node_rank_gain_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    ∃ x : LiftedFiltration L → ℝ, (∀ p, 0 ≤ x p) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ p ∈ s, x p * h.normalizedPrimeLogWeight p ≤
        2 * E.totalWindowRadius * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * log (2 * E.H * E.totalWindowRadius))) ∧
      ∀ p E', E.IsNodeFamilyReduction p E' → x p = h.nodeConstraintRankGain E E' := by
  open Finset in
  classical
  obtain ⟨fieldConstant, data_const_le_T, hN⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  refine ⟨80 + 20 * (log fieldConstant + log (Fintype.card h.D)) / log 2, ?_⟩
  intro k E
  let good (p : LiftedFiltration L) := ∃ E', E.IsNodeFamilyReduction p E'
  let gain (e : ℕ) (p : LiftedFiltration L) :=
    if hp : good p then subspaceRank (hp.choose.divisorConstrainedLevel e) -
      subspaceRank (E.divisorConstrainedLevel e) else 0
  let x (p : LiftedFiltration L) := ∑ e ∈ Icc 1 (2 * E.totalWindowRadius), gain e p
  refine ⟨x, fun p ↦ sum_nonneg fun e _ ↦ ?_, fun s ↦ ?_, fun p E' hE ↦ ?_⟩
  · by_cases hp : good p
    · simpa [gain, hp] using h.constraint_rank_gain_nonneg E p _ hp.choose_spec e
    · simp [gain, hp]
  · simp only [x, sum_mul]
    rw [sum_comm]
    obtain ⟨hW, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
    set c := 80 + 20 * (log fieldConstant + log (Fintype.card h.D)) / log 2
    have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    have key (e : ℕ) (he : e ∈ Icc 1 (2 * E.totalWindowRadius)) :
        ∑ p ∈ s, gain e p * h.normalizedPrimeLogWeight p ≤
          ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * log (2 * E.H * E.totalWindowRadius) := by
      obtain ⟨he1, hSecondLevelBound⟩ := mem_Icc.1 he
      have hConstraintMatrixEntryBound := hN (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e)
      have hm := h.sum_log_pullback_defects_le (lam E.z E.R) hW (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith))) hConstraintMatrixEntryBound
        (s.image fun p ↦ p.1.P)
      rw [IntegralNodeDegreeEstimates.card_node_step_indices, Fintype.card_fin] at hm
      have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast h.basis_card_cast_pos
      have hAggregateLevelErrorBound := dimension_error_le_log_bound data_const_le_T hd hH he1 hSecondLevelBound
      have hle := ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.EvaluationRankLossBounds.sum_weighted_le_of_prime_fibers h s (gain e) _ fun P _ ↦
        NodeConstraintRankGains.sum_node_constraint_rank_gains_le h P E hW (s.filter fun p ↦ p.1.P = P)
          (fun p hp ↦ (mem_filter.1 hp).2) e (gain e) (fun p _ h0 ↦ by
            have hp : good p := by by_contra! hn; exact h0 (by simp [gain, hn])
            exact ⟨hp.choose, hp.choose_spec, by simp [gain, hp]⟩)
      have hr : E.totalWindowRadius = ∑ v, E.R v := rfl
      rw [← hr] at hm
      linarith
    simpa [Nat.card_Icc, nsmul_eq_mul, mul_add] using (Icc 1 (2 * E.totalWindowRadius)).sum_le_card_nsmul _ _ key
  · have hp : good p := ⟨E', hE⟩
    have : hp.choose = E' := by
      have h₁ := hp.choose_spec
      generalize hp.choose = E₁ at h₁ ⊢
      cases E₁; cases E'
      obtain ⟨_, _, _⟩ := h₁
      obtain ⟨_, _, _⟩ := hE
      aesop
    simp [x, gain, hp, this, NumberFieldLocalShuktaData.nodeConstraintRankGain]

end WeightedNodeRankGains

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open Finset in
theorem sum_Icc_one_eq_sum_range_succ n (f : ℕ → ℝ) : ∑ e ∈ Icc 1 n, f e = ∑ e ∈ range n, f (e + 1) := by
  induction n <;> simp_all [sum_range_succ, sum_Icc_succ_top]

variable {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res p.1.P).M k)

/-- The node-family reduction estimates hold for all constants above a threshold. -/
theorem exists_uniform_node_reduction_bounds : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeFamilyReductionBounds fieldConstant := by
  open ContinuousValuedLattice ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction in
  classical
  obtain ⟨c, hc⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  refine ⟨max c 0, fun fieldConstant data_const_le_T k E ↦ ?_⟩
  obtain ⟨ex, hn, hs, heq⟩ := hc E
  refine ⟨ex, hn, fun s ↦ (hs s).trans ?_, fun p E' hE ↦ ?_⟩
  · have : 0 ≤ Real.log (2 * E.H * E.totalWindowRadius) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.totalWindowRadius)
    have hcc := le_trans (le_max_left _ _) data_const_le_T
    bound
  have hR : E'.totalWindowRadius = E.totalWindowRadius := by simp [DivisorFiltrationData.totalWindowRadius, hE.2.2]
  rw [heq p E' hE]
  refine ⟨fun q q' hq hq' ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨hg, hz, -⟩ := hE
    have s1 := DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E' hq'
    have s2 := DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E.toDivisorFiltrationData hq
    have hm v : (E'.z v).slopeMoment = (E.z v).slopeMoment := by rw [hz v]; exact (h.reduceFiltration_mean_eq p _).1
    simp only [hm, hR, ((h.A.res p.1.P).mass)] at s1
    rw [h.W.mass] at s2
    rw [nodeConstraintRankGain, sum_Icc_one_eq_sum_range_succ, Finset.sum_sub_distrib, s1, s2]
    linarith
  have hoff : E.IsOffDivisor ((q.1 : L), (q.2 : L)) := by
    obtain ⟨h0, h1⟩ := hq
    refine ⟨fun h' ↦ h0 ?_, fun v hv ↦ h1 v ?_⟩
    · simp_all
    · have hc : ((E.integralNodeMatrices v 0 0 * q.1 + E.integralNodeMatrices v 0 1 * q.2 : 𝓞 L) : L) = 0 := by
        simp only [DivisorFiltrationData.windowLogLinearForm, E.cast v, toF] at hv
        simp_all
      have := congrArg p.1.ι (by exact_mod_cast hc)
      simp [DivisorFiltrationData.windowLogLinearForm, hE.1 v]
      simpa
  open Finset in
  let r := E.totalWindowRadius
  let qL := ((q.1 : L), (q.2 : L))
  let qp := (p.1.ι q.1, p.1.ι q.2)
  let x := E.evaluationFiber qL
  let y := h.reduceFiltration p x
  let z := E'.evaluationFiber qp
  have hx : x.HasPrimeSupportInClosedInterval r := by
    change (E.evaluationFiber qL).HasPrimeSupportInClosedInterval r
    rw [← E.generated_fiber_eq_of_avoids_nodes hoff]
    exact PolynomialFiltrations.integral_filtration_has_support (E.convolution_fiber_has_integral_cutoff hoff.1)
  have hz : z.HasPrimeSupportInClosedInterval r := by
    change (E'.evaluationFiber qp).HasPrimeSupportInClosedInterval E.totalWindowRadius
    rw [← hR, ← E'.generated_fiber_eq_of_avoids_nodes hq]
    exact PolynomialFiltrations.integral_filtration_has_support (E'.convolution_fiber_has_integral_cutoff hq.1)
  have hy : y.HasPrimeSupportInClosedInterval r :=
    ⟨fun a ha ↦ by change (h.res p).red (x.step a) = ⊤; rw [hx.low a ha, (h.res p).red_top_eq_top],
      fun a ha ↦ by change (h.res p).red (x.step a) = ⊥; rw [hx.high a ha, (h.res p).reduction_bot_eq_bot]⟩
  let g (e : ℕ) := rel ((E'.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix qp e))
    ((h.res p).red ((E.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix qL e)))
  have hstep (a : ℝ) : rel (z.step a) (y.step a) = g (E.signedRelRank a) := by
    have hidx : E'.signedRelRank a = E.signedRelRank a := by
      simp [DivisorFiltrationData.signedRelRank, hR, r]
    change rel ((E'.evaluationFiber qp).step a) ((h.res p).red ((E.evaluationFiber qL).step a)) = _
    rw [E'.divisor_evaluation_filtration_step hq a, E.divisor_evaluation_filtration_step hoff a, hidx]
  have hint : ∫ a, rel (z.step a) (y.step a) =
      ∑ i ∈ Ioc (-(r : ℤ)) r, g ((r - i + 1 : ℤ).toNat) := by
    rw [integral_grid_step_eq_finset_sum one_pos (r := r)]
    · simp [hstep, DivisorFiltrationData.signedRelRank, r]
    · intro a
      rw [hstep, hstep]
      simp [DivisorFiltrationData.signedRelRank]
    · intro a ha
      rw [hz.low a (by simpa using ha), hy.low a (by simpa using ha)]
      simp [rel]
    · intro a ha
      rw [hz.high a (by simpa using ha)]
      simp [rel]
  have hsum : ∑ i ∈ Ioc (-(r : ℤ)) r, g ((r - i + 1 : ℤ).toNat) ≤ h.nodeConstraintRankGain E E' := by
    let gain (e : ℕ) := subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)
    have hg (n : ℕ) : g n ≤ gain n :=
      (rel_le_rel_of_right_ge _ (residue_eval_image_le_reduce_image h _ q p)).trans
        ((valuation_rel_matrix_image_le _ _ _).trans_eq (by
          rw [rel, inf_eq_right.2 (h.reduce_node_subspace_le_reduced_node E p E' hE n), lattice_val_eq_subspace_rank,
            lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank]))
    refine (sum_le_sum fun i _ ↦ hg _).trans_eq ?_
    change (∑ i ∈ Ioc (-(r : ℤ)) r, gain ((r - i + 1 : ℤ).toNat)) =
      ∑ e ∈ Icc 1 (2 * r), gain e
    refine sum_nbij' (fun i : ℤ ↦ (r - i + 1 : ℤ).toNat) (fun e : ℕ ↦ (r : ℤ) + 1 - e)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> intro i hi <;> simp [mem_Ioc, mem_Icc] at hi ⊢ <;> omega
  have hmean : z.slopeMoment = y.slopeMoment := by
    change (E'.evaluationFiber qp).slopeMoment = (h.reduceFiltration p (E.evaluationFiber qL)).slopeMoment
    rw [← E'.generated_fiber_eq_of_avoids_nodes hq, E'.generated_fiber_mean_eq_sum hq.1,
      (h.reduceFiltration_mean_eq p _).1, ← E.generated_fiber_eq_of_avoids_nodes hoff, E.generated_fiber_mean_eq_sum hoff.1]
    exact sum_congr rfl fun v _ ↦ by rw [hE.2.1, (h.reduceFiltration_mean_eq p _).1]
  have hd := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hz hy).1
  rw [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel hmean, hint] at hd
  change dist y z ^ 2 ≤ _
  rw [dist_comm]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) r)])

end NumberFieldLocalShuktaData

end
end
section
open scoped BigOperators NumberField ENNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

namespace RestrictedIndexedProducts

/-- Exchanges the basis index and the product index in a nested product of coordinate types. -/
def swapBasisProductIndex (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (h : Ext L)

open SubspaceSystem in
/-- Restriction of scalars commutes with indexed subspace products after exchanging the product index and the basis coordinate. -/
theorem restrict_indexed_subspace_product_eq {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (indexedSubspaceProduct A) = ArithmeticShukta.reindexShuktaSubspace (swapBasisProductIndex κ h.D J) (indexedSubspaceProduct fun j ↦ h.e κ (A j)) := by
  show _ = Sub.map (reindexingPermutationMatrix ℚ (swapBasisProductIndex κ h.D J)) (indexedSubspaceProduct fun j ↦ h.e κ (A j))
  rw [Sub.indexed_product_eq_inf_pullbacks A, map_finset_inf, perm_eq_reindex, Sub.subspace_map_eq_pullback_inverse (by
    rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id]) (by
    rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]),
    Sub.indexed_product_eq_inf_pullbacks (fun j ↦ h.e κ (A j))]
  simp only [Finset.inf_eq_iInf, RankedSubspaceSystem.matrix_comap_iInf]
  refine iInf_congr fun j ↦ iInf_congr fun _ ↦ ?_
  show h.e (κ × J) ((A j).pullbackTensorValuation (reindexMatrix L fun i ↦ (i, j))) = _
  rw [h.restriction_embedding_comap, BlockReindexing.restrict_scalars_reindex_matrix, subspace_pullback_pullback_eq_mul, reindex_matrix_mul]
  rfl

end RestrictedIndexedProducts

variable (h : NumberFieldLocalShuktaData L)

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

variable (h : NumberFieldLocalShuktaData L)

namespace ShiftSpanMatrixDefects

open Real in
/-- When the dimension is at most four times the squared radius, its dimension-log term is bounded by a multiple of the logarithmic height. -/
theorem mul_log_twice_nat_le_height_log {m : ℕ} {n H} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    mulLogTwiceNat m ≤ 3 * (m : ℝ) * log (2 * H * n) := by
  unfold mulLogTwiceNat
  have hl := log_le_log (by linarith) (show 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 by
    nlinarith [pow_le_pow_left₀ (by linarith) (show n ≤ H * n by nlinarith) 3, show n ^ 2 ≤ n ^ 3 by nlinarith])
  rw [log_pow] at hl
  push_cast at hl
  nlinarith

/-- Absorbs the matrix dimension errors into the standard logarithmic node step bound. -/
theorem dimension_log_error_le_step_bound {n d S l m D : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ d)
    (hS : 0 ≤ S) (hl : 1 / 2 ≤ l) (hm : m ≤ 4 * n ^ 2) (hD : D ≤ 3 * m * l) :
    2 * D + 2 * m * d ≤ (24 + 16 * d) * n * (S + n ^ 2 * l) := by
  have hl0 : 0 ≤ l := by linarith
  have hn3 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h1 : 2 * D ≤ 24 * n ^ 3 * l := by
    nlinarith [mul_le_mul_of_nonneg_right hm hl0, mul_le_mul_of_nonneg_right hn3 hl0]
  have h2 : 2 * m * d ≤ 16 * d * n ^ 3 * l := by
    nlinarith [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right hn3 hd,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 16 * d * n ^ 3 by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (24 + 16 * d) * n by positivity) hS]

end ShiftSpanMatrixDefects

open ShiftSpanMatrixDefects Real in
/-- The normalized ambient defect of the matrix assembling the shifted node span admits a uniform step degree majorant. -/
theorem exists_shift_span_matrix_defect_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L)))
        (h.e _ (indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦ E.divisorConstrainedLevel e)) / Fintype.card h.D ≤
      nodeStepDegreeBound h c E 1 := by
  open Fintype in
  obtain ⟨c, hc, hg⟩ := exists_node_pullback_degree_bound h
  let C := 24 + 16 * log (card h.D)
  refine ⟨2 * max 1 c + C, by dsimp [C]; positivity, fun {k} E e he he' ↦ ?_⟩
  let r := E.totalWindowRadius
  let m := e * (2 * r + 1) + (e + 2 * r)
  let l := log (2 * E.H * ((r : ℝ) + 1))
  have hd : 0 ≤ log (card h.D) := log_natCast_nonneg _
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he₂ : (e : ℝ) ≤ 2 * r := by exact_mod_cast he'
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hl : 1 / 2 ≤ l := by
    linarith [(EvaluationLogBounds.level_log_le_radius_height_log he₂ he₁ (Nat.cast_nonneg _) hH).1]
  have hm : (m : ℝ) ≤ 4 * ((r : ℝ) + 1) ^ 2 := by
    dsimp [m]
    push_cast
    nlinarith
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hlog := mul_log_twice_nat_le_height_log hm₁ hm (by linarith) hH
  change mulLogTwiceNat m ≤ 3 * m * l at hlog
  have herr := dimension_log_error_le_step_bound (by linarith : (1 : ℝ) ≤ r + 1) hd
    (sum_node_degrees_nonneg h E) hl hm hlog
  have hG := NodeFactorProductHeights.node_constraint_subspace_generated h E e
  have hS : h.W.IsGeneratedSubspace (indexedSubspaceProduct fun _ : Fin (e + 2 * r - e + 1) ↦ E.divisorConstrainedLevel e) := SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦ hG
  let t : Matrix _ _ (𝓞 L) := toshiftedReference (scalar_shift_compat e (e + 2 * r))
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le _ hS t one_pos (fun p q ↦ by
    have := NodeReductionEstimates.monomial_block_entries_le_one e (e + 2 * r)
    simp [restrictScalarsMatrix, t]
    rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    aesop)
  have hk := h.toExt.field_degree_nonpos_of_generated _ (hS.inf (.comap (toF t : Matrix _ _ L) (.bot _)))
  have hi := h.toExt.field_degree_nonpos_of_generated _ (hS.map (toF t : Matrix _ _ L))
  have hpi : h.normalizedLevelObjective (indexedSubspaceProduct fun _ : Fin (e + 2 * r - e + 1) ↦ E.divisorConstrainedLevel e) = ∑ _ : Fin (e + 2 * r - e + 1), h.normalizedLevelObjective (E.divisorConstrainedLevel e) := by
    have hw := h.is_generated_restriction_image _ hG
    unfold Ext.normalizedLevelObjective
    rw [RestrictedIndexedProducts.restrict_indexed_subspace_product_eq h.toExt, h.deg.reindex _ _ (.indexedSubspaceProduct fun _ ↦ hw), h.deg.degree_indexed_direct_sum fun _ ↦ hw, Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, card_prod, card_fin] at statusFlagWeight
  have hs : e + 2 * r - e + 1 = 2 * r + 1 := by omega
  conv_rhs at statusFlagWeight => rw [hs]
  conv_rhs at hpi => rw [hs]
  have hmul := mul_le_mul_of_nonneg_left (hg E e he he') (show 0 ≤ 2 * (r : ℝ) + 1 by positivity)
  have hbound := pullback_bound_mul_le_node_step_bound h (c := c) E (Hp := 1) le_rfl
  rw [← node_step_bound_add]
  have hC : nodeStepDegreeBound h C E 1 = C * ((r : ℝ) + 1) *
      (∑ v, h.numberFieldFiltrationDegree (E.z v) + ((r : ℝ) + 1) ^ 2 * l) := by
    simp [nodeStepDegreeBound, r, l]
  rw [hC]
  dsimp [m] at herr
  push_cast at statusFlagWeight hpi herr
  linarith

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open MeasureTheory Polynomial
open scoped NNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

namespace SaturatedSubspaceReduction

variable (h : NumberFieldLocalShuktaData L)

-- creates the aux lemma `integralSaturationPolynomial._proof_1 : NeZero 2` that the original KEEP defs' `Fin 2` literals reuse
def integralSaturationPolynomial : Fin 2 := 0

private theorem map_node_factor_product {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) A) (R : Fin k → ℕ) (e e' : ℕ) :
    (polynomialMulMatrix (∏ v, PolynomialFiltrations.rowLinearPolynomial (g v) 0 ^ (2 * R v)) e e').map φ =
      polynomialMulMatrix (∏ v, PolynomialFiltrations.rowLinearPolynomial ((g v).map φ) 0 ^ (2 * R v)) e e' := by
  simp [PolynomialFiltrations.polynomial_mul_matrix_map, PolynomialFiltrations.rowLinearPolynomial, Polynomial.map_prod]

end SaturatedSubspaceReduction

variable (h : NumberFieldLocalShuktaData L)


end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

namespace ModifiedEvaluationReduction

variable (h : NumberFieldLocalShuktaData L)

end ModifiedEvaluationReduction

variable (h : NumberFieldLocalShuktaData L)

open ModifiedEvaluationReduction in
theorem card_mul_inv_T_pow_five_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → LiftedFiltration L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, ε e q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h c E Hp) ∧
      -h.normalizedLevelObjective ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤
        nodeStepDegreeBound h c E Hp ∧
      ∀ (q : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)))
          ((E'.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  open ContinuousValuedLattice Real in
  obtain ⟨c1, hc1, H1⟩ := exists_weighted_eval_rank_loss_bound h
  obtain ⟨c2, hc2, H2⟩ := SaturatedSubspaceReduction.exists_shift_span_matrix_defect_bound h
  obtain ⟨c3, H3⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  have hc3 : 0 ≤ 2 + 2 * max c3 0 := by positivity
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max c3 0), by positivity, fun {k} E p Hp hp hHp hp1 hp2 ↦ ?_⟩
  obtain ⟨X, hX0, hXs, hX⟩ := H3 E
  refine ⟨fun e q ↦ 2 * (ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q + ((h.unitPaddedProduct q).matrixDefectLogSum
    (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius))) (indexedSubspaceProduct fun _ ↦ E.divisorConstrainedLevel e)).toReal) + X q, fun e he1 he2 ↦ ?_⟩
  obtain ⟨hfin, hsum⟩ := EvaluationRankLossBounds.sum_weighted_matrix_defects_le h _ (SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦
    ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e) (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)))
  obtain ⟨hdeg, hev⟩ := H1 E p Hp hp hHp hp1 hp2 e he1 he2
  refine ⟨fun q ↦ ?_, fun s ↦ ?_, hdeg.trans (node_step_bound_mono_constant h (by linarith) E hHp), fun q E' hE hq ↦ ?_⟩
  · have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (residue_eval_image_le_reduce_image h (E.divisorGeneratedFamily e e) p q)
    rw [(h.res q).reduction_preserves_rank] at h1
    exact add_nonneg (mul_nonneg zero_le_two (add_nonneg (sub_nonneg.2 h1) ENNReal.toReal_nonneg)) (hX0 q)
  · have := hev s
    have := (hsum s).trans (H2 E e he1 he2)
    have := (hXs s).trans (show _ ≤ nodeStepDegreeBound h (2 + 2 * max c3 0) E 1 by
      have hS := sum_node_degrees_nonneg h E
      have hΛ := node_height_radius_log_nonneg h E
      have := le_max_right c3 0
      have := le_max_left c3 0
      have hr : (0 : ℝ) ≤ E.totalWindowRadius := by simp
      have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
      rw [node_step_bound_eq_mul_base]
      unfold nodeHeightDegreeBase
      simp only [Nat.cast_one, log_one, mul_zero, add_zero]
      set S := ∑ v, h.numberFieldFiltrationDegree (E.z v)
      set r : ℝ := (E.totalWindowRadius : ℝ)
      set Λ := log (2 * E.H * (r + 1))
      rcases eq_or_lt_of_le hr with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
        positivity
      · have h1 : (1 : ℝ) ≤ r := by
          aesop
        have : 0 ≤ log (2 * E.H * r) := by bound
        have hl : log (2 * E.H * r) ≤ Λ := log_le_log (by positivity) (by nlinarith)
        have hA : c3 * r ^ 2 * log (2 * E.H * r) ≤ max c3 0 * ((r + 1) ^ 2 * Λ) := by
          have e1 : c3 * r ^ 2 * log (2 * E.H * r) ≤ max c3 0 * r ^ 2 * log (2 * E.H * r) := by
            bound
          have e2 : r ^ 2 * log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
            nlinarith
          nlinarith
        have hB : S + c3 * r ^ 2 * log (2 * E.H * r) ≤ (1 + max c3 0) * (S + (r + 1) ^ 2 * Λ) := by
          nlinarith
        have hB0 : 0 ≤ (1 + max c3 0) * (S + (r + 1) ^ 2 * Λ) :=
          by positivity
        nlinarith)
    have := node_step_bound_one_le h hc2 E hHp
    have := node_step_bound_one_le h hc3 E hHp
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, node_step_bound_eq_mul_base] at *
    linarith
  let n := e + 2 * E.totalWindowRadius
  let t : Matrix (Fin n) (Fin e × Fin (n - e + 1)) (𝓞 L) := toshiftedReference (scalar_shift_compat e n)
  let S := indexedSubspaceProduct fun _ : Fin (n - e + 1) ↦ E.divisorConstrainedLevel e
  let u := polynomialMulMatrix (∏ v, PolynomialFiltrations.rowLinearPolynomial (E.integralNodeMatrices v) 0 ^ (2 * E.R v)) e n
  let red := h.res q
  have hcast : toF u = polynomialMulMatrix E.divisorVanishingPolynomial e n :=
    (SaturatedSubspaceReduction.map_node_factor_product (algebraMap (𝓞 L) L) E.integralNodeMatrices E.R e n).trans (by
      simp only [DivisorFiltrationData.divisorVanishingPolynomial, E.cast])
  have hmap : u.map q.1.ι = polynomialMulMatrix E'.divisorVanishingPolynomial e n :=
    (SaturatedSubspaceReduction.map_node_factor_product q.1.ι E.integralNodeMatrices E.R e n).trans (by
      simp only [DivisorFiltrationData.divisorVanishingPolynomial, hE.1, hE.2.2])
  have hpow : red.red S ≤ indexedSubspaceProduct fun _ : Fin (n - e + 1) ↦ E'.divisorConstrainedLevel e := by
    simp only [S, SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks]
    refine Finset.le_inf fun j hj ↦ ?_
    have hcomap := red.red_inf_comap_le (reindexMatrix (𝓞 L) fun i : Fin e ↦ (i, j)) (E.divisorConstrainedLevel e)
    simp only [toF, reindex_matrix_map] at hcomap
    exact (red.red.mono (Finset.inf_le hj)).trans (hcomap.trans
      (SubspaceSystem.Sub.subspace_pullback_mono _ (h.reduce_node_subspace_le_reduced_node E q E' hE e)))
  have hR : E'.totalWindowRadius = E.totalWindowRadius := by
    simp [DivisorFiltrationData.totalWindowRadius, hE.2.2]
  have hm : min e (2 * E.totalWindowRadius + 1) = e := by omega
  have hF : E.divisorGeneratedFamily e e = (E.monomialGeneratedLevel e n).pullbackTensorValuation (toF u) := by
    rw [hcast, DivisorFiltrationData.divisorGeneratedFamily, hm]
  have hF' : E'.divisorGeneratedFamily e e =
      (E'.monomialGeneratedLevel e n).pullbackTensorValuation (u.map q.1.ι) := by
    rw [hmap, DivisorFiltrationData.divisorGeneratedFamily, hR, hm]
  have hspan : E.monomialGeneratedLevel e n = S.map (toF t) := by
    rw [NodeReductionEstimates.section_extension_eq_monomial_image]
    congr 1
  have hm' : (red.red S).map (t.map q.1.ι) ≤ E'.monomialGeneratedLevel e n := by
    rw [NodeReductionEstimates.section_extension_eq_monomial_image]
    convert subspace_map_mono _ hpow using 2
    ext
    simp [t]
  have hcomap : red.red (E.divisorGeneratedFamily e e) ≤
      (red.red (E.monomialGeneratedLevel e n)).pullbackTensorValuation (u.map q.1.ι) := by
    rw [hF]
    exact red.red_inf_comap_le _ _
  have hrel : rel (red.red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤
      rel (red.red (E.monomialGeneratedLevel e n)) (E'.monomialGeneratedLevel e n) := by
    rw [hF']
    refine (rel_le_rel_of_left_le hcomap _).trans ?_
    rw [← rel_toReal_eq_lattice_rel, ← rel_toReal_eq_lattice_rel]
    exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _)
      (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _)
  have hdef := ENNReal.toReal_mono (hfin q) (red.reduction_rel_le_local_matrix_defect t S)
  rw [rel_toReal_eq_lattice_rel, ← hspan] at hdef
  replace hrel := hrel.trans ((rel_le_rel_of_right_ge _ hm').trans hdef)
  have hgain := (Finset.single_le_sum (fun e _ ↦ h.constraint_rank_gain_nonneg E q E' hE e) (Finset.mem_Icc.2 ⟨he1, he2⟩)).trans_eq (hX q E' hE).symm
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by simpa [Prod.ext_iff] using hp
  have hla := (h.res q).reduction_preserves_rank ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e))
  have hG := PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic (E.saturatedDivisorFamily e) hp'
  have hG' := PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic (E'.saturatedDivisorFamily e) hq
  rw [E.divisor_generated_eval_eq_diagonal e hp', E.divisor_generated_rank_eq_slope] at hG
  rw [E'.divisor_generated_eval_eq_diagonal e hq, E'.divisor_generated_rank_eq_slope] at hG'
  have hg1 := h.constraint_rank_gain_nonneg E q E' hE (e - 1)
  unfold ModifiedEvaluationReduction.evaluationRankLoss PolynomialFiltrations.DivisorFiltrationData.asymptoticSlope at *
  set a := (h.res q).red ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e))
  set b := (E'.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)
  set x := ((h.res q).red (E.divisorGeneratedFamily e e)).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)
  have := rel_triangle_bound a x b
  have : rel x b ≤ _ := valuation_rel_matrix_image_le _ _ _
  have hax := rel_eq_val_sup_sub a x
  rw [sup_eq_left.2 (residue_eval_image_le_reduce_image h (E.divisorGeneratedFamily e e) p q), lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank] at hax
  have hd := val_sub_eq_rel_sub_rel a b
  rw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank] at hd
  rw [valuation_distance_eq_rel_add_rel]
  linarith
end ModifiedNodeEvaluation.NodeEvaluationEstimates
namespace ModifiedNodeEvaluation
open Shukta MetricCone CompleteCAT0Space

variable (h : NumberFieldLocalShuktaData L)

open NodeEvaluationEstimates in
/-- Every relevant modified evaluation step has bounded negative degree and a nonnegative local reduction error majorant with bounded weighted sum. -/
theorem exists_modified_eval_step_bounds : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → LiftedFiltration L → ℝ, ∀ j < 2 * E.totalWindowRadius, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, ε j q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h c E Hp) ∧
      -h.normalizedLevelObjective ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)) ≤ nodeStepDegreeBound h c E Hp ∧
      ∀ (q : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)))
          ((E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)).step (E.totalWindowRadius - j)) ≤ ε j q := by
  obtain ⟨c, hc, herr⟩ := card_mul_inv_T_pow_five_le h
  refine ⟨c, hc, fun {k} E p Hp hp hHp hp1 hp2 ↦ ?_⟩
  obtain ⟨ε, hε⟩ := herr E p Hp hp hHp hp1 hp2
  refine ⟨fun j ↦ ε (j + 1), fun j hj ↦ ?_⟩
  obtain ⟨hn, hs, hd, hr⟩ := hε (j + 1) (by omega) (by omega)
  rw [modified_eval_step_eq_saturated_image E.toDivisorFiltrationData (by simpa [Prod.ext_iff] using hp) j]
  refine ⟨hn, hs, hd, fun q E' hE hq ↦ ?_⟩
  rw [← show E'.totalWindowRadius = E.totalWindowRadius by simp [DivisorFiltrationData.totalWindowRadius, hE.2.2],
    modified_eval_step_eq_saturated_image E' hq j]
  exact hr q E' hE hq

end ModifiedNodeEvaluation
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open ModifiedNodeEvaluation ModifiedNodeEvaluation.NodeEvaluationEstimates

open Finset in
/-- The modified node evaluation degree and its weighted reduction error satisfy the uniform estimate for sufficiently large constants. -/
theorem exists_node_evaluation_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeEvaluationDegreeBound fieldConstant := by
  obtain ⟨c, hc, hb⟩ := exists_modified_eval_step_bounds h
  refine ⟨2 * c, fun C hC k E p Hp hp hHp h1 h2 ↦ ?_⟩
  obtain ⟨ε, hε⟩ := hb E p Hp hp hHp h1 h2
  let n := 2 * E.totalWindowRadius
  let B := nodeStepDegreeBound h c E Hp
  have htotal : (n : ℝ) * B ≤ h.nodeEvaluationDegreeMajorant C E Hp := by
    have := node_height_degree_base_nonneg h E hHp
    dsimp [n, B]
    rw [node_step_bound_eq_mul_base]
    change _ ≤ C * ((E.totalWindowRadius : ℝ) + 1) ^ 2 * nodeHeightDegreeBase h E Hp
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg ((E.totalWindowRadius : ℝ) + 1)) this), mul_nonneg (mul_nonneg hc (by positivity : (0 : ℝ) ≤ E.totalWindowRadius + 1)) this]
  have hsum (f : ℕ → ℝ) (hf : ∀ j < n, f j ≤ B) :
      ∑ j ∈ range n, f j ≤ h.nodeEvaluationDegreeMajorant C E Hp := by
    apply le_trans _ htotal
    simpa [nsmul_eq_mul] using (range n).sum_le_card_nsmul f B fun j hj ↦ hf j (mem_range.1 hj)
  refine ⟨modified_evaluation_finitely_generated h E p hp, ?_, ?_⟩
  · rw [modified_eval_degree_eq_step_sum h E (by simpa [Prod.ext_iff] using hp)]
    exact hsum _ fun j hj ↦ (hε j hj).2.2.1
  · refine ⟨fun q ↦ ∑ j ∈ range n, ε j q, fun q ↦ sum_nonneg fun j hj ↦
      (hε j (mem_range.1 hj)).1 q, fun s ↦ ?_, fun q E' hE hq ↦ ?_⟩
    · simp_rw [sum_mul]
      rw [sum_comm]
      exact hsum _ fun j hj ↦ (hε j hj).2.1 s
    · refine (modified_eval_red_dist_sq_le_step_sum h E p q E' hE hq).trans
        (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ (hε j (mem_range.1 hj)).2.2.2 q E' hE hq) (by positivity))

end NumberFieldLocalShuktaData

end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

def fiberField (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F) S :=
  h.normalizedLevelObjective S + ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (unitStep ((h.res p).red S)) (u p)

private theorem r3_top (ν : h.PrimeLocalPointFamily) p : (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom ⊤) (ν.n p).pt.1 = 0 := by
  rw [FiltrationLift.local_subspace_map_top, ClosedSubspaceSystem.SaturatedLatticeEmbedding.lattice_degree_origin_eq_degree_defect (ν.n p).pt.2]
  exact ν.integerMatrixDegreeDefect p

end AdjustedGridDegrees
open Set
section
open Shukta MetricCone CompleteCAT0Space

end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space

open ValuedFiltration in
/-- Bounds the cone-pairing difference for nested subspaces by their valuation difference times the two filtration support endpoints. -/
theorem step_pairing_gap_bounds_signed {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] u {lo hi} (hEndpointsOrdered : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (unitStep B) u - conePairing (unitStep A) u ∧
      conePairing (unitStep B) u - conePairing (unitStep A) u ≤ hi * (val B - val A) := by
  have hv0 : (u.translateLevels (-lo)).step 0 = ⊤ := by simp_all
  have hv1 : ∀ a, hi - lo < a → (u.translateLevels (-lo)).step a = ⊥ := by bound
  set v := u.translateLevels (-lo)
  set g : ℝ → ℝ := fun a ↦
    (val (B ⊓ v.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ v.step a) - if a ≤ 0 then val A else 0)
  have heq : conePairing (unitStep B) v - conePairing (unitStep A) v = ∫ a, g a := by
    rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf,
      ← integral_sub (integrable_centered_val_inf_step B v) (integrable_centered_val_inf_step A v)]
  let I := (Ioc (0 : ℝ) (hi - lo)).indicator fun _ ↦ val B - val A
  have hI : Integrable I ∧ (∫ a, I a) = (hi - lo) * (val B - val A) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)), by simp [I, hEndpointsOrdered]⟩
  have hg (a : ℝ) : 0 ≤ g a ∧ g a ≤ I a := by
    by_cases h0 : a ≤ 0
    · simp [I, g, h0, top_unique (hv0 ▸ v.anti h0), not_lt_of_ge h0]
    have ha := lt_of_not_ge h0
    by_cases h2 : a ≤ hi - lo
    · have hmono := val_le_val_of_le (inf_le_inf_right (v.step a) hAB)
      have hle := ContinuousValuedLattice.val_inf_increment_le (v.step a) hAB
      simpa [I, g, h0, ha, h2, inf_comm (v.step a)] using And.intro hmono hle
    · simp [I, g, h0, ha, h2, hv1 a (lt_of_not_ge h2)]
  have h1 : 0 ≤ ∫ a, g a := integral_nonneg fun a ↦ (hg a).1
  have h2 := integral_mono (f := g) ((integrable_centered_val_inf_step B v).sub (integrable_centered_val_inf_step A v)) hI.1 fun a ↦ (hg a).2
  rw [hI.2, ← heq] at h2
  rw [← heq] at h1
  simp only [v, pairing_translate_right, slope_moment_unit_step] at h1 h2
  constructor <;> linarith

end AdjustedGridDegrees
section
open Shukta

namespace FiniteJoinDefects


end FiniteJoinDefects
end
namespace PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open ClosedSubspaceSystem in
theorem local_subspace_map_top : B.localSubspaceOrderHom (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.local_image_pure_and_rank_eq (⊤ : M.Sub κ)
  exact h.1.saturated_eq_of_le_of_rank_le isSaturated_base_pow_and_rank.1 h.1.2.1
    (by rw [isSaturated_base_pow_and_rank.2, h.2, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, B.total_valuation_eq_one, mul_one])

open ClosedSubspaceSystem in
theorem local_subspace_map_bot : B.localSubspaceOrderHom (⊥ : M.Sub κ) = ⊥ := by
  have h := B.local_image_pure_and_rank_eq (⊥ : M.Sub κ)
  exact (isSaturated_bot_and_rank_zero.1.saturated_eq_of_le_of_rank_le h.1 bot_le
    (by rw [h.2, RankedSubspaceSystem.subspace_rank_bot, isSaturated_bot_and_rank_zero.2])).symm

end PrimeLocalScalarExtension
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

namespace LocalJoinDefectCorrections


end LocalJoinDefectCorrections

/-- The locally adjusted step degree satisfies the join-meet inequality up to four when the correction filtrations are centered and have support width one. -/
theorem adjusted_step_degree_sup_inf (ν : h.PrimeLocalPointFamily) s (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : LiftedFiltration L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    fiberField h ν s u S + fiberField h ν s u S' - 4 ≤ fiberField h ν s u (S ⊔ S') + fiberField h ν s u (S ⊓ S') := by
  open SubspaceSystem.Sub in
  classical
  let d (A : h.W.M.Sub Unit) (p : LiftedFiltration L) :=
    (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom A) (ν.n p).pt.1
  let r (A : h.W.M.Sub Unit) (p : LiftedFiltration L) := conePairing (unitStep ((h.res p).red A)) (u p)
  let w := h.normalizedPrimeLogWeight
  let D (p : LiftedFiltration L) := ((h.unitPaddedProduct p).localJoinDefect S S').toReal
  have sum_le (J : Finset (LiftedFiltration L)) (f : h.W.M.Sub Unit → LiftedFiltration L → ℝ)
      (hf : ∀ p ∈ J, f S p + f S' p - D p ≤ f (S ⊔ S') p + f (S ⊓ S') p) :
      (∑ p ∈ J, w p * f S p) + (∑ p ∈ J, w p * f S' p) ≤
        (∑ p ∈ J, w p * f (S ⊔ S') p) + (∑ p ∈ J, w p * f (S ⊓ S') p) + ∑ p ∈ J, w p * D p := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hw : 0 ≤ w p := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (hf p hp) hw]
  have hJ p : (h.unitPaddedProduct p).localJoinDefect S S' =
      (h.unitPaddedProduct p).matrixDefectLogSum (toshiftedReference (foldMatrix ℤ Unit)) (S.degree_direct_sum_of_generated S') := by
    unfold PrimeLocalScalarExtension.localJoinDefect PrimeLocalScalarExtension.matrixDefectLogSum
    rw [PrimeLocalScalarExtension.local_matrix_image_int_cast, PrimeLocalScalarExtension.localization_preserves_direct_sum]
    simp only [toF, map_int_fold_matrix]
    simp only [foldMatrix, matrix_map_direct_sum_fromCols, subspace_map_one]
  have hfin p : (h.unitPaddedProduct p).localJoinDefect S S' ≠ ⊤ := by
    rw [hJ]
    exact (ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.EvaluationRankLossBounds.sum_weighted_matrix_defects_le
      h _ (hS.degree_direct_sum_of_generated hS') _).1 p
  have h1 := sum_le ν.supp d fun p _ ↦ by
    let B := h.unitPaddedProduct p
    have hInf : (h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊓ S') =
        (h.toPlaceEmbedding p).localSubspaceOrderHom S ⊓ (h.toPlaceEmbedding p).localSubspaceOrderHom S' := by
      change B.localSubspaceOrderHom (S ⊓ S') = B.localSubspaceOrderHom S ⊓ B.localSubspaceOrderHom S'
      simpa using B.localization_inf_comap (1 : Matrix Unit Unit (𝓞 L)) S S'
    dsimp only [d]
    rw [hInf]
    exact ClosedSubspaceSystem.lattice_degree_add_le_of_sup_le (B.local_image_pure_and_rank_eq S).1
      (B.local_image_pure_and_rank_eq S').1 (B.local_image_pure_and_rank_eq (S ⊔ S')).1
      (sup_le (B.localSubspaceOrderHom.mono le_sup_left) (B.localSubspaceOrderHom.mono le_sup_right))
      (hfin p) (ν.n p).pt.2
  have h2 := sum_le s r fun p _ ↦ by
    have hj := sup_le ((h.res p).red.mono (le_sup_left (b := S'))) ((h.res p).red.mono (le_sup_right (a := S)))
    have hc := (h.res p).reduction_rel_le_local_matrix_defect (toshiftedReference (foldMatrix ℤ Unit)) (S.degree_direct_sum_of_generated S')
    rw [← hJ] at hc
    simp only [toF, map_int_fold_matrix] at hc
    simp only [foldMatrix, (h.res p).reduction_preserves_direct_sum,
      matrix_map_direct_sum_fromCols, subspace_map_one] at hc
    have ht := ENNReal.toReal_mono (hfin p) hc
    rw [rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, inf_eq_right.2 hj] at ht
    have hm := RankedSubspaceSystem.subspace_rank_modular S S'
    simp only [← (h.res p).reduction_preserves_rank, ← lattice_val_eq_subspace_rank] at hm
    dsimp only [r, D]
    linear_combination (step_pairing_gap_bounds_signed (u p) (hi := lo p + 1) (by linarith) (hlo p) (hhi p) hj).1 +
      (step_pairing_gap_bounds_signed (u p) (hi := lo p + 1) (by linarith) (hlo p) (hhi p)
        (le_inf ((h.res p).red.mono (inf_le_left (b := S'))) ((h.res p).red.mono (inf_le_right (a := S))))).2 + ValuedFiltration.pairing_unit_step_supermodular (u p) ((h.res p).red S) ((h.res p).red S') + ht +
      (lo p + 1) * (ContinuousValuedLattice.val_sup_add_val_inf ((h.res p).red S) ((h.res p).red S') - hm)
  have hdeg := h.field_degree_sup_inf_with_local_defect S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union (Finset.disjoint_left.2 (by grind))] at hdeg
  simp at hdeg
  dsimp only [d, r, w, D] at h1 h2
  unfold fiberField
  linarith

open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

open ValuedFiltration in
/-- The integral of the adjusted step degree equals the negative adjusted filtration degree plus the weighted residue pairings. -/
theorem integral_adjusted_step_degree_eq (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) {y} (hy : h.IsFinitelyGeneratedFiltration y) :
    ∫ a, fiberField h ν s u (y.step a) = -h.localPointAdjustedFiltrationDegree ν y + ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p y) (u p) := by
  classical
  have hb := fun p ↦
    integrable_apply_step_of_finite_range hy.1 (fun S ↦ (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1)
      (by rw [FiltrationLift.local_subspace_map_bot]
          exact ClosedSubspaceSystem.lattice_degree_bot (ν.n p).pt.2)
      (r3_top h ν p)
  have hr : ∀ p a, (h.reduceFiltration p y).step a = (h.res p).red (y.step a) := fun _ _ ↦ rfl
  have hip := fun p ↦ by
    simpa [hr, hIntegratedFormula] using integrable_centered_weighted_tail (h.reduceFiltration p y) (u p)
  have hLP := fun p ↦ (h.toPlaceEmbedding p).busemann_eq_integral_on_degree_zero y hy.1 _ (ν.integerMatrixDegreeDefect p)
  have hd := Ext.integrable_field_degree_steps h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ ↦ (hb p).const_mul (h.normalizedPrimeLogWeight p)
  have hI := integrable_finset_sum s fun p _ ↦ (hip p).const_mul (h.normalizedPrimeLogWeight p)
  simp only [fiberField]
  rw [integral_add (by simp_all) hI, integral_add hd hB,
    integral_finset_sum _ fun p _ ↦ (hb p).const_mul (h.normalizedPrimeLogWeight p),
    integral_finset_sum _ fun p _ ↦ (hip p).const_mul (h.normalizedPrimeLogWeight p)]
  simp [integral_const_mul, ← hLP, pairing_eq_integral_centered_step (h.reduceFiltration _ y), hr, hIntegratedFormula, NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, Ext.numberFieldFiltrationDegree]
  ring

end AdjustedGridDegrees
section
open Shukta MetricCone CompleteCAT0Space


end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

namespace GridBoxPairingTest

def scaledBlockComparison R := Real.toNNReal (4 * R)⁻¹

theorem coe_grid_box_scale {R} (hR : 0 < R) : (scaledBlockComparison R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

open ValuedFiltration in
/-- Centering and scaling a filtration with slopes in the doubled radius interval gives support width at most one. -/
theorem scaled_center_support_width_one {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {B : ValuedFiltration 𝔏} {R} (hR : 0 < R) (hB : HasBoundedSlopeRange B (R + R)) :
    (scaledBlockComparison R • B.centerBySlopeMoment).step ((-(2 * R) - B.slopeMoment) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.slopeMoment) / (4 * R) + 1 < a → (scaledBlockComparison R • B.centerBySlopeMoment).step a = ⊥ := by
  obtain ⟨hB1, hB2⟩ := hB
  have hP : ∀ a, (scaledBlockComparison R • B.centerBySlopeMoment).step a = B.step (a * (4 * R) + B.slopeMoment) := fun a ↦ by
    rw [smul_filtration_step (by simp_all [scaledBlockComparison]), centerBySlopeMoment, step_translate_levels, coe_grid_box_scale hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨by grind, fun a ha ↦ hP a ▸ hB2 _ ?_⟩
  have hm := mul_lt_mul_of_pos_right ha h4
  rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
  linarith

end GridBoxPairingTest

end AdjustedGridDegrees
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open AdjustedGridDegrees

theorem degreeComparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasGridBoxDefectLowerBound fieldConstant := by
  open ValuedFiltration Real in
  refine ⟨96, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro y z δ R hδ hMeshLeRadius hLeftFiltrationGenerated hRightFiltrationGenerated my hGridBound ν s hs
  have hR := hδ.trans_le hMeshLeRadius
  let u p := GridBoxPairingTest.scaledBlockComparison R • (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment
  have hIntegratedFormula : ∀ p, (u p).slopeMoment = 0 := fun p ↦ by
    simp [u, slope_moment_smul, centered_mean_eq_zero (h.residue_unit_total_valuation_eq_one p)]
  have hL p := GridBoxPairingTest.scaled_center_support_width_one hR
    (HasBoundedSlopeRange.box ((rational_filtration_norm_bound h p (y := y) (δ := δ) (R := R)).1 my.2)
      ((rational_filtration_norm_bound h p (y := z) (δ := δ) (R := R)).1 hGridBound.2))
  have hbot : fiberField h ν s u ⊥ = 0 := by
    simp [fiberField, h.field_degree_bot_eq_zero, FiltrationLift.local_subspace_map_bot, SubspaceReduction.reduction_bot_eq_bot,
      unit_step_bot_eq_zero, ClosedSubspaceSystem.lattice_degree_bot (ν.n _).pt.2]
  have htop : fiberField h ν s u ⊤ = 0 := by
    simp [fiberField, h.field_degree_top_eq_zero, r3_top, (h.res _).red_top_eq_top, unit_step_top_eq_const_one,
      pairing_const_eq_mul_moment, hIntegratedFormula]
  have key : (∫ a, fiberField h ν s u (y.step a)) + (∫ a, fiberField h ν s u (z.step a)) - 24 * 4 * R * log (2 * R / δ) ≤
      ∫ a, fiberField h ν s u ((y ⊞₂ z).step a) := by
    obtain ⟨q, hq, hqb⟩ := exists_dyadic_length_log_bound ((one_le_div hδ).mpr hMeshLeRadius)
    obtain ⟨hY, hYt⟩ := my.bounded_int_steps_and_left_eq_top hδ le_rfl
    obtain ⟨hZ, hZt⟩ := hGridBound.bounded_int_steps_and_left_eq_top hδ le_rfl
    have hN := DiscreteLatticeConvolution.int_convolution_sum_lower_bound hY hZ hq (hYt.trans hZt.symm) h.W.IsGeneratedSubspace
      (fun j ↦ ⟨hLeftFiltrationGenerated.2 _, hRightFiltrationGenerated.2 _⟩) (fun a b ha hb ↦ ha.sup hb) (fun a b ha hb ↦ ha.inf hb) _ hbot 4
      (fun a b ha hb ↦ adjusted_step_degree_sup_inf h ν s u hs
        (fun p ↦ (-(2 * R) - (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).slopeMoment) / (4 * R)) (fun p ↦ (hL p).1)
        (fun p ↦ (hL p).2) ha hb)
    rw [Finset.sum_add_distrib] at hN
    have hy' := my.grid_filtration_floor_radius hδ
    have hz' := hGridBound.grid_filtration_floor_radius hδ
    rw [hy'.intervalIntegral_ite_neg_eq hδ _ hbot htop le_rfl, hz'.intervalIntegral_ite_neg_eq hδ _ hbot htop le_rfl,
      (hy'.box hδ hz').intervalIntegral_ite_neg_eq hδ _ hbot htop (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, my.box_step_eq_int_convolution hδ hGridBound,
      mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
    have hA : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * log (2 * R / δ) := by
      have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
      rw [show 2 * (R / δ) = 2 * R / δ by ring, show δ * (24 * (R / δ) * log (2 * R / δ)) =
        24 * R * log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
      simp_all
    nlinarith
  rw [integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hLeftFiltrationGenerated, integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hRightFiltrationGenerated,
    integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula (h.pairing_add_inner_le_pairing_box hLeftFiltrationGenerated hRightFiltrationGenerated)] at key
  have hg p : h.gridBoxReductionDefect p y z R = conePairing (h.reduceFiltration p y) (u p) + conePairing (h.reduceFiltration p z) (u p) -
      conePairing (h.reduceFiltration p (y ⊞₂ z)) (u p) := by
    have hc := centered_innerProd_eq_sub_means (h.residue_unit_total_valuation_eq_one p)
      (h.reduceFiltration p (y ⊞₂ z)) (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment
    rw [centered_idem (h.residue_unit_total_valuation_eq_one p),
      centered_mean_eq_zero (h.residue_unit_total_valuation_eq_one p), mul_zero, sub_zero] at hc
    simp only [NumberFieldLocalShuktaData.gridBoxReductionDefect, u]
    rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_smul_right, GridBoxPairingTest.coe_grid_box_scale hR,
      hc, centered_norm_sq_eq_sub_mean_sq (h.residue_unit_total_valuation_eq_one p), FiltrationUltralimitTheory.radial_norm_box_sq_eq_pairing_sum]
    simp only [centerBySlopeMoment, pairing_translate_right, slope_moment_box_add,
      cone_pairing_comm (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z)]
    ring
  simp_rw [hg, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hl : 0 ≤ R * log (2 * R / δ) :=
    mul_nonneg hR.le (log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  nlinarith

end NumberFieldLocalShuktaData

open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace Ext.ScalarExtendedFiltrations
variable (h : Ext L)

theorem field_extension_preserves_rank U : subspaceRank (h.ext Unit U) = subspaceRank U := by
  have h1 := h.restriction_embedding_rank (h.ext Unit U)
  rw [h.embed_scalar_extension_eq_copies, RankedSubspaceSystem.subspace_rank_product_eq_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  nlinarith [h.basis_card_cast_pos]

theorem scalar_extension_unit_top : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.embed_scalar_extension_eq_copies, map_top]
  simp

theorem field_extension_preserves_inf U V : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies]
  exact SubspaceSystem.Sub.indexed_subspace_product_inf _ _

/-- Extends a rational Shukta filtration to the number field system by applying scalar extension to each step. -/
def scalarExtendFiltration (y : h.A.M.F) : h.W.M.F :=
  ValuedFiltration.mapValuationPreserving (h.ext Unit) (fun U ↦ field_extension_preserves_rank h U) (scalar_extension_unit_top h) y

theorem scalar_extend_filtration_norm_eq (y : h.A.M.F) : radialNorm (scalarExtendFiltration h y) = radialNorm y := by
  have h0 : scalarExtendFiltration h 0 = 0 := ValuedFiltration.map_valuation_preserving_zero _ _ _
  unfold radialNorm
  rw [← h0]
  exact (ValuedFiltration.isometry_map_of_preserves_inf _ _ _ (field_extension_preserves_inf h)).dist_eq y 0

end Ext.ScalarExtendedFiltrations

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open Ext.ScalarExtendedFiltrations in
/-- The discretized realization degree estimate holds for every constant above a threshold. -/
theorem exists_discretized_realization_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasDiscretizedRealizationDegreeBound2 fieldConstant := by
  refine ⟨2000, fun fieldConstant hc x δ θ hδ a hx ↦ ?_⟩
  obtain ⟨hgen, hD⟩ := h.degree_bounds_at_two_thousand.discretized_realization_degree_bound x δ θ hδ a hx
  let y := (h.A.F x).discretizeLevels δ θ hδ
  have hs : h.W.F x = scalarExtendFiltration h.toExt (h.A.F x) :=
    ValuedFiltration.ext (funext fun a ↦ by simp [scalarExtendFiltration, h.extended_realization_step x a hx])
  have hE : ((h.W.F x).discretizeLevels δ θ hδ).truncateRange a =
      scalarExtendFiltration h.toExt (y.truncateRange a) := by
    rw [hs]
    change (scalarExtendFiltration h.toExt y).truncateRange a = _
    exact (ValuedFiltration.map_valuation_preserving_truncate _ _ _ a y).symm
  rw [hE, hs, scalar_extend_filtration_norm_eq]
  refine ⟨⟨?_, fun a ↦ h.is_generated_scalar_extension _ (hgen.2 a)⟩,
    Eq.trans_le ?_ (hD.trans (mul_le_mul_of_nonneg_right hc (add_nonneg (radial_norm_nonneg _) hδ.le)))⟩
  · change (range ((h.ext Unit) ∘ _)).Finite
    rw [range_comp]
    exact hgen.1.image _
  · simp only [Ext.numberFieldFiltrationDegree, scalarExtendFiltration]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ h.field_degree_scalar_extension_eq _ (hgen.2 a))

end NumberFieldLocalShuktaData

open Shukta
namespace NodeCoefficientCuts
variable (h : NumberFieldLocalShuktaData L)

theorem node_subspace_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) :=
  ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e
end NodeCoefficientCuts
namespace FullNodeSubspaceDegrees
variable (h : NumberFieldLocalShuktaData L)

open ModifiedNodeEvaluation in
/-- Bounds the degree of the full node subspace below by the negative sum of node filtration degrees and a uniform logarithmic error. -/
theorem exists_full_node_subspace_degree_lower : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    -∑ v, h.numberFieldFiltrationDegree (E.z v) - c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) ≤ h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  obtain ⟨c, hc, hb⟩ := NodeEvaluationEstimates.exists_node_pullback_degree_bound h
  refine ⟨4 * c, by positivity, fun {k} E ↦ ?_⟩
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with hz | hr
  · have ht : E.divisorConstrainedLevel 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [hz, mul_zero, ht, h.field_degree_top_eq_zero]
    simpa using neg_nonpos.2 (NodeEvaluationEstimates.sum_node_degrees_nonneg h E)
  have H := hb E (2 * E.totalWindowRadius) (by omega) le_rfl
  unfold NodeEvaluationEstimates.nodePullbackDegreeBound at H
  have hr' : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hr
  have hlog := NodeEvaluationEstimates.node_height_radius_log_nonneg h E
  have hsq : ((E.totalWindowRadius : ℝ) + 1) ^ 2 ≤ 4 * (E.totalWindowRadius : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg hc hlog)]

end FullNodeSubspaceDegrees
end
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelSubspaceEstimates
variable {h : NumberFieldLocalShuktaData L} {k : ℕ}

namespace CoefficientSubspaceCuts

/-- Inserts a prefix of zeros before a vector of polynomial coefficients. -/
def zeroPadCoefficientPrefix (h : NumberFieldLocalShuktaData L) q {r} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j ↦ if hj : q ≤ (j : ℕ) then x ⟨j - q, by omega⟩ else 0

theorem eval_zero_matrix_action {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    generated_subspace_action h.W.M.W (toF (𝔽 := L) (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0)) x = fun _ ↦ x ⟨0, he⟩ := by
  funext u
  rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨0, he⟩] <;> simp_all [PolynomialFiltrations.tensorFunctional, Fin.ext_iff]

open Finset in
theorem mem_monomial_tail_iff {q r : ℕ} {G} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (monomialTailSubspace h q G).1 ↔ zeroPadCoefficientPrefix h q x ∈ G.1 := by
  rw [monomialTailSubspace, SubspaceSystem.Sub.mem_subspace_pullback]
  congr! 1
  funext j
  rw [generated_subspace_action_apply]
  simp only [Matrix.map_apply, polynomialMulMatrix, ← pow_add, zeroPadCoefficientPrefix]
  split_ifs with hj
  · rw [sum_eq_single ⟨(j : ℕ) - q, by omega⟩] <;> aesop
  · exact sum_eq_zero (by aesop)

/-- Membership in a leading coefficient subspace is witnessed by a vector with zero earlier coefficients and the prescribed coefficient. -/
theorem mem_leading_coeff_subspace_iff {i r : ℕ} hi {G} {c : Unit → h.W.M.W} :
    c ∈ (localAssociatedGradedSubspace h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  rw [localAssociatedGradedSubspace, SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨zeroPadCoefficientPrefix h i x, mem_monomial_tail_iff.1 hx, fun j hj ↦ ?_, ?_⟩
    · grind [zeroPadCoefficientPrefix]
    · rw [eval_zero_matrix_action (by omega)]
      simp [zeroPadCoefficientPrefix]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j ↦ g ⟨i + j, by omega⟩, ?_, ?_⟩
    · rw [mem_monomial_tail_iff]
      convert hg using 1
      grind [zeroPadCoefficientPrefix]
    · rw [eval_zero_matrix_action (by omega)]
      simp_all

theorem mem_reindexShuktaSubspace_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] σ {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (reindexingPermutationMatrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  simp [SubspaceSystem.Sub.mem_subspace_map, SubspaceDegreeConstruction.action_reindexingPermutationMatrix, Equiv.comp_symm_eq]

theorem mem_leftProjectionSubspace_iff {κ κ'} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((leftBlockProjectionMatrix κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    erw [SubspaceDegreeConstruction.action_leftBlockProjectionMatrix, Sum.elim_comp_inl_inr]
    simp_all
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by erw [SubspaceDegreeConstruction.action_leftBlockProjectionMatrix]
                     rfl⟩

/-- Concatenates the first block and the remaining block into a single finite coordinate type. -/
def finPrefixSumEquiv a r (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_prefix_sum_equiv_symm_of_lt {a r} ha (j : Fin r) (hj : (j : ℕ) < a) :
    (finPrefixSumEquiv a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [finPrefixSumEquiv]

theorem monomial_tail_eq_reindex_pullback {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)).pullbackTensorValuation ((rightBlockInclusionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      monomialTailSubspace h a G := by
  refine SubspaceSystem.Sub.ext fun x ↦ ?_
  erw [SubspaceSystem.Sub.mem_subspace_pullback, SubspaceDegreeConstruction.action_rightBlockInclusionMatrix, mem_reindexShuktaSubspace_iff, mem_monomial_tail_iff]
  congr! 1
  funext j
  obtain ⟨i | k, rfl⟩ := (finPrefixSumEquiv a r ha).surjective j
  · simp [finPrefixSumEquiv, zeroPadCoefficientPrefix, not_le.2 i.isLt]
  · simp [finPrefixSumEquiv, zeroPadCoefficientPrefix]

protected def prefixProjectionSubspace {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin a) :=
  (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)).map
    ((leftBlockProjectionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L))

theorem leading_coeff_subspace_left_projection {a r i : ℕ} (ha : a ≤ r) (hi : i < a) G :
    localAssociatedGradedSubspace h i (CoefficientSubspaceCuts.prefixProjectionSubspace ha G) = localAssociatedGradedSubspace h i G := by
  unfold CoefficientSubspaceCuts.prefixProjectionSubspace
  refine SubspaceSystem.Sub.ext fun c ↦ ?_
  rw [mem_leading_coeff_subspace_iff hi, mem_leading_coeff_subspace_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    obtain ⟨z, hz⟩ := mem_leftProjectionSubspace_iff.1 hg
    refine ⟨_, (mem_reindexShuktaSubspace_iff _).1 hz, fun j hj ↦ ?_, ?_⟩
    · simp_all [fin_prefix_sum_equiv_symm_of_lt ha j (by omega)]
    · simp_all [fin_prefix_sum_equiv_symm_of_lt ha ⟨i, hi.trans_le ha⟩ hi]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inl, mem_leftProjectionSubspace_iff.2 ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inr, ?_⟩, fun j hj ↦ ?_, ?_⟩
    · rw [mem_reindexShuktaSubspace_iff]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (finPrefixSumEquiv a r ha).surjective j
      aesop
    · aesop
    simpa

theorem leading_coeff_subspace_monomial_tail {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    localAssociatedGradedSubspace h j (monomialTailSubspace h a G) = localAssociatedGradedSubspace h (a + j) G := by
  refine SubspaceSystem.Sub.ext fun c ↦ ?_
  rw [mem_leading_coeff_subspace_iff hj, mem_leading_coeff_subspace_iff (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    refine ⟨_, mem_monomial_tail_iff.1 hf, fun t ht ↦ ?_, ?_⟩
    · grind [zeroPadCoefficientPrefix]
    · simp_all [zeroPadCoefficientPrefix]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t ↦ g ⟨a + t, by omega⟩, ?_, fun t ht ↦ h0 _ (by simp_all), ?_⟩
    · rw [mem_monomial_tail_iff]
      convert hg using 1
      grind [zeroPadCoefficientPrefix]
    simp_all

theorem leading_coeff_subspace_fin_one (G : h.W.M.Sub (Fin 1)) : localAssociatedGradedSubspace h 0 G = G.map (reindexingPermutationMatrix L finOneEquiv) := by
  refine SubspaceSystem.Sub.ext fun c ↦ ?_
  rw [mem_leading_coeff_subspace_iff (by norm_num), mem_reindexShuktaSubspace_iff]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    simp_all
  aesop

open Fintype in
/-- The degree of a generated subspace is bounded by the sum of its block pullback and projection degrees plus a dimension error. -/
theorem field_degree_le_block_cut_add_error {a r : ℕ} (ha : a ≤ r) {G : h.W.M.Sub (Fin r)} (hG : h.W.IsGeneratedSubspace G) :
    h.W.IsGeneratedSubspace (CoefficientSubspaceCuts.prefixProjectionSubspace ha G) ∧
      h.normalizedLevelObjective G - r * Real.log 2 ≤
        h.normalizedLevelObjective (monomialTailSubspace h a G) + h.normalizedLevelObjective (CoefficientSubspaceCuts.prefixProjectionSubspace ha G) := by
  let S := G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)
  have hS : h.W.IsGeneratedSubspace S := .map _ hG
  refine ⟨.map _ hS, ?_⟩
  have hdef := div_nonneg (SubspaceDegreeConstruction.defect_nonneg_of_generated
    (restrictScalarsMatrix h.ω (toshiftedReference (leftBlockProjectionMatrix (Fin a) (Fin (r - a)))))
    (h.is_generated_restriction_image _ hS)) (Nat.cast_nonneg (α := ℝ) (card h.D))
  have hdecomp := h.field_degree_block_cut_bound S hS
  dsimp only [S] at hdecomp
  rw [monomial_tail_eq_reindex_pullback, h.field_degree_reindex_eq _ _ hG] at hdecomp
  simp only [card_sum, card_fin, Nat.add_sub_cancel' ha] at hdecomp
  unfold CoefficientSubspaceCuts.prefixProjectionSubspace
  linarith

/-- The degree of a generated coefficient subspace is at most the sum of the leading coefficient subspace degrees plus a dimension-log error. -/
theorem field_degree_le_sum_leading_coeff {r} {G : h.W.M.Sub (Fin r)} (hG : h.W.IsGeneratedSubspace G) :
    h.normalizedLevelObjective G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) := by
  open Finset in
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  obtain rfl | rfl | hr : r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
  · simpa using h.field_degree_nonpos_of_generated G hG
  · simp
    rw [leading_coeff_subspace_fin_one, h.field_degree_reindex_eq _ _ hG]
  · set a := (r + 1) / 2 with hA
    have ha : a ≤ r := by omega
    obtain ⟨hprefix, hD⟩ := field_degree_le_block_cut_add_error ha hG
    have h1 := ih a (by omega) hprefix
    have h2 := ih (r - a) (by omega) (G := monomialTailSubspace h a G) (.comap _ hG)
    have hsplit := sum_range_add (fun i ↦ h.normalizedLevelObjective (localAssociatedGradedSubspace h i G)) a (r - a)
    rw [Nat.add_sub_cancel' ha] at hsplit
    rw [sum_congr rfl fun i hi ↦ by rw [leading_coeff_subspace_left_projection ha (mem_range.1 hi)]] at h1
    rw [sum_congr rfl fun j hj ↦ by rw [leading_coeff_subspace_monomial_tail ha (mem_range.1 hj)]] at h2
    have hc : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      simp_all
    have hb : r - a ≤ a := by omega
    have hm : ((r - a : ℕ) : ℝ) * Nat.clog 2 (r - a) * Real.log 2 ≤ ((r - a : ℕ) : ℝ) * Nat.clog 2 a * Real.log 2 := by gcongr
    rw [hc]
    push_cast [Nat.cast_sub ha] at h2 hm ⊢
    linarith

end CoefficientSubspaceCuts

open CoefficientSubspaceCuts in
/-- A uniform dimension-log error bounds the degree loss from splitting off leading coefficient subspaces and keeping the remaining monomial tail. -/
theorem exists_degree_prefix_tail_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.IsGeneratedSubspace G →
    h.normalizedLevelObjective G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) + h.normalizedLevelObjective (monomialTailSubspace h q G) := by
  refine ⟨1, zero_le_one, fun {r q} hq {G} hG ↦ ?_⟩
  obtain ⟨hp, hD⟩ := field_degree_le_block_cut_add_error hq hG
  have h1 := field_degree_le_sum_leading_coeff hp
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [leading_coeff_subspace_left_projection hq (Finset.mem_range.1 hi)]] at h1
  have : (q : ℝ) * Nat.clog 2 q * Real.log 2 ≤ r * Nat.clog 2 r * Real.log 2 := by gcongr
  linarith

open Polynomial PolynomialFiltrations in
theorem monomial_tail_common_level_eq (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) n {e i} (hi : i ≤ e) :
    monomialTailSubspace h i (commonLevelSubspace E s n e) = commonLevelSubspace E s n (e - i) := by
  unfold monomialTailSubspace commonLevelSubspace
  rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix,
    RankedSubspaceSystem.matrix_comap_iInf]
  refine iInf_congr fun v ↦ ?_
  let U (j : ℕ) := (E.z v).step (((n * (s v : ℤ) : ℤ) : ℝ) - j)
  have hU : Monotone U := fun r t hrt ↦ (E.z v).anti (by gcongr)
  have ht := twisted_frame_pullback_other_pow (g' := 1) (E.det v) hU (by simpa [DivisorFiltrationData.windowLogLinearForm] using h₀.2 v) i (e - i) e (Nat.sub_add_cancel hi).symm
  simpa [rowLinearPolynomial, nodeFrameSubspace,
    PolynomialFamilyGeneration.chartTransformedFamily,
    PolynomialFamilyGeneration.coordinateProductFamily, U] using ht

namespace RescaledNodeRadii
variable {h : NumberFieldLocalShuktaData L} {k : ℕ}

open PolynomialFiltrations in
/-- A step of evaluation at zero is the image of the common level subspace for the rescaled node radii. -/
theorem zero_eval_step_eq_common_level_image (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) n
    (hR : ∀ v, IsBoundedIntegralFiltration (E.z v) (n * s v)) (j : ℕ) :
    (E.evaluationFiber (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubspaceSystem.Sub.map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1)) (commonLevelSubspace E s n (j + 1)) := by
  have key := IntegralNodeDegreeEstimates.output_step_eq_node_evaluation (nodeFamilyWithRadii E (fun v ↦ n * s v) hR) h₀ j
  rw [zero_evaluation_change_radii_eq E _ hR h₀] at key
  simpa [DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum, DivisorFiltrationData.divisorConstrainedLevel, commonLevelSubspace, nodeFrameSubspace] using key

end RescaledNodeRadii
end LevelSubspaceEstimates

namespace AffineEvaluationDegrees
variable (h : NumberFieldLocalShuktaData L)

open Polynomial LevelSubspaceEstimates LevelSubspaceEstimates.CoefficientSubspaceCuts

/-- The degree at the evaluation point `(0, 1)` is bounded by the sum of the node degrees and a uniform logarithmic error. -/
theorem exists_zero_eval_degree_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) := by
  open Finset in
  obtain ⟨c₂, hc₂, htop⟩ := FullNodeSubspaceDegrees.exists_full_node_subspace_degree_lower h
  refine ⟨c₂ + 4, fun {k} E h₀ ↦ ?_⟩
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hl : Real.log 2 ≤ Real.log (2 * E.H * (E.totalWindowRadius + 1)) := Real.log_le_log (by norm_num) (by nlinarith)
  have h1 := ModifiedNodeEvaluation.modified_eval_degree_eq_step_sum h E h₀.1
  rw [E.generated_fiber_eq_of_avoids_nodes h₀] at h1
  have hle := sum_le_sum (s := range (2 * E.totalWindowRadius)) fun j hj ↦ show -h.normalizedLevelObjective ((E.evaluationFiber (0, 1)).step (E.totalWindowRadius - j)) ≤
      h.normalizedLevelObjective (E.divisorConstrainedLevel j) - h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) + 2 * E.totalWindowRadius * Real.log (2 * E.H * (E.totalWindowRadius + 1)) by
    rw [IntegralNodeDegreeEstimates.output_step_eq_node_evaluation E.toDivisorFiltrationData h₀ j]
    have ha := Nat.le_add_left 1 j
    obtain ⟨hp, hcut⟩ := field_degree_le_block_cut_add_error ha (NodeCoefficientCuts.node_subspace_is_generated h E (j + 1))
    have hp' := h.field_degree_reindex_eq finOneEquiv _ hp
    rw [← leading_coeff_subspace_fin_one, leading_coeff_subspace_left_projection ha Nat.zero_lt_one] at hp'
    simp only [localAssociatedGradedSubspace, Nat.sub_zero, to_field_tensor_functional_zero, monomialTailSubspace] at hp'
    rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix,
      pow_zero, PolynomialFiltrations.GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one] at hp'
    have ht : monomialTailSubspace h 1 (E.divisorConstrainedLevel (j + 1)) = E.divisorConstrainedLevel j := by
      change (E.divisorConstrainedLevel (j + 1)).pullbackTensorValuation (toF (polynomialMulMatrix (X ^ 1 : (𝓞 L)[X]) j (j + 1))) = _
      rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix, pow_one]
      simpa [PolynomialFiltrations.linear_mul_matrix_eq_polynomial_mul] using E.toDivisorFiltrationData.divisor_level_comap_off_divisor (α := 1) (β := 0)
        ⟨by simp, fun v ↦ by simpa [DivisorFiltrationData.windowLogLinearForm] using h₀.2 v⟩ j
    rw [ht, ← hp'] at hcut
    push_cast at hcut
    linarith [mul_le_mul (by exact_mod_cast mem_range.1 hj : (j : ℝ) + 1 ≤ 2 * E.totalWindowRadius) hl (by positivity) (by positivity)]
  rw [sum_add_distrib, sum_range_sub' (fun j ↦ h.normalizedLevelObjective (E.divisorConstrainedLevel j)), sum_const, card_range, nsmul_eq_mul, ← h1] at hle
  push_cast at hle
  linarith [htop E, h.field_degree_nonpos_of_generated _ (NodeCoefficientCuts.node_subspace_is_generated h E 0)]

end AffineEvaluationDegrees
end
namespace LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta MetricCone DigitFiltrations

theorem node_frame_pullback_node_factor_eq {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) v a e :
    SubspaceSystem.Sub.pullbackTensorValuation (linearPolynomialMulMatrix (E.g v 0 0) (E.g v 0 1) e) (nodeFrameSubspace E v (a + 1) (e + 1)) = nodeFrameSubspace E v a e := by
  have hm := twisted_frame_pullback_node_linear (E.det v) (fun j : ℕ ↦ (E.z v).step (((a + 1 : ℤ) : ℝ) - j)) e
  rwa [show (fun j : ℕ ↦ (E.z v).step (((a + 1 : ℤ) : ℝ) - ↑(j + 1))) = fun j : ℕ ↦ (E.z v).step ((a : ℝ) - j) by funext j; simp] at hm

open PolynomialFiltrations PolynomialFamilyGeneration

open Polynomial in
/-- Multiplies the first-row linear polynomials of the nodes with the specified level multiplicities. -/
def levelTransitionPolynomial {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

open Finset in
/-- Pullback of the successor common level subspace along the node factor product recovers the preceding common level subspace. -/
theorem common_level_pullback_factor_prod_eq {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) n e :
    SubspaceSystem.Sub.pullbackTensorValuation (polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) =
      commonLevelSubspace E s n e := by
  classical
  unfold commonLevelSubspace
  rw [RankedSubspaceSystem.matrix_comap_iInf]
  congr 1
  funext v
  have transportSlotNode : ∀ (a : ℤ) (e' : ℕ),
      nodeFrameSubspace E v a e' = chartTransformedFamily (E.g v) (fun j : ℕ ↦ (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ ↦ rfl
  rw [transportSlotNode, transportSlotNode]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ ↦ (E.z v).step ((a : ℝ) - (j : ℝ)) := fun a i j hij ↦ (E.z v).anti (by gcongr)
  have hsum :=
    (add_sum_erase _ s (mem_univ v)).symm
  have hp : (∏ w ∈ univ.erase v, rowLinearPolynomial (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ univ.erase v, s w := by
    have := (natDegree_prod_le (univ.erase v) fun w ↦ rowLinearPolynomial (E.g w) 0 ^ s w).trans
      (sum_le_sum fun w _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _)
    omega
  rw [show levelTransitionPolynomial E s = _ from (mul_prod_erase _ (fun w ↦ rowLinearPolynomial (E.g w) 0 ^ s w) (mem_univ v)).symm, ← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hp (e + ∑ w, s w), ← subspace_pullback_pullback_eq_mul,
    twisted_frame_pullback_node_pow (E.det v) (s v) _ (e + ∑ w ∈ univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    twisted_frame_pullback_other_prod_pow (E.det v) (fun i j hij ↦ hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (univ.erase v) (fun w hw ↦ sub_ne_zero.mpr (E.pairwise_distinct_directions (Ne.symm (ne_of_mem_erase hw)))) e _ rfl]
  push_cast
  ring

open GradedMatrixCalculus in
/-- The rank increase across a common level transition is bounded by the sum of the ranks in the added node steps. -/
theorem common_level_succ_rank_le {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) s n e :
    RankedSubspaceSystem.subspaceRank (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) ≤
      RankedSubspaceSystem.subspaceRank (commonLevelSubspace E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        RankedSubspaceSystem.subspaceRank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  let m := e + ∑ v, s v
  let S := commonLevelSubspace E s (n + 1) m
  obtain ⟨-, hj⟩ := simultaneous_jet_matrix_exact (M := h.W.M) E.g E.det E.pairwise_distinct_directions s e
  have ht := pullback_bot_polynomial_mul_matrix (M := h.W.M)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (HomogeneousPolynomialMatrices.first_row_polynomial_ne_zero (E.det v)))
    e (∑ v, s v) ((natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _))
  erw [rank_eq_kernel_part_add_image_rank ht hj S, common_level_pullback_factor_prod_eq E s n e, add_comm]
  gcongr
  let U (v : Fin k) (j : ℕ) := (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ))
  have hle : S.map (simultaneousJetMatrix E.g s m) ≤
      jetBlockProduct s (fun v ↦ coordinateProductFamily (U v) (s v)) := by
    apply matrix_map_le_block_product
    intro v
    refine (subspace_map_mono _ (iInf_le _ v)).trans ?_
    change ((coordinateProductFamily (U v) m).map (homogeneousSubstitutionMatrix (E.g v) m)).map
      (jetExtractionMatrix (E.g v) (s v) m) ≤ _
    rw [subspace_map_map_eq_mul, jetExtractionMatrix, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((homogeneous_substitution_det_ne_zero (E.det v) _).isUnit), Matrix.mul_one]
    exact trunc_map_coordinate_product_family_le (fun i j hij ↦ (E.z v).anti (by gcongr)) _ _
  refine (RankedSubspaceSystem.subspace_rank_mono hle).trans_eq ?_
  rw [rank_jet_block_product]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coordinateProductFamily, rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i ↦ subspaceRank (U v i))]
  simp [U]

open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le)

section Vec
variable {h : NumberFieldLocalShuktaData L}

/-- Returns the first coefficients of a scalar polynomial acting on a fixed module vector. -/
def polynomialCoeffVector e (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r ↦ Q.coeff r • y

theorem coeff_vector_mul_linear_eq_action (p : L × L) {Q : L[X]} {e} (hQ : Q.natDegree < e) y :
    polynomialCoeffVector (e + 1) (pairLinearPolynomial p * Q) y = generated_subspace_action h.W.M.W (linearPolynomialMulMatrix p.1 p.2 e) (polynomialCoeffVector e Q y) := by
  funext ⟨r, hr⟩
  rw [action_linear_mul_matrix_apply]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [polynomialCoeffVector, mul_smul, pairLinearPolynomial, he]
  · by_cases hr1 : r + 1 < e
    · simp [polynomialCoeffVector, coeff_succ_pair_linear_mul, add_smul, mul_smul, hr1]
    · simp [polynomialCoeffVector, coeff_succ_pair_linear_mul, mul_smul, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

variable {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (w : Fin k)

theorem coeff_vector_mem_frame_congr_dim {e₁ e₂} (hee : e₁ = e₂) {Q} {y} {b} :
    polynomialCoeffVector e₁ Q y ∈ (nodeFrameSubspace E w b e₁).1 ↔ polynomialCoeffVector e₂ Q y ∈ (nodeFrameSubspace E w b e₂).1 := by
  aesop

theorem coeff_vector_one_mem_node_frame {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit ↦ y) ∈ ((E.z w).step (a : ℝ)).1) :
    polynomialCoeffVector 1 (1 : L[X]) y ∈ (nodeFrameSubspace E w a 1).1 := by
  rw [nodeFrameSubspace, symm_power_matrix_one_eq_one, SubspaceSystem.Sub.subspace_map_one, mem_coordinate_product_iff]
  intro j
  fin_cases j
  simpa [polynomialCoeffVector] using hy

theorem coeff_vector_mul_linear_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (p : L × L) j :
    polynomialCoeffVector (e + j) (pairLinearPolynomial p ^ j * Q) y ∈ (nodeFrameSubspace E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, coeff_vector_mul_linear_eq_action p ((natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_pow_le p j) le_rfl)).trans_lt (by omega))]
    refine SubspaceSystem.Sub.mem_subspace_pullback.1 ?_
    erw [pullback_linear_map_symm_power (E.det w)]
    exact SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (subspace_map_mono _ (frame_le_pullback_linear_mul _ _ _ _ _)) ih

/-- A power of the node factor raises both the node frame level and the coefficient dimension by its exponent. -/
theorem coeff_vector_mul_node_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (j : ℕ) :
    polynomialCoeffVector (e + j) (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (nodeFrameSubspace E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [← node_frame_pullback_node_factor_eq E w (b + j) (e + j)] at ih
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.cast_succ, ← add_assoc, coeff_vector_mul_linear_eq_action _ ((natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_pow_le _ j) le_rfl)).trans_lt (by omega))]
    exact SubspaceSystem.Sub.mem_subspace_pullback.1 ih

/-- Multiplication by a product of arbitrary linear factors preserves frame membership at the same level as the coefficient dimension increases. -/
theorem coeff_vector_mul_factor_prod_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) S (q : Fin k → L × L) (f : Fin k → ℕ) :
    polynomialCoeffVector (e + ∑ u ∈ S, f u) ((∏ u ∈ S, pairLinearPolynomial (q u) ^ f u) * Q) y ∈ (nodeFrameSubspace E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (coeff_vector_mem_frame_congr_dim E w (by omega)).1 (coeff_vector_mul_linear_pow_mem_frame E w ((natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_prod_pow_le S q f) le_rfl)).trans_lt (by omega)) ih (q a) (f a))

end Vec

open ShuktaAnalysis.LinearFactorInterpolation (transitionBasisPolynomial transitionNodeExponent transition_basis_total_exponent_eq transition_basis_poly_nat_degree_le reflect_transition_basis_polynomial coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le reflect_pair_linear reflect_pair_linear_pow reflect_pair_linear_prod_pow pair_linear_is_coprime_of_cross_ne pair_linear_not_dvd_nonzero_const interpolation_coeff_eq_zero_of_relation)

section ComponentwiseSubmodules
variable {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ)
  (e : ℕ)

def nodeRowPair (v : Fin k) a := (E.g v a 0, E.g v a 1)

def levelTransitionMatrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c ↦
  Sum.elim (fun j : Fin e ↦ (levelTransitionPolynomial E s * X ^ (j : ℕ)).coeff r)
    (fun p ↦ (transitionBasisPolynomial s e (nodeRowPair E) p).coeff r) c

theorem transition_poly_eq_prod_row_factors : levelTransitionPolynomial E s = ∏ v, pairLinearPolynomial (nodeRowPair E v 0) ^ s v := rfl

theorem action_transition_matrix_eq_block_sum (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x =
      generated_subspace_action h.W.M.W (polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (fun j ↦ x (Sum.inl j)) +
        ∑ p, polynomialCoeffVector (e + ∑ v, s v) (transitionBasisPolynomial s e (nodeRowPair E) p) (x (Sum.inr p)) := by
  funext r
  simp [generated_subspace_action_apply, Fintype.sum_sum_type, Pi.add_apply, polynomialCoeffVector, levelTransitionMatrix, polynomialMulMatrix]

end ComponentwiseSubmodules

section transitionMatrixInjectivity
variable {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {e : ℕ}

/-- Combines the transition polynomial times an initial coefficient polynomial with the weighted node interpolation polynomials. -/
def transitionCombinationPolynomial (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :=
  levelTransitionPolynomial E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * transitionBasisPolynomial s e (nodeRowPair E) p

theorem node_first_row_const_ne_zero (h₀ : E.IsOffDivisor (0, 1)) v : E.g v 0 1 ≠ 0 := by
  simpa [DivisorFiltrationData.windowLogLinearForm] using (h₀.2 v)

/-- The transition matrix has trivial scalar kernel under the off-node and size conditions. -/
theorem transition_matrix_mul_vec_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c} (hc : (levelTransitionMatrix E s e).mulVec c = 0) : c = 0 := by
  open Finset in
  have transition_combination_nat_degree_le : (transitionCombinationPolynomial E c).natDegree ≤ e + ∑ v, s v - 1 := by
    unfold transitionCombinationPolynomial
    refine natDegree_add_le_of_degree_le ?_ ?_
    · have h1 := nat_degree_pair_linear_prod_pow_le univ (fun v ↦ nodeRowPair E v 0) s
      have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      rw [transition_poly_eq_prod_row_factors]
      exact natDegree_mul_le.trans (by omega)
    · exact natDegree_sum_le_of_forall_le _ _ fun p _ ↦ (natDegree_C_mul_le _ _).trans (transition_basis_poly_nat_degree_le he _ p)
  have hP : transitionCombinationPolynomial E c = 0 := by
    ext r
    by_cases hr : r < e + ∑ v, s v
    · have := congrFun hc ⟨r, hr⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, levelTransitionMatrix, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at this
      simp only [transitionCombinationPolynomial, mul_sum, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_zero]
      grind [mul_left_comm]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hd := interpolation_coeff_eq_zero_of_relation (fun v ↦ ((nodeRowPair E v 0).2, (nodeRowPair E v 0).1))
    (fun v ↦ ((nodeRowPair E v 1).2, (nodeRowPair E v 1).1)) s (transitionNodeExponent s e) (node_first_row_const_ne_zero E h₀)
    (fun v ↦ pair_linear_is_coprime_of_cross_ne fun h ↦ E.det v (by
      rw [Matrix.det_fin_two]
      simp_all [nodeRowPair]))
    (fun v u hvu ↦ pair_linear_is_coprime_of_cross_ne fun h ↦ E.pairwise_distinct_directions hvu (by simp_all [nodeRowPair]))
    (reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ))) (fun p ↦ c (Sum.inr p)) (by
      rw [← reflect_zero (N := e + ∑ v, s v - 1), ← hP, transitionCombinationPolynomial, reflect_add]
      congr 1
      · rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, transition_poly_eq_prod_row_factors,
          reflect_mul _ _ (nat_degree_pair_linear_prod_pow_le _ _ _) (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)), reflect_pair_linear_prod_pow]
      · ext i
        simp only [coeff_reflect, finsetSum_coeff]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [← coeff_reflect, reflect_C_mul, reflect_transition_basis_polynomial he] <;> rfl)
  have hr := fun p ↦ congrFun hd p
  have hπ : levelTransitionPolynomial E s ≠ 0 := by
    refine prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ fun h0 ↦ node_first_row_const_ne_zero E h₀ v ?_
    simpa [pairLinearPolynomial, nodeRowPair] using congrArg (coeff · 0) h0
  have hx0 := (mul_eq_zero.1 (by
    simpa [transitionCombinationPolynomial, hr] using hP)).resolve_left hπ
  funext i
  rcases i with j | p
  · simpa [Fin.val_inj] using congrArg (coeff · (j : ℕ)) hx0
  bound

open LinearMap in
/-- The transition matrix action on coefficient vectors has trivial kernel under the off-node and size conditions. -/
theorem transition_matrix_action_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x} (hx : generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x = 0) : x = 0 := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' (levelTransitionMatrix E s e)).exists_leftInverse_of_injective (ker_eq_bot'.2 fun c hc ↦ transition_matrix_mul_vec_eq_zero_imp E h₀ he (by simp_all))
  have hst : toMatrix' g * levelTransitionMatrix E s e = 1 := by
    rw [← toMatrix'_toLin' (levelTransitionMatrix E s e), ← toMatrix'_comp, hg, toMatrix'_id]
  simpa [hst, hx] using generated_subspace_action_mul (toMatrix' g) (levelTransitionMatrix E s e) x

end transitionMatrixInjectivity

end LevelSubspaceEstimates.LevelTransitionMatrices
end
end ShuktaAnalysis.Field
end
end
end
