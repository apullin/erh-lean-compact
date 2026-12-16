module

public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Nodes.PullbackDegrees
public import PolynomialFiltration.DivisorGeneration
public import ShuktaDegree.Elimination.CertificateTransfer
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import NumberFieldTransfer.Nodes.ConstraintMatrices
public import PolynomialFiltration.GeneratedPairings
public import Filtration.Valued.OppositePairings
public import Filtration.Valued.ConvolutionMetric
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import Valuation.Local.ShiftProfileRealization
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import RankedSubspace.ConstraintRealization
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Nodes.TelescopingBudgets
public import Filtration.Geometry.CatZeroSpaces
public import RankedSubspace.Tensor.IntervalMaps
public import ShuktaDegree.LatticeDegrees
public import Filtration.Valued.StepComparisons
public import Filtration.Valued.SlopeMeasures
public import Filtration.Partition.GaussianPairLaws
public import Ultraproduct.TightFiltrations
public import DigitFiltration.Profiles.CombinationCores
public import Shukta.AnalyticPrerequisites
import PolynomialFiltration.MultiplicationPullbacks
public import PolynomialFiltration.TwistedFramePullbacks
public import Amplification.Windows.InterpolationScales

/-! Controls degrees and prime-weighted rank losses under node saturation, affine evaluation, and residue reduction. -/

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

/-- Bounds the logarithmic level term by the radius times the logarithmic node height and gives a lower bound on the latter. -/
theorem level_log_le_radius_height_log {e R H} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLeMajorant : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := by bound
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9
    linarith
  refine ⟨hℓ, ?_⟩
  have hTwiceLogExpansion : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    simp
  have log_node_abs_le_sq : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hTwiceLogExpansion]
    exact Real.log_le_log (by positivity) (by
    nlinarith)
  nlinarith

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

/-- The negative degree of the evaluation image of a saturated node subspace is bounded by its original negative degree plus a uniform height-dependent error. -/
theorem exists_eval_image_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
      let t := homogeneousEvaluationMatrix p e
      let X := E.divisorGeneratedFamily e e
      let defect := h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) X) / Fintype.card h.D
      0 ≤ defect ∧
        h.normalizedLevelObjective X - h.normalizedLevelObjective (X.map (toF t)) + defect ≤ nodeStepDegreeBound h c E Hp := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hDenominatorCondition : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hUniformConstantNonneg := Real.log_nonneg data_const_le_T
  refine ⟨2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 hSecondLevelBound ↦ ?_⟩
  have hw := (E.toDivisorFiltrationData.divisor_families_are_generated (fun v b ↦ (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := homogeneousEvaluationMatrix p e
  have hPointHeightCastGeOne : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have hRestrictedEntryBound := hreg t _ (by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := rfl
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by grind)
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le (E.divisorGeneratedFamily e e) hw t (mul_pos (by linarith) (pow_pos (by linarith) _)) hRestrictedEntryBound
  have hk : h.W.IsGeneratedSubspace (E.divisorGeneratedFamily e e ⊓ (⊥ : h.W.M.Sub Unit).pullbackTensorValuation (toF t)) :=
    SubspaceSystem.IsGeneratedSubspace.inf hw (SubspaceSystem.IsGeneratedSubspace.comap _ (SubspaceSystem.IsGeneratedSubspace.bot _))
  have hK := h.toExt.field_degree_nonpos_of_generated _ hk
  have hτ : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) (E.divisorGeneratedFamily e e)) / Fintype.card h.D :=
    div_nonneg (SubspaceDegreeConstruction.defect_nonneg_of_generated _ (h.is_generated_restriction_image _ hw)) (Nat.cast_nonneg _)
  refine ⟨hτ, ?_⟩
  have hlg : subspaceRank ((E.divisorGeneratedFamily e e).map (toF t)) ≤ 1 := by
    calc _ ≤ subspaceRank (⊤ : h.W.M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
      _ = 1 := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]
                  simp
  have hLogPowerProductExpansion : Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) = Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogEvaluationEntryBoundNonneg : 0 ≤ Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) := by
    bound
  simp only [Fintype.card_fin, Fintype.card_unit] at statusFlagWeight
  push_cast at statusFlagWeight
  have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hEnumerationBound : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast hSecondLevelBound
  obtain ⟨hℓ, hLevelLogTermBound⟩ := EvaluationLogBounds.level_log_le_radius_height_log hEnumerationBound (by exact_mod_cast he1) (Nat.cast_nonneg _) hSizeComparedToOne
  have hLogarithmicErrorBound : mulLogTwiceNat (e + 1) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))) := by
    unfold mulLogTwiceNat
    simp_all
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by simp
    linarith
  have hLogPointHeightNonneg := Real.log_nonneg hPointHeightCastGeOne
  have hPointLogTermLeRadiusBound :=
    mul_le_mul_of_nonneg_right hem hLogPointHeightNonneg
  have hImageRankEstimate :=
    mul_le_mul_of_nonneg_right hlg hLogEvaluationEntryBoundNonneg
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hDenominatorCondition
  have hCombinedLogBound : Real.log fieldConstant + 2 * ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)))) +
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      nodeStepDegreeBound h (2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10) E Hp := EvaluationLogBounds.dimension_error_le_log_bound (by linarith) hℓ (sum_node_degrees_nonneg h E) hUniformConstantNonneg hDenominatorCondition hLogPointHeightNonneg
  linarith

end ModifiedNodeEvaluation.NodeEvaluationEstimates
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

variable (h : NumberFieldLocalShuktaData L)

namespace EvaluationRankLossBounds

theorem map_node_evaluation_matrix {A B} [CommRing A] [CommRing B] (φ : A →+* B) x e :
    (homogeneousEvaluationMatrix x e).map φ = homogeneousEvaluationMatrix (φ x.1, φ x.2) e := by
  ext i j
  simp [homogeneousEvaluationMatrix]

private theorem sum_weighted_le_of_prime_fibers (s : Finset (LiftedFiltration L)) (g : LiftedFiltration L → ℝ) (f : Nat.Primes → ℝ)
    (hf : ∀ P ∈ s.image (fun q ↦ q.1.P), ∑ q ∈ s with q.1.P = P, g q ≤ f P) :
    ∑ q ∈ s, g q * h.normalizedPrimeLogWeight q ≤
      (∑ P ∈ s.image (fun q ↦ q.1.P), Real.log ((P : Nat.Primes) : ℕ) * f P) / Fintype.card h.D := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : LiftedFiltration L ↦ q.1.P) (t := s.image fun q ↦ q.1.P)
    (fun q hq ↦ Finset.mem_image_of_mem _ hq), Finset.sum_div]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  calc
    _ = (Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, g q) / Fintype.card h.D := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Ext.normalizedPrimeLogWeight, (Finset.mem_filter.1 hq).2]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf P hP) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

/-- Bounds the weighted sum of local matrix defects by the normalized ambient defect. -/
theorem sum_weighted_matrix_defects_le {κ κ' : Type} [Fintype κ] [Fintype κ'] X (hX : h.W.IsGeneratedSubspace X)
    (t : Matrix κ' κ (𝓞 L)) :
    (∀ q : LiftedFiltration L, (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞) ∧
    ∀ s : Finset (LiftedFiltration L),
      ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal * h.normalizedPrimeLogWeight q ≤
        h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE := h.deg.summable (restrictScalarsMatrix h.ω t) _ (h.is_generated_restriction_image _ hX)
  have hfin (q : LiftedFiltration L) : (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞ := by
    have hq := h.sum_local_defects_le_rational_defect q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at hq
    exact ne_top_of_le_ne_top (localMatrixDefect_ne_top_of_logSum _ hE) hq
  refine ⟨hfin, fun s ↦ ?_⟩
  have hP (P : Nat.Primes) : ∑ q ∈ s with q.1.P = P, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal ≤
      h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ X) := by
    rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal, ← ENNReal.toReal_sum (fun q _ ↦ hfin q)]
    exact ENNReal.toReal_mono (localMatrixDefect_ne_top_of_logSum _ hE)
      (h.sum_local_defects_le_rational_defect P _ (fun q hq ↦ (Finset.mem_filter.1 hq).2) t X)
  refine (sum_weighted_le_of_prime_fibers h s _ _ (fun P _ ↦ hP P)).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (ArithmeticShukta.summable_log_mul_localMatrixDefect hE).sum_le_tsum _
    (fun P _ ↦ mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg)

/-- The negative degree of a saturated node subspace is controlled by a uniform node step majorant. -/
theorem exists_saturated_degree_step_majorant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius → -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) ≤ nodeStepDegreeBound h c E Hp := by
  obtain ⟨c1, hc1, hNodeSubspaceDegreeComparison⟩ := exists_saturated_node_degree_bound h
  obtain ⟨c2, hSecondaryRatePos, hSpanningFamily⟩ := exists_shifted_node_degree_bound h
  obtain ⟨hTransportedIdentity, hc3, hDegreeEstimateAtLevel⟩ := exists_node_pullback_degree_bound h
  refine ⟨c1 + c2 + 2 * max 1 hTransportedIdentity, by positivity,
    fun {k} E Hp hHp e he1 hSecondLevelBound ↦ ?_⟩
  have a3 := hDegreeEstimateAtLevel E e he1 hSecondLevelBound
  have hR : (0 : ℝ) ≤ 2 * (E.totalWindowRadius : ℝ) + 1 := by positivity
  have hPairingSelfFormula :=
    mul_le_mul_of_nonneg_left a3 hR
  have hBoxComparisonBound := pullback_bound_mul_le_node_step_bound h (c := hTransportedIdentity) E hHp
  have val_table_size_le_pow := node_step_bound_one_le h hc1 E hHp
  have two_mul_denom_lt_pow := node_step_bound_one_le h hSecondaryRatePos E hHp
  grind [nodeStepDegreeBound]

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
  have heq : toF (homogeneousEvaluationMatrix p e) =
      homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e := rfl
  rw [← heq, ← EvaluationRankLossBounds.map_node_evaluation_matrix]
  exact (h.res q).reduction_map_le_and_defect_le _ _

protected def evaluationRankLoss {e : ℕ} (X : h.W.M.Sub (Fin e)) (p : 𝓞 L × 𝓞 L) (q : LiftedFiltration L) : ℝ :=
  subspaceRank (X.map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
    subspaceRank (((h.res q).red X).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))

/-- The same node step bound controls the negative evaluation degree and the weighted evaluation rank loss. -/
theorem exists_weighted_eval_rank_loss_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
      -h.normalizedLevelObjective ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤
        nodeStepDegreeBound h c E Hp ∧
      ∀ s : Finset (LiftedFiltration L),
        ∑ q ∈ s, ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q * h.normalizedPrimeLogWeight q ≤
          nodeStepDegreeBound h c E Hp := by
  obtain ⟨c, hc, hbound⟩ := exists_eval_image_degree_bound h
  obtain ⟨d, hd, hneg⟩ := EvaluationRankLossBounds.exists_saturated_degree_step_majorant h
  refine ⟨c + d, add_nonneg hc hd, fun {k} E p Hp hp hHp h1 h2 e he1 he ↦ ?_⟩
  let t := homogeneousEvaluationMatrix p e
  let X := E.divisorGeneratedFamily e e
  have hX := (E.toDivisorFiltrationData.divisor_families_are_generated (fun v b ↦ (E.fin v).2 b) e e).1
  have hi := h.toExt.field_degree_nonpos_of_generated (X.map (toF t)) (.map _ hX)
  obtain ⟨hτ, hb⟩ := hbound E p Hp hp hHp h1 h2 e he1 he
  have hneg := hneg E Hp hHp e he1 he
  change h.normalizedLevelObjective X - h.normalizedLevelObjective (X.map (toF t)) +
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) X) / Fintype.card h.D ≤ _ at hb
  rw [← node_step_bound_add]
  refine ⟨?_, fun s ↦ ?_⟩
  · change -h.normalizedLevelObjective (X.map (toF t)) ≤ _
    linarith
  obtain ⟨hf, hs⟩ := EvaluationRankLossBounds.sum_weighted_matrix_defects_le h X hX t
  refine (Finset.sum_le_sum fun q _ ↦ ?_).trans ((hs s).trans ?_)
  · have hq := matrix_image_rank_loss_le_defect h t X q (hf q)
    dsimp only [t] at hq
    rw [EvaluationRankLossBounds.map_node_evaluation_matrix] at hq
    exact mul_le_mul_of_nonneg_right hq (by
      exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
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
  have hBranchBudgetLe := node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hE.1 E.one e
  rw [hE.2.2] at hBranchBudgetLe
  rw [node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e,
    hBranchBudgetLe, ← hConstructionWitness]
  exact (h.res p).red_inf_comap_le _ _

theorem lifted_node_family_reduction_unique {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) {E₁ E₂ : DivisorFiltrationData (h.A.res p.1.P).M k}
    (h₁ : E.IsNodeFamilyReduction p E₁) (h₂ : E.IsNodeFamilyReduction p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', hOtherNodeDetNeZero, ap', z', R', it'⟩
  obtain ⟨hg1, hCriticalValueCondition, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hRescaledBudget⟩ := h₂
  aesop

private theorem constraint_rank_gain_nonneg (hE : E.IsNodeFamilyReduction p E') (e : ℕ) :
    0 ≤ subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e) := by
  apply sub_nonneg.mpr
  rw [← (h.res p).reduction_preserves_rank (E.divisorConstrainedLevel e)]
  exact RankedSubspaceSystem.subspace_rank_mono (h.reduce_node_subspace_le_reduced_node E p E' hE e)

end NumberFieldLocalShuktaData

namespace GenericEvaluationReduction
variable (h : NumberFieldLocalShuktaData L)

theorem good_parameter_of_reduced_good {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) E'
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsOffDivisor (p.1.ι q.1, p.1.ι q.2)) :
    E.IsOffDivisor ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, statusFlagWeight⟩ := hq
  refine ⟨fun h' ↦ h0 ?_, fun v hComponentIdentity ↦ statusFlagWeight v ?_⟩
  · simp_all
  · have hc : (((E.integralNodeMatrices v 0 0 * q.1 + E.integralNodeMatrices v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, E.cast v, toF] at hComponentIdentity
      simp_all
    have := congrArg p.1.ι (by exact_mod_cast hc)
    simp [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, hE.1 v]
    simpa

theorem shift_sq_mul_rel_le_dist_sq {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res p.1.P).M k)
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) n :
    ContinuousValuedLattice.rel ((E'.divisorConstrainedLevel n).map (homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.divisorConstrainedLevel n).map (homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) n))) ≤
      subspaceRank (E'.divisorConstrainedLevel n) - subspaceRank (E.divisorConstrainedLevel n) := by
  have hReductionComparison := h.reduce_node_subspace_le_reduced_node E p E' hE n
  have hJX := ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.residue_eval_image_le_reduce_image h (E.divisorConstrainedLevel n) q p
  refine (ContinuousValuedLattice.rel_le_rel_of_right_ge _ hJX).trans
    ((ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.valuation_rel_matrix_image_le _ _ _).trans_eq ?_)
  rw [ContinuousValuedLattice.rel, inf_eq_right.2 hReductionComparison, lattice_val_eq_subspace_rank,
    lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank]

/-- The squared reduction discrepancy at a generic evaluation point is bounded by the total constraint rank gain times four times the radius. -/
theorem generic_eval_red_dist_sq_le_rank_gain {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) E'
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsOffDivisor (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.totalWindowRadius * h.nodeConstraintRankGain E E' := by
  let r := E.totalWindowRadius
  let qL := ((q.1 : L), (q.2 : L))
  let qp := (p.1.ι q.1, p.1.ι q.2)
  let x := E.evaluationFiber qL
  let y := h.reduceFiltration p x
  let z := E'.evaluationFiber qp
  have hoff := good_parameter_of_reduced_good h E p E' hE q hq
  have hR : E'.totalWindowRadius = r := by
    simp [r, DivisorFiltrationData.totalWindowRadius, hE.2.2]
  have hx : x.HasPrimeSupportInClosedInterval r := by
    change (E.evaluationFiber qL).HasPrimeSupportInClosedInterval r
    rw [← E.generated_fiber_eq_of_avoids_nodes hoff]
    exact PolynomialFiltrations.integral_filtration_has_support (E.convolution_fiber_has_integral_cutoff hoff.1)
  have hz : z.HasPrimeSupportInClosedInterval r := by
    change (E'.evaluationFiber qp).HasPrimeSupportInClosedInterval r
    rw [← hR, ← E'.generated_fiber_eq_of_avoids_nodes hq]
    exact PolynomialFiltrations.integral_filtration_has_support (E'.convolution_fiber_has_integral_cutoff hq.1)
  have hy : y.HasPrimeSupportInClosedInterval r := by
    exact ⟨fun a ha ↦ by change (h.res p).red (x.step a) = ⊤; rw [hx.low a ha, (h.res p).red_top_eq_top],
      fun a ha ↦ by change (h.res p).red (x.step a) = ⊥; rw [hx.high a ha, (h.res p).reduction_bot_eq_bot]⟩
  let g (e : ℕ) := ContinuousValuedLattice.rel ((E'.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix qp e))
    ((h.res p).red ((E.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix qL e)))
  have hstep (a : ℝ) : ContinuousValuedLattice.rel (z.step a) (y.step a) = g (E.signedRelRank a) := by
    have hidx : E'.signedRelRank a = E.signedRelRank a := by
      simp [DivisorFiltrationData.signedRelRank, hR, r]
    change ContinuousValuedLattice.rel ((E'.evaluationFiber qp).step a) ((h.res p).red ((E.evaluationFiber qL).step a)) = _
    rw [E'.divisor_evaluation_filtration_step hq a, E.divisor_evaluation_filtration_step hoff a, hidx]
  have hint : ∫ a, ContinuousValuedLattice.rel (z.step a) (y.step a) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g ((r - i + 1 : ℤ).toNat) := by
    rw [integral_grid_step_eq_finset_sum one_pos (r := r)]
    · simp [hstep, DivisorFiltrationData.signedRelRank, r]
    · intro a
      rw [hstep, hstep]
      simp [DivisorFiltrationData.signedRelRank]
    · intro a ha
      rw [hz.low a (by simpa using ha), hy.low a (by simpa using ha)]
      simp [ContinuousValuedLattice.rel]
    · intro a ha
      rw [hz.high a (by simpa using ha)]
      simp [ContinuousValuedLattice.rel]
  have hsum : ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g ((r - i + 1 : ℤ).toNat) ≤ h.nodeConstraintRankGain E E' := by
    let gain (e : ℕ) := subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)
    have hg (i : ℤ) : g ((r - i + 1 : ℤ).toNat) ≤ gain ((r - i + 1 : ℤ).toNat) :=
      shift_sq_mul_rel_le_dist_sq h E p E' hE q _
    refine (Finset.sum_le_sum fun i _ ↦ hg i).trans_eq ?_
    change (∑ i ∈ Finset.Ioc (-(r : ℤ)) r, gain ((r - i + 1 : ℤ).toNat)) =
      ∑ e ∈ Finset.Icc 1 (2 * r), gain e
    refine Finset.sum_nbij' (fun i : ℤ ↦ (r - i + 1 : ℤ).toNat) (fun e : ℕ ↦ (r : ℤ) + 1 - e)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> intro i hi <;> simp [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢ <;> omega
  have hmean : z.slopeMoment = y.slopeMoment := by
    change (E'.evaluationFiber qp).slopeMoment = (h.reduceFiltration p (E.evaluationFiber qL)).slopeMoment
    rw [← E'.generated_fiber_eq_of_avoids_nodes hq, E'.generated_fiber_mean_eq_sum hq.1,
      (h.reduceFiltration_mean_eq p _).1, ← E.generated_fiber_eq_of_avoids_nodes hoff, E.generated_fiber_mean_eq_sum hoff.1]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hE.2.1, (h.reduceFiltration_mean_eq p _).1]
  have hd := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hz hy).1
  rw [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel hmean, hint] at hd
  change dist y z ^ 2 ≤ _
  rw [dist_comm]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) r)])

end GenericEvaluationReduction

end
section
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

theorem restrict_top_direct_sum_eq (h : Ext L) {κ κ'} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).degree_direct_sum_of_generated S') =
      ArithmeticShukta.reindexShuktaSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticShukta.shuktaSubspaceDirectSum ⊤ (h.e κ' S')) := by
  rw [h.restrict_subspace_direct_sum_eq, map_top]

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

/-- The rank gain of a reduced node constraint subspace is bounded by the matrix defect of its pullback presentation. -/
theorem node_constraint_rank_gain_le_defect (p : LiftedFiltration L) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) E' (hE : E.IsNodeFamilyReduction p E')
    e (hfin : (h.unitPaddedProduct p).matrixDefectLogSum (graphComparison (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated (lam E.z E.R)) ≠ ∞) :
    subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e) ≤
      ((h.unitPaddedProduct p).matrixDefectLogSum (graphComparison (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated (lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 :=
    node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e
  have h2 :=
    node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hg E.one e
  have hΛ : lam E'.z E.R = (h.res p).red (lam E.z E.R) := by
    unfold lam
    rw [SubspaceReduction.red_box_subspace_eq]
    aesop
  rw [hR] at h2
  set t := integralNodeConstraintMatrix E.integralNodeMatrices E.R e
  set Λ := lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).degree_direct_sum_of_generated ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).reduction_preserves_direct_sum, SubspaceReduction.reduction_top_eq_top2]
  have a1 := rank_comap_eq_rank_add_ker (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := rank_comap_eq_rank_add_ker (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← map_matrix_minus_identity_block] at a1
  rw [← map_matrix_minus_identity_block] at a2
  have a3 := (h.res p).reduction_preserves_rank S
  have hdef := ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.matrix_image_rank_loss_le_defect
    h (graphComparison t) S p hfin
  unfold toF at hdef
  aesop

/-- At a fixed rational prime, the sum of node constraint rank gains is bounded by the ambient local matrix defect. -/
theorem sum_node_constraint_rank_gains_le P {k} (E : h.IntegralNumberFieldNodeFamily k) (hSubspaceGenerated : h.W.IsGeneratedSubspace (lam E.z E.R))
    (s : Finset (LiftedFiltration L)) (hs : ∀ p ∈ s, p.1.P = P) e (g : LiftedFiltration L → ℝ)
    (hg : ∀ p ∈ s, g p ≠ 0 → ∃ E' : DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' ∧
      g p = subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)) :
    ∑ p ∈ s, g p ≤
      h.A.localMatrixDefectReal P (graphComparison (restrictScalarsMatrix h.ω (integralNodeConstraintMatrix E.integralNodeMatrices E.R e)))
        (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) (lam E.z E.R))) := by
  set t := integralNodeConstraintMatrix E.integralNodeMatrices E.R e
  set Λ := lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated Λ
  have hfin : h.A.localMatrixDefectENNReal P (graphComparison (restrictScalarsMatrix h.ω t))
      (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) Λ)) ≠ ∞ :=
    localMatrixDefect_ne_top_of_logSum P (h.deg.summable _ _ (ArithmeticShukta.isGeneratedSubspace_direct_sum ArithmeticShukta.isGeneratedSubspace_top (h.is_generated_restriction_image _ hSubspaceGenerated)))
  have hA : h.A.localMatrixDefectENNReal P (restrictScalarsMatrix h.ω (graphComparison t)) (h.e _ S) =
      h.A.localMatrixDefectENNReal P (graphComparison (restrictScalarsMatrix h.ω t)) (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) Λ)) := by
    rw [RestrictedBlockMatrices.restrict_top_direct_sum_eq h.toExt Λ, RestrictedBlockMatrices.restrict_scalars_matrix_minus_identity]
    exact ArithmeticShukta.localMatrixDefect_submatrix_reindex P (Equiv.sumProdDistrib (Fin e) (IntegralNodeDegreeEstimates.NodeStepIndices E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.sum_local_defects_le_rational_defect P s hs (graphComparison t) S
  rw [hA] at hsum
  have hSideCondition := ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top hfin hsum)
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.unitPaddedProduct p).matrixDefectLogSum (graphComparison t) S).toReal := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        by_cases h0 : g p = 0
        · exact h0 ▸ ENNReal.toReal_nonneg
        obtain ⟨E', hPointwiseCompatibility, hgp⟩ := hg p hp h0
        rw [hgp]
        exact node_constraint_rank_gain_le_defect h p E E' hPointwiseCompatibility e (hSideCondition p hp)
    _ = (∑ p ∈ s, (h.unitPaddedProduct p).matrixDefectLogSum (graphComparison t) S).toReal := (ENNReal.toReal_sum hSideCondition).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end NodeConstraintRankGains

end
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace WeightedNodeRankGains
variable (h : NumberFieldLocalShuktaData L)

theorem dimension_error_le_log_bound {fieldConstant d H} (data_const_le_T : 1 ≤ fieldConstant) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (fieldConstant * (2 * H) ^ (e - 1)) + 3 * mulLogTwiceNat (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log fieldConstant + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLowerEstimate : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have hTwiceHeightRadiusGeTwo : 2 ≤ 2 * H * n := by nlinarith
  have hLogTwoLeGlobalLog := Real.log_le_log (by norm_num) hTwiceHeightRadiusGeTwo
  have hPenaltyNonneg := hLowerEstimate.le.trans hLogTwoLeGlobalLog
  have hLogTwoHeightNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := by bound
  have hLogScaleNonneg := Real.log_nonneg data_const_le_T
  have hLogFieldDimensionNonneg := Real.log_nonneg hd
  set a := Real.log fieldConstant / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 := div_nonneg hLogScaleNonneg hLowerEstimate.le
  have hWitnessSecondCondition := div_nonneg hLogFieldDimensionNonneg hLowerEstimate.le
  have hca : Real.log fieldConstant = a * Real.log 2 := by rw [ha]
                                                           field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]
                                               field_simp
  have hLogRestrictionConstantLe : Real.log fieldConstant ≤ a * Λ := by nlinarith
  have hLogDegreeLeScaledLog : Real.log d ≤ b * Λ := by nlinarith
  have hsplit : (80 + 20 * (Real.log fieldConstant + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]
    field_simp
  rw [hsplit]
  have hLogArgumentExpansion : Real.log (fieldConstant * (2 * H) ^ (e - 1)) = Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hLevelCastBound : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    exact_mod_cast (by omega)
  have hSummationOrLowerBound : Real.log (fieldConstant * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    nlinarith
  have hDimensionLeSixRadius : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    exact_mod_cast (by omega)
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    grind
  have hLogScaleUpperComparison : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    bound
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have hTermwiseComparison : mulLogTwiceNat (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold mulLogTwiceNat
    bound
  have hIntegralExchangeOrNonneg : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    grind
  have hDegreeLogDimensionError : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul hIntegralExchangeOrNonneg hLogDegreeLeScaledLog hLogFieldDimensionNonneg (by positivity)
    linarith
  have hScaleProductUpperBound : ((2 * n : ℕ) : ℝ) * Real.log (fieldConstant * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    bound
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hScaledRestrictionLogNonneg := mul_nonneg ha0 hPenaltyNonneg
  have hScaledDegreeLogNonneg := mul_nonneg hWitnessSecondCondition hPenaltyNonneg
  have hIntersectionComparison := mul_le_mul_of_nonneg_right hnn hScaledRestrictionLogNonneg
  have hComplementaryIdentity := mul_le_mul_of_nonneg_right hnn hScaledDegreeLogNonneg
  have hDerivedCompatibility := mul_le_mul_of_nonneg_right hnn hPenaltyNonneg
  have hFourthComparison : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have hAuxiliaryInequality : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have hRadiusSqLogNonneg : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  linarith

/-- A uniform expression in the node degrees, total radius, and height bounds the weighted total of the node constraint rank gains. -/
theorem exists_weighted_node_rank_gain_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    ∃ x : LiftedFiltration L → ℝ, (∀ p, 0 ≤ x p) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ p ∈ s, x p * h.normalizedPrimeLogWeight p ≤
        2 * E.totalWindowRadius * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius))) ∧
      ∀ p E', E.IsNodeFamilyReduction p E' → x p = h.nodeConstraintRankGain E E' := by
  classical
  obtain ⟨fieldConstant, data_const_le_T, hN⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  refine ⟨80 + 20 * (Real.log fieldConstant + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E
  let good (p : LiftedFiltration L) := ∃ E', E.IsNodeFamilyReduction p E'
  let gain (e : ℕ) (p : LiftedFiltration L) :=
    if hp : good p then subspaceRank (hp.choose.divisorConstrainedLevel e) -
      subspaceRank (E.divisorConstrainedLevel e) else 0
  let x (p : LiftedFiltration L) := ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), gain e p
  refine ⟨x, fun p ↦ Finset.sum_nonneg fun e _ ↦ ?_, fun s ↦ ?_, fun p E' hE ↦ ?_⟩
  · by_cases hp : good p
    · simpa [gain, hp] using h.constraint_rank_gain_nonneg E p _ hp.choose_spec e
    · simp [gain, hp]
  · simp only [x, Finset.sum_mul]
    rw [Finset.sum_comm]
    obtain ⟨hW, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
    set c := 80 + 20 * (Real.log fieldConstant + Real.log (Fintype.card h.D)) / Real.log 2 with hc
    have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    have key (e : ℕ) (he : e ∈ Finset.Icc 1 (2 * E.totalWindowRadius)) :
        ∑ p ∈ s, gain e p * h.normalizedPrimeLogWeight p ≤
          ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
      obtain ⟨he1, hSecondLevelBound⟩ := Finset.mem_Icc.1 he
      have hConstraintMatrixEntryBound := hN (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e)
      have hm := h.sum_log_pullback_defects_le (lam E.z E.R) hW (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) (one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith))) hConstraintMatrixEntryBound
        (s.image fun p ↦ p.1.P)
      rw [IntegralNodeDegreeEstimates.card_node_step_indices, Fintype.card_fin] at hm
      have hd : (1 : ℝ) ≤ Fintype.card h.D := by
        have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
        rw [Module.finrank_eq_card_basis h.b] at hpos
        exact_mod_cast hpos
      have hAggregateLevelErrorBound := dimension_error_le_log_bound data_const_le_T hd hH he1 hSecondLevelBound
      have hle := ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.EvaluationRankLossBounds.sum_weighted_le_of_prime_fibers h s (gain e) _ fun P _ ↦
        NodeConstraintRankGains.sum_node_constraint_rank_gains_le h P E hW (s.filter fun p ↦ p.1.P = P)
          (fun p hp ↦ (Finset.mem_filter.1 hp).2) e (gain e) (fun p _ h0 ↦ by
            have hp : good p := by by_contra! hn; exact h0 (by simp [gain, hn])
            exact ⟨hp.choose, hp.choose_spec, by simp [gain, hp]⟩)
      have hr : E.totalWindowRadius = ∑ v, E.R v := rfl
      rw [← hr] at hm
      linarith
    simpa [Nat.card_Icc, nsmul_eq_mul, mul_add] using (Finset.Icc 1 (2 * E.totalWindowRadius)).sum_le_card_nsmul _ _ key
  · have hp : good p := ⟨E', hE⟩
    simp [x, gain, hp, h.lifted_node_family_reduction_unique E p hp.choose_spec hE,
      NumberFieldLocalShuktaData.nodeConstraintRankGain]

end WeightedNodeRankGains

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

theorem sum_Icc_one_eq_sum_range_succ n (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

variable {k} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res p.1.P).M k)

/-- The reduced generic evaluation has squared radial norm larger by twice the total constraint rank gain. -/
theorem reduced_norm_sq_eq_add_rank_gain (hE : E.IsNodeFamilyReduction p E') (q : L × L) (q' : primeFieldAlgClosure p.1.P × primeFieldAlgClosure p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    radialNorm ((E'.h (h.A.res p.1.P).mass).evaluationFiber q') ^ 2 = radialNorm ((E.h h.W.mass).evaluationFiber q) ^ 2 + 2 * h.nodeConstraintRankGain E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have hAggregateEquality : E'.totalWindowRadius = E.totalWindowRadius := by unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius
                                                                             simp_all
  have s1 := PolynomialFiltrations.DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E' hq'
  have s2 := PolynomialFiltrations.DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E.toDivisorFiltrationData hq
  have hm : ∀ v, (E'.z v).slopeMoment = (E.z v).slopeMoment := fun v ↦ by rw [hz v]
                                                                          exact (h.reduceFiltration_mean_eq p _).1
  simp only [hm, hAggregateEquality, ((h.A.res p.1.P).mass)] at s1
  rw [h.W.mass] at s2
  rw [nodeConstraintRankGain, sum_Icc_one_eq_sum_range_succ, Finset.sum_sub_distrib, s1, s2]
  linarith

/-- The node-family reduction estimates hold for all constants above a threshold. -/
theorem exists_uniform_node_reduction_bounds : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeFamilyReductionBounds fieldConstant := by
  classical
  obtain ⟨c, hc⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  refine ⟨max c 0, fun fieldConstant data_const_le_T k E ↦ ?_⟩
  obtain ⟨ex, hn, hs, heq⟩ := hc E
  refine ⟨ex, hn, fun s ↦ (hs s).trans ?_, fun p E' hE ↦ ⟨fun q q' hq hq' ↦ ?_, fun q hq ↦ ?_⟩⟩
  · have log_node_abs_le_sq : 0 ≤ Real.log (2 * E.H * E.totalWindowRadius) := by
      rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | h0
      · simp [h0]
      · apply Real.log_nonneg
        have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
        bound
    have hcc := le_trans (le_max_left _ _) data_const_le_T
    bound
  · rw [heq p E' hE]
    exact h.reduced_norm_sq_eq_add_rank_gain E p E' hE q q' hq hq'
  · rw [heq p E' hE]
    exact GenericEvaluationReduction.generic_eval_red_dist_sq_le_rank_gain h E p E' hE q hq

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

theorem finset_inf_pullback_eq {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).pullbackTensorValuation t = s.inf fun j ↦ (X j).pullbackTensorValuation t := by
  simp only [Finset.inf_eq_iInf, RankedSubspaceSystem.matrix_comap_iInf]

/-- Restriction of scalars commutes with indexed subspace products after exchanging the product index and the basis coordinate. -/
theorem restrict_indexed_subspace_product_eq {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (indexedSubspaceProduct A) = ArithmeticShukta.reindexShuktaSubspace (swapBasisProductIndex κ h.D J) (indexedSubspaceProduct fun j ↦ h.e κ (A j)) := by
  show _ = SubspaceSystem.Sub.map (reindexingPermutationMatrix ℚ (swapBasisProductIndex κ h.D J)) (indexedSubspaceProduct fun j ↦ h.e κ (A j))
  rw [SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks A, map_finset_inf, perm_eq_reindex, SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (by
    rw [reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id]) (by
    rw [reindex_matrix_mul, Equiv.symm_comp_self, reindex_matrix_id]),
    SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks (fun j ↦ h.e κ (A j)), finset_inf_pullback_eq]
  refine Finset.inf_congr rfl fun j _ ↦ ?_
  show h.e (κ × J) ((A j).pullbackTensorValuation (reindexMatrix L fun i ↦ (i, j))) = _
  rw [h.restriction_embedding_comap, BlockReindexing.restrict_scalars_reindex_matrix, subspace_pullback_pullback_eq_mul, reindex_matrix_mul]
  rfl

end RestrictedIndexedProducts

variable (h : NumberFieldLocalShuktaData L)

/-- The degree of an indexed product of generated number field subspaces is the sum of the factor degrees. -/
theorem field_degree_indexed_product_eq_sum {κ J} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.IsGeneratedSubspace (A j)) : h.normalizedLevelObjective (indexedSubspaceProduct A) = ∑ j, h.normalizedLevelObjective (A j) := by
  have hw := fun j ↦ h.is_generated_restriction_image (A j) (hA j)
  unfold Ext.normalizedLevelObjective
  rw [RestrictedIndexedProducts.restrict_indexed_subspace_product_eq h.toExt A, h.deg.reindex _ _ (SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct hw), h.deg.degree_indexed_direct_sum hw, Finset.sum_div]

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

variable (h : NumberFieldLocalShuktaData L)

namespace ShiftSpanMatrixDefects

theorem restrict_int_matrix_entries_bound {ι κ : Type} t {N} (hN : 0 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF (toshiftedReference t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toshiftedReference t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp
  simp [restrictScalarsMatrix]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  aesop

/-- The normalized defect of the shift-span assembly matrix is bounded by the sum of its input negative degrees and dimension terms. -/
theorem shift_span_matrix_defect_le_degree {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (scalar_shift_compat e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (indexedSubspaceProduct fun _ : Fin (e' - e + 1) ↦ E.divisorConstrainedLevel e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) +
        (2 * mulLogTwiceNat (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := NodeFactorProductHeights.node_constraint_subspace_generated h E e
  have hS : h.W.IsGeneratedSubspace (indexedSubspaceProduct fun _ : Fin (e' - e + 1) ↦ E.divisorConstrainedLevel e) := SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦ hG
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le _ hS (toshiftedReference (scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) one_pos (restrict_int_matrix_entries_bound h (scalar_shift_compat e e') zero_le_one (NodeReductionEstimates.monomial_block_entries_le_one e e'))
  have hk := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.inf hS (SubspaceSystem.IsGeneratedSubspace.comap
    (toF (toshiftedReference (scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (SubspaceSystem.IsGeneratedSubspace.bot _)))
  have hi := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.map
    (toF (toshiftedReference (scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := field_degree_indexed_product_eq_sum h (fun _ : Fin (e' - e + 1) ↦ E.divisorConstrainedLevel e) fun _ ↦ hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, Fintype.card_prod, Fintype.card_fin] at statusFlagWeight
  linarith

/-- When the dimension is at most four times the squared radius, its dimension-log term is bounded by a multiple of the logarithmic height. -/
theorem mul_log_twice_nat_le_height_log {m : ℕ} {n H} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    mulLogTwiceNat m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold mulLogTwiceNat
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hScaledSizeComparison : n ≤ H * n := by nlinarith
  have hRadiusCubeLeHeightRadiusCube := pow_le_pow_left₀ (by linarith) hScaledSizeComparison 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    linarith
  have hl := Real.log_le_log (by linarith) hb
  rw [Real.log_pow] at hl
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

open ShiftSpanMatrixDefects in
/-- The normalized ambient defect of the matrix assembling the shifted node span admits a uniform step degree majorant. -/
theorem exists_shift_span_matrix_defect_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L)))
        (h.e _ (indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦ E.divisorConstrainedLevel e)) / Fintype.card h.D ≤
      nodeStepDegreeBound h c E 1 := by
  obtain ⟨c, hc, hg⟩ := exists_node_pullback_degree_bound h
  let C := 24 + 16 * Real.log (Fintype.card h.D)
  refine ⟨2 * max 1 c + C, by dsimp [C]; positivity, fun {k} E e he he' ↦ ?_⟩
  let r := E.totalWindowRadius
  let m := e * (2 * r + 1) + (e + 2 * r)
  let l := Real.log (2 * E.H * ((r : ℝ) + 1))
  have hd : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by dsimp [r]; omega)
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he₂ : (e : ℝ) ≤ 2 * r := by exact_mod_cast he'
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hl : 1 / 2 ≤ l := by
    have := (EvaluationLogBounds.level_log_le_radius_height_log he₂ he₁ (Nat.cast_nonneg _) hH).1
    dsimp [l]
    linarith
  have hm : (m : ℝ) ≤ 4 * ((r : ℝ) + 1) ^ 2 := by
    dsimp [m]
    push_cast
    nlinarith
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hlog := mul_log_twice_nat_le_height_log hm₁ hm (by linarith) hH
  change mulLogTwiceNat m ≤ 3 * m * l at hlog
  have herr := dimension_log_error_le_step_bound (by linarith : (1 : ℝ) ≤ r + 1) hd
    (sum_node_degrees_nonneg h E) hl hm hlog
  have hdim := shift_span_matrix_defect_le_degree h E e (e + 2 * r)
  have hs : e + 2 * r - e + 1 = 2 * r + 1 := by omega
  conv_rhs at hdim => rw [hs]
  have hmul := mul_le_mul_of_nonneg_left (hg E e he he') (show 0 ≤ 2 * (r : ℝ) + 1 by positivity)
  have hbound := pullback_bound_mul_le_node_step_bound h (c := c) E (Hp := 1) le_rfl
  rw [← node_step_bound_add]
  have hC : nodeStepDegreeBound h C E 1 = C * ((r : ℝ) + 1) *
      (∑ v, h.numberFieldFiltrationDegree (E.z v) + ((r : ℝ) + 1) ^ 2 * l) := by
    simp [nodeStepDegreeBound, r, l]
  rw [hC]
  change _ ≤ ((2 * r + 1 : ℕ) : ℝ) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) +
    (2 * mulLogTwiceNat m + 2 * (((e * (2 * r + 1) : ℕ) : ℝ) + ((e + 2 * r : ℕ) : ℝ)) * Real.log (Fintype.card h.D)) at hdim
  simp only [r] at hmul hbound
  dsimp [m] at herr
  push_cast at hdim herr
  linarith

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open MeasureTheory Polynomial
open scoped NNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

namespace SaturatedSubspaceReduction

variable (h : NumberFieldLocalShuktaData L)

/-- The product of integral node linear factors defining saturation, with each factor taken to twice its node radius. -/
def integralSaturationPolynomial {k} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) :=
  ∏ v, PolynomialFiltrations.rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

private theorem map_node_factor_product {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) A) (R : Fin k → ℕ) (e e' : ℕ) :
    (polynomialMulMatrix (∏ v, PolynomialFiltrations.rowLinearPolynomial (g v) 0 ^ (2 * R v)) e e').map φ =
      polynomialMulMatrix (∏ v, PolynomialFiltrations.rowLinearPolynomial ((g v).map φ) 0 ^ (2 * R v)) e e' := by
  simp [PolynomialFiltrations.polynomial_mul_matrix_map, PolynomialFiltrations.rowLinearPolynomial, Polynomial.map_prod]

theorem map_int_matrix_to_residue_eq_cast {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K)
    {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toshiftedReference (O := O) t).map ι = castIntMatrix K t := by
  ext i j
  simp

/-- The relative rank between a reduced saturated subspace and the saturation of the reduced family is bounded by a local assembly defect. -/
theorem saturated_reduction_rel_le_defect {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) (he : e ≤ 2 * E.totalWindowRadius) (q : LiftedFiltration L)
    (E' : DivisorFiltrationData (h.A.res q.1.P).M k) (hE : E.IsNodeFamilyReduction q E')
    (hfin : (h.unitPaddedProduct q).matrixDefectLogSum (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))
      (indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦ E.divisorConstrainedLevel e) ≠ ∞) :
    ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤
      ((h.unitPaddedProduct q).matrixDefectLogSum (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))
        (indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) ↦ E.divisorConstrainedLevel e)).toReal := by
  let n := e + 2 * E.totalWindowRadius
  let t : Matrix (Fin n) (Fin e × Fin (n - e + 1)) (𝓞 L) := toshiftedReference (scalar_shift_compat e n)
  let S := indexedSubspaceProduct fun _ : Fin (n - e + 1) ↦ E.divisorConstrainedLevel e
  let f := integralSaturationPolynomial E.integralNodeMatrices E.R
  let u := polynomialMulMatrix f e n
  let red := h.res q
  have hcast : toF u = polynomialMulMatrix E.divisorVanishingPolynomial e n := by
    exact (map_node_factor_product (algebraMap (𝓞 L) L) E.integralNodeMatrices E.R e n).trans (by
      simp only [DivisorFiltrationData.divisorVanishingPolynomial, E.cast])
  have hmap : u.map q.1.ι = polynomialMulMatrix E'.divisorVanishingPolynomial e n :=
    (map_node_factor_product q.1.ι E.integralNodeMatrices E.R e n).trans (by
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
    dsimp only [t]
    rw [NodeReductionEstimates.section_extension_eq_monomial_image, map_int_matrix_to_residue_eq_cast]
    exact subspace_map_mono _ hpow
  have hcomap : red.red (E.divisorGeneratedFamily e e) ≤
      (red.red (E.monomialGeneratedLevel e n)).pullbackTensorValuation (u.map q.1.ι) := by
    rw [hF]
    exact red.red_inf_comap_le _ _
  have hrel : ContinuousValuedLattice.rel (red.red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤
      ContinuousValuedLattice.rel (red.red (E.monomialGeneratedLevel e n)) (E'.monomialGeneratedLevel e n) := by
    rw [hF']
    refine (ContinuousValuedLattice.rel_le_rel_of_left_le hcomap _).trans ?_
    rw [← rel_toReal_eq_lattice_rel, ← rel_toReal_eq_lattice_rel]
    exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _)
      (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _)
  have hdef := ENNReal.toReal_mono hfin (red.reduction_rel_le_local_matrix_defect t S)
  rw [rel_toReal_eq_lattice_rel, ← hspan] at hdef
  exact hrel.trans ((ContinuousValuedLattice.rel_le_rel_of_right_ge _ hm').trans hdef)

end SaturatedSubspaceReduction

variable (h : NumberFieldLocalShuktaData L)

open SaturatedSubspaceReduction in
/-- The local saturation discrepancies admit nonnegative majorants with a uniform weighted sum bound. -/
theorem exists_saturated_reduction_error_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    ∃ g : LiftedFiltration L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, g q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h c E 1) ∧
      ∀ (q : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' →
        ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤ g q := by
  obtain ⟨c, hc, statusFlagWeight⟩ := exists_shift_span_matrix_defect_bound h
  refine ⟨c, hc, fun {k} E e he1 hSecondLevelBound ↦ ?_⟩
  obtain ⟨hfin, hsum⟩ := EvaluationRankLossBounds.sum_weighted_matrix_defects_le h _ (SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct fun _ ↦ ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e) (toshiftedReference (scalar_shift_compat e (e + 2 * E.totalWindowRadius)))
  exact ⟨fun q ↦ _, fun q ↦ ENNReal.toReal_nonneg, fun s ↦ (hsum s).trans (statusFlagWeight E e he1 hSecondLevelBound),
    fun q E' hE ↦ saturated_reduction_rel_le_defect h E e hSecondLevelBound q E' hE (hfin q)⟩

end ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
end
section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

namespace ModifiedEvaluationReduction

variable (h : NumberFieldLocalShuktaData L)

theorem modified_eval_rank_loss_nonneg {k} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) q e :
    0 ≤ ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q := by
  have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (residue_eval_image_le_reduce_image h (E.divisorGeneratedFamily e e) p q)
  rw [(h.res q).reduction_preserves_rank] at h1
  exact sub_nonneg.2 h1

theorem point_valuation_dist_le_sqrt_rank_dist {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : LiftedFiltration L)
    E' (hE : E.IsNodeFamilyReduction q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) e :
    ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)))
        ((E'.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * (ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q +
        ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e)) +
      (subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e)) := by
  unfold ModifiedEvaluationReduction.evaluationRankLoss
  set a := (h.res q).red ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.divisorGeneratedFamily e e)).map (homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : subspaceRank (M := (h.A.res q.1.P).M) a =
      subspaceRank ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) := (h.res q).reduction_preserves_rank _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    aesop
  have hGenericImageRankEqSlope : subspaceRank ((E.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) = E.asymptoticSlope e := by
    rw [← E.divisor_generated_eval_eq_diagonal e hp', PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp', E.divisor_generated_rank_eq_slope]
  have hReducedImageRankEqSlope : subspaceRank b = E'.asymptoticSlope e := by
    rw [hb, ← E'.divisor_generated_eval_eq_diagonal e hq, PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hq, E'.divisor_generated_rank_eq_slope]
  have hRelativeRankBoundOrEq : ContinuousValuedLattice.rel a b ≤ ContinuousValuedLattice.rel a x + ContinuousValuedLattice.rel x b := ContinuousValuedLattice.rel_triangle_bound _ _ _
  have hax : ContinuousValuedLattice.rel a x = subspaceRank a - subspaceRank x := by
    rw [ContinuousValuedLattice.rel_eq_val_sup_sub, sup_eq_left.2 (residue_eval_image_le_reduce_image h (E.divisorGeneratedFamily e e) p q), lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
  have hxb : ContinuousValuedLattice.rel x b ≤ ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) :=
    valuation_rel_matrix_image_le _ _ _
  have hd : ContinuousValuedLattice.valuationDistance a b = 2 * ContinuousValuedLattice.rel a b + (subspaceRank b - subspaceRank a) := by
    have statusFlagWeight := ContinuousValuedLattice.val_sub_eq_rel_sub_rel a b
    rw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank] at statusFlagWeight
    rw [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel]
    linarith
  have hg1 := h.constraint_rank_gain_nonneg E q E' hE (e - 1)
  have hPointwiseRankOrTermBound : E'.asymptoticSlope e - E.asymptoticSlope e ≤ subspaceRank (E'.divisorConstrainedLevel e) - subspaceRank (E.divisorConstrainedLevel e) := by
    unfold PolynomialFiltrations.DivisorFiltrationData.asymptoticSlope
    linarith
  linarith

/-- The aggregate node constraint rank gain majorant is bounded by the standard node step majorant with an adjusted constant. -/
theorem weighted_rank_gain_bound_le_step_bound {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) c :
    2 * (E.totalWindowRadius : ℝ) * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤
      nodeStepDegreeBound h (2 + 2 * max c 0) E 1 := by
  have hS := sum_node_degrees_nonneg h E
  have hΛ := node_height_radius_log_nonneg h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have hSecondBasisCoordinateEq : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.totalWindowRadius := by simp
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [node_step_bound_eq_mul_base]
  unfold nodeHeightDegreeBase
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.numberFieldFiltrationDegree (E.z v)
  set r : ℝ := (E.totalWindowRadius : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by grind
    rw [hL]
    positivity
  · have h1 : (1 : ℝ) ≤ r := by
      aesop
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * E.H * r) := by bound
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        bound
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        nlinarith
      nlinarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      by positivity
    nlinarith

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
  classical
  obtain ⟨c1, hc1, H1⟩ := exists_weighted_eval_rank_loss_bound h
  obtain ⟨c2, hSecondaryRatePos, H2⟩ := exists_saturated_reduction_error_bound h
  obtain ⟨hTransportedIdentity, hCombinedCheckCircuit⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  have hc3 : 0 ≤ 2 + 2 * max hTransportedIdentity 0 := by positivity
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max hTransportedIdentity 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev (e : ℕ) (q : LiftedFiltration L) := ModifiedEvaluationReduction.evaluationRankLoss h (E.divisorGeneratedFamily e e) p q
  let G : ℕ → LiftedFiltration L → ℝ := fun e ↦
    if he : 1 ≤ e ∧ e ≤ 2 * E.totalWindowRadius then Classical.choose (H2 E e he.1 he.2) else fun _ ↦ 0
  obtain ⟨X, hQuantityNonneg, hSum, hX⟩ := hCombinedCheckCircuit E
  have hRankGainWeightedSumBound (s : Finset (LiftedFiltration L)) :=
    (hSum s).trans (weighted_rank_gain_bound_le_step_bound h E hTransportedIdentity)
  refine ⟨fun e q ↦ 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 hSecondLevelBound
  have hG : G e = Classical.choose (H2 E e he1 hSecondLevelBound) := by grind
  have hMajorantSummable := Classical.choose_spec (H2 E e he1 hSecondLevelBound)
  rw [← hG] at hMajorantSummable
  obtain ⟨hRequiredSideCondition, hSaturationErrorWeightedBound, hPointwiseApproximationBound⟩ := hMajorantSummable
  obtain ⟨hdeg, hEvalSum⟩ := H1 E p Hp hp hHp hp1 hp2 e he1 hSecondLevelBound
  refine ⟨fun q ↦ ?_, fun s ↦ ?_, hdeg.trans (node_step_bound_mono_constant h (by linarith) E hHp),
    fun q E' hE hq ↦ ?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (modified_eval_rank_loss_nonneg h E p q e) (hRequiredSideCondition q))) (hQuantityNonneg q)
  · have h1 := hEvalSum s
    change ∑ q ∈ s, ev e q * h.normalizedPrimeLogWeight q ≤ _ at h1
    have h2 := hSaturationErrorWeightedBound s
    have h3 := hRankGainWeightedSumBound s
    have hb1 := node_step_bound_one_le h hSecondaryRatePos E hHp
    have hBetaCubeAtLeastOne := node_step_bound_one_le h hc3 E hHp
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hScaledErrorAndValuationBounds : nodeStepDegreeBound h (2 * c1 + 2 * c2 + (2 + 2 * max hTransportedIdentity 0)) E Hp =
        2 * nodeStepDegreeBound h c1 E Hp + 2 * nodeStepDegreeBound h c2 E Hp + nodeStepDegreeBound h (2 + 2 * max hTransportedIdentity 0) E Hp := by
      simp only [node_step_bound_eq_mul_base]
      ring
    linarith
  · have hd := point_valuation_dist_le_sqrt_rank_dist h E p hp q E' hE hq e
    have hrel := hPointwiseApproximationBound q E' hE
    have hgain := Finset.single_le_sum (s := Finset.Icc 1 (2 * E.totalWindowRadius))
      (fun e _ ↦ h.constraint_rank_gain_nonneg E q E' hE e) (Finset.mem_Icc.2 ⟨he1, hSecondLevelBound⟩)
    change _ ≤ h.nodeConstraintRankGain E E' at hgain
    rw [← hX q E' hE] at hgain
    simp only [ev]
    linarith

end ModifiedNodeEvaluation.NodeEvaluationEstimates
namespace ModifiedNodeEvaluation
open Shukta MetricCone CompleteCAT0Space

variable (h : NumberFieldLocalShuktaData L)

/-- Every relevant modified evaluation step has bounded negative degree and a nonnegative local reduction error majorant with bounded weighted sum. -/
theorem exists_modified_eval_step_bounds : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → LiftedFiltration L → ℝ, ∀ j < 2 * E.totalWindowRadius, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, ε j q * h.normalizedPrimeLogWeight q ≤ NodeEvaluationEstimates.nodeStepDegreeBound h c E Hp) ∧
      -h.normalizedLevelObjective ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)) ≤ NodeEvaluationEstimates.nodeStepDegreeBound h c E Hp ∧
      ∀ (q : LiftedFiltration L) (E' : DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)))
          ((E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)).step (E.totalWindowRadius - j)) ≤ ε j q := by
  obtain ⟨c, hc, herr⟩ := NodeEvaluationEstimates.card_mul_inv_T_pow_five_le h
  refine ⟨c, hc, fun {k} E p Hp hp hHp hp1 hp2 ↦ ?_⟩
  obtain ⟨ε, hε⟩ := herr E p Hp hp hHp hp1 hp2
  refine ⟨fun j ↦ ε (j + 1), fun j hj ↦ ?_⟩
  obtain ⟨hn, hs, hd, hr⟩ := hε (j + 1) (by omega) (by omega)
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by simpa [Prod.ext_iff] using hp
  rw [NodeEvaluationEstimates.modified_eval_step_eq_saturated_image E.toDivisorFiltrationData hp' j]
  refine ⟨hn, hs, hd, fun q E' hE hq ↦ ?_⟩
  have hR : E'.totalWindowRadius = E.totalWindowRadius := by
    simp [DivisorFiltrationData.totalWindowRadius, hE.2.2]
  rw [← hR, NodeEvaluationEstimates.modified_eval_step_eq_saturated_image E' hq j]
  exact hr q E' hE hq

end ModifiedNodeEvaluation
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open ModifiedNodeEvaluation ModifiedNodeEvaluation.NodeEvaluationEstimates

/-- The modified node evaluation degree and its weighted reduction error satisfy the uniform estimate for sufficiently large constants. -/
theorem exists_node_evaluation_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeEvaluationDegreeBound fieldConstant := by
  obtain ⟨c, hc, hb⟩ := exists_modified_eval_step_bounds h
  refine ⟨2 * c, fun C hC k E p Hp hp hHp h1 h2 ↦ ?_⟩
  obtain ⟨ε, hε⟩ := hb E p Hp hp hHp h1 h2
  let n := 2 * E.totalWindowRadius
  let B := nodeStepDegreeBound h c E Hp
  have htotal : (n : ℝ) * B ≤ h.nodeEvaluationDegreeMajorant C E Hp := by
    dsimp [n, B]
    rw [node_step_bound_eq_mul_base]
    change _ ≤ C * ((E.totalWindowRadius : ℝ) + 1) ^ 2 * nodeHeightDegreeBase h E Hp
    push_cast
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (node_height_degree_base_nonneg h E hHp)
    exact (show 2 * (E.totalWindowRadius : ℝ) * (c * (E.totalWindowRadius + 1)) ≤
      (2 * c) * ((E.totalWindowRadius : ℝ) + 1) ^ 2 by nlinarith).trans (by gcongr)
  have hsum (f : ℕ → ℝ) (hf : ∀ j < n, f j ≤ B) :
      ∑ j ∈ Finset.range n, f j ≤ h.nodeEvaluationDegreeMajorant C E Hp := by
    apply le_trans _ htotal
    simpa [nsmul_eq_mul] using (Finset.range n).sum_le_card_nsmul f B fun j hj ↦ hf j (Finset.mem_range.1 hj)
  refine ⟨modified_evaluation_finitely_generated h E p hp, ?_, ?_⟩
  · rw [modified_eval_degree_eq_step_sum h E (by simpa [Prod.ext_iff] using hp)]
    exact hsum _ fun j hj ↦ (hε j hj).2.2.1
  · refine ⟨fun q ↦ ∑ j ∈ Finset.range n, ε j q, fun q ↦ Finset.sum_nonneg fun j hj ↦
      (hε j (Finset.mem_range.1 hj)).1 q, fun s ↦ ?_, fun q E' hE hq ↦ ?_⟩
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact hsum _ fun j hj ↦ (hε j hj).2.1 s
    · refine (modified_eval_red_dist_sq_le_step_sum h E p q E' hE hq).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq) (by positivity))

end NumberFieldLocalShuktaData

end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

def fiberField (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F) S :=
  h.normalizedLevelObjective S + ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (unitStep ((h.res p).red S)) (u p)

end AdjustedGridDegrees
open Set
section
open Shukta MetricCone CompleteCAT0Space

/-- A filtration's lower and upper support bounds give two-sided estimates on the pairing change under inclusion of unit subspaces. -/
theorem step_pairing_gap_between_slope_bounds {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] u {lo hi} (hPositiveMultiplicity : 0 ≤ lo) (hEndpointsOrdered : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (unitStep B) u - conePairing (unitStep A) u ∧
      conePairing (unitStep B) u - conePairing (unitStep A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a ↦
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint := (ValuedFiltration.integrable_centered_val_inf_step B u).sub (ValuedFiltration.integrable_centered_val_inf_step A u)
  have heq : conePairing (unitStep B) u - conePairing (unitStep A) u = ∫ a, g a := by
    rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf, ValuedFiltration.pairing_unit_step_eq_integral_val_inf,
      ← integral_sub (ValuedFiltration.integrable_centered_val_inf_step B u) (ValuedFiltration.integrable_centered_val_inf_step A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha ↦ top_unique (hlo ▸ u.anti ha)
  let I (c : ℝ) := (Ioc (0 : ℝ) c).indicator fun _ ↦ D
  have hind (c : ℝ) (hc : 0 ≤ c) : Integrable (I c) ∧ (∫ a, I c a) = c * D :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)), by simp [I, hc]⟩
  have hg (a : ℝ) : I lo a ≤ g a ∧ g a ≤ I hi a := by
    by_cases h0 : a ≤ 0
    · simp [I, g, h0, htop a (h0.trans hPositiveMultiplicity), not_lt_of_ge h0]
    have ha : 0 < a := lt_of_not_ge h0
    by_cases h1 : a ≤ lo
    · simp [I, g, h0, ha, h1, h1.trans hEndpointsOrdered, htop a h1, D]
    by_cases h2 : a ≤ hi
    · have hmono := ValuedFiltration.val_le_val_of_le (inf_le_inf_right (u.step a) hAB)
      have hle := ContinuousValuedLattice.val_inf_increment_le (u.step a) hAB
      simpa [I, g, h0, ha, h1, h2, D, inf_comm (u.step a)] using And.intro hmono hle
    · simp [I, g, h0, ha, h1, h2, hhi a (lt_of_not_ge h2)]
  obtain ⟨hloI, hlo'⟩ := hind lo hPositiveMultiplicity
  obtain ⟨hhiI, hhi'⟩ := hind hi (hPositiveMultiplicity.trans hEndpointsOrdered)
  rw [heq, ← hlo', ← hhi']
  exact ⟨integral_mono hloI hint fun a ↦ (hg a).1, integral_mono hint hhiI fun a ↦ (hg a).2⟩

end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space

/-- Bounds the cone-pairing difference for nested subspaces by their valuation difference times the two filtration support endpoints. -/
theorem step_pairing_gap_bounds_signed {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] u {lo hi} (hEndpointsOrdered : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (unitStep B) u - conePairing (unitStep A) u ∧
      conePairing (unitStep B) u - conePairing (unitStep A) u ≤ hi * (val B - val A) := by
  have hSubgradBound : ∀ a, hi - lo < a → (u.translateLevels (-lo)).step a = ⊥ := by bound
  obtain ⟨h1, h2⟩ := step_pairing_gap_between_slope_bounds (u.translateLevels (-lo)) le_rfl (by linarith) (by simp_all) hSubgradBound hAB
  rw [ValuedFiltration.pairing_translate_right, ValuedFiltration.pairing_translate_right, ValuedFiltration.slope_moment_unit_step, ValuedFiltration.slope_moment_unit_step] at h1 h2
  grind

end AdjustedGridDegrees
section
open Shukta

namespace FiniteJoinDefects

theorem local_join_defect_eq_fold_matrix_defect {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : RankedSubspaceSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {κ} [Fintype κ]
    [DecidableEq κ] S S' :
    B.localJoinDefect S S' = B.matrixDefectLogSum (toshiftedReference (foldMatrix ℤ κ)) (S.degree_direct_sum_of_generated S') := by
  unfold PrimeLocalScalarExtension.localJoinDefect PrimeLocalScalarExtension.matrixDefectLogSum
  rw [B.local_matrix_image_int_cast, B.localization_preserves_direct_sum]
  simp only [toF, map_int_fold_matrix]
  simp only [foldMatrix, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, SubspaceSystem.Sub.subspace_map_one]


theorem local_join_defect_ne_top_of_generated (h : NumberFieldLocalShuktaData L) {κ} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') p : (h.unitPaddedProduct p).localJoinDefect S S' ≠ ∞ := by
  rw [local_join_defect_eq_fold_matrix_defect]
  exact (ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.EvaluationRankLossBounds.sum_weighted_matrix_defects_le
    h _ (hS.degree_direct_sum_of_generated hS') (toshiftedReference (foldMatrix ℤ κ))).1 p

end FiniteJoinDefects
end
namespace PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem local_subspace_map_top : B.localSubspaceOrderHom (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.local_image_pure_and_rank_eq (⊤ : M.Sub κ)
  exact ClosedSubspaceSystem.IsSaturatedSubspace.saturated_eq_of_le_of_rank_le h.1 ClosedSubspaceSystem.isSaturated_base_pow_and_rank.1 h.1.2.1
    (le_of_eq (by rw [ClosedSubspaceSystem.isSaturated_base_pow_and_rank.2, h.2, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, B.total_valuation_eq_one, mul_one]))

theorem local_subspace_map_bot : B.localSubspaceOrderHom (⊥ : M.Sub κ) = ⊥ := by
  have h := B.local_image_pure_and_rank_eq (⊥ : M.Sub κ)
  exact (ClosedSubspaceSystem.IsSaturatedSubspace.saturated_eq_of_le_of_rank_le ClosedSubspaceSystem.isSaturated_bot_and_rank_zero.1 h.1 bot_le
    (le_of_eq (by rw [h.2, RankedSubspaceSystem.subspace_rank_bot, ClosedSubspaceSystem.isSaturated_bot_and_rank_zero.2]))).symm

end PrimeLocalScalarExtension
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

namespace LocalJoinDefectCorrections

theorem pairing_box_two_smul_formula (p : LiftedFiltration L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    conePairing (unitStep ((h.res p).red S)) u + conePairing (unitStep ((h.res p).red S')) u - ((h.unitPaddedProduct p).localJoinDefect S S').toReal ≤
      conePairing (unitStep ((h.res p).red (S ⊔ S'))) u + conePairing (unitStep ((h.res p).red (S ⊓ S'))) u := by
  have reduced_join_val_gap_le_join_defect : val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
        ((h.unitPaddedProduct p).localJoinDefect S S').toReal := by
    have hc := (h.res p).reduction_rel_le_local_matrix_defect (toshiftedReference (foldMatrix ℤ Unit)) (S.degree_direct_sum_of_generated S')
    rw [← FiniteJoinDefects.local_join_defect_eq_fold_matrix_defect] at hc
    simp only [toF, map_int_fold_matrix] at hc
    simp only [foldMatrix, (h.res p).reduction_preserves_direct_sum,
      SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, SubspaceSystem.Sub.subspace_map_one] at hc
    have ht := ENNReal.toReal_mono (FiniteJoinDefects.local_join_defect_ne_top_of_generated h S S' hS hS' p) hc
    rw [rel_toReal_eq_lattice_rel] at ht
    unfold ContinuousValuedLattice.rel at ht
    rw [inf_eq_right.2 (sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right))] at ht
    simp_all
  obtain ⟨one_le_index1, -⟩ := step_pairing_gap_bounds_signed u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi (sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right))
  obtain ⟨-, three_le_two_pow_i1⟩ := step_pairing_gap_bounds_signed u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi (le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right))
  have hScaledPrimeConv := ValuedFiltration.pairing_unit_step_supermodular u ((h.res p).red S) ((h.res p).red S')
  have m1 := ContinuousValuedLattice.val_sup_add_val_inf ((h.res p).red S) ((h.res p).red S')
  have hAuxiliaryIdentity : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp [lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank]
    exact RankedSubspaceSystem.subspace_rank_modular S S'
  have hγ := reduced_join_val_gap_le_join_defect
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at three_le_two_pow_i1
  linarith

end LocalJoinDefectCorrections

/-- The locally adjusted step degree satisfies the join-meet inequality up to four when the correction filtrations are centered and have support width one. -/
theorem adjusted_step_degree_sup_inf (ν : h.PrimeLocalPointFamily) s (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : LiftedFiltration L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    fiberField h ν s u S + fiberField h ν s u S' - 4 ≤ fiberField h ν s u (S ⊔ S') + fiberField h ν s u (S ⊓ S') := by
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
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hw : 0 ≤ w p := by
      show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
      positivity
    linarith [mul_le_mul_of_nonneg_left (hf p hp) hw]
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
      (FiniteJoinDefects.local_join_defect_ne_top_of_generated h S S' hS hS' p) (ν.n p).pt.2
  have h2 := sum_le s r fun p _ ↦ LocalJoinDefectCorrections.pairing_box_two_smul_formula h p (u p) (lo p) (hlo p) (hhi p) hS hS'
  have hdeg := h.field_degree_sup_inf_with_local_defect S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; grind)] at hdeg
  simp at hdeg
  dsimp only [d, r, w, D] at h1 h2
  unfold fiberField
  linarith

end AdjustedGridDegrees
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

/-- The integral of the adjusted step degree equals the negative adjusted filtration degree plus the weighted residue pairings. -/
theorem integral_adjusted_step_degree_eq (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) {y} (hy : h.IsFinitelyGeneratedFiltration y) :
    ∫ a, fiberField h ν s u (y.step a) = -h.localPointAdjustedFiltrationDegree ν y + ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p y) (u p) := by
  classical
  have hfin := hy.1
  have hb := fun p ↦
    ValuedFiltration.integrable_apply_step_of_finite_range hfin (fun S ↦ (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1)
      (by rw [FiltrationLift.local_subspace_map_bot]
          exact ClosedSubspaceSystem.lattice_degree_bot (ν.n p).pt.2)
      (by rw [FiltrationLift.local_subspace_map_top, ClosedSubspaceSystem.SaturatedLatticeEmbedding.lattice_degree_origin_eq_degree_defect (ν.n p).pt.2]
          exact ν.integerMatrixDegreeDefect p)
  have hPrimaryStepRepresentation : ∀ p a, (h.reduceFiltration p y).step a = (h.res p).red (y.step a) := by aesop
  have hip := fun p ↦ by
    simpa [hPrimaryStepRepresentation, hIntegratedFormula] using ValuedFiltration.integrable_centered_weighted_tail (h.reduceFiltration p y) (u p)
  have hReducedPairingIntegral : ∀ p, conePairing (h.reduceFiltration p y) (u p) = ∫ a, conePairing (unitStep ((h.res p).red (y.step a))) (u p) :=
    fun p ↦ by rw [ValuedFiltration.pairing_eq_integral_centered_step]
               simp_all
  have hLocalPairingIntegral :=
    fun p ↦ (h.toPlaceEmbedding p).busemann_eq_integral_on_degree_zero y hfin _ (ν.integerMatrixDegreeDefect p)
  have hd := Ext.integrable_field_degree_steps h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ ↦ (hb p).const_mul (h.normalizedPrimeLogWeight p)
  have hI := integrable_finset_sum s fun p _ ↦ (hip p).const_mul (h.normalizedPrimeLogWeight p)
  simp only [fiberField]
  rw [integral_add (by simp_all) hI, integral_add hd hB,
    integral_finset_sum _ fun p _ ↦ (hb p).const_mul (h.normalizedPrimeLogWeight p),
    integral_finset_sum _ fun p _ ↦ (hip p).const_mul (h.normalizedPrimeLogWeight p)]
  simp [integral_const_mul, ← hLocalPairingIntegral, ← hReducedPairingIntegral, NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, Ext.numberFieldFiltrationDegree]
  ring

end AdjustedGridDegrees
section
open Shukta MetricCone CompleteCAT0Space

/-- A join-meet inequality with error on a sublattice gives an integral convolution inequality for bounded grid filtrations. -/
theorem integral_box_supermodularity_bound {𝔏} [NormalizedCompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : ValuedFiltration 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (hMeshLeRadius : δ ≤ R)
    (my : IsBoundedGridFiltration y δ R) (hGridBound : IsBoundedGridFiltration z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  obtain ⟨q, hq, hqb⟩ := exists_dyadic_length_log_bound ((one_le_div hδ).mpr hMeshLeRadius)
  obtain ⟨hY, hLeftGridStepRecovery⟩ := IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨integerNodeProjectiveConv, hRightGridStepRecovery⟩ := IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ hGridBound (le_refl ⌊R / δ⌋₊)
  have hNormEstimate := DiscreteLatticeConvolution.int_convolution_sum_lower_bound hY integerNodeProjectiveConv hq (hLeftGridStepRecovery.trans hRightGridStepRecovery.symm) (fun a ↦ a ∈ P)
    (fun j ↦ ⟨hy _, hz _⟩) (fun a b ha hb ↦ hsup a ha b hb) (fun a b ha hb ↦ hinf a ha b hb) χ hbot e
    (fun a b ha hb ↦ hχ a ha b hb)
  rw [Finset.sum_add_distrib] at hNormEstimate
  have hy' := my.grid_filtration_floor_radius hδ
  have hz' := hGridBound.grid_filtration_floor_radius hδ
  rw [hy'.intervalIntegral_ite_neg_eq hδ χ hbot htop (r := ⌊R / δ⌋₊) le_rfl,
    hz'.intervalIntegral_ite_neg_eq hδ χ hbot htop (r := ⌊R / δ⌋₊) le_rfl,
    (hy'.box hδ hz').intervalIntegral_ite_neg_eq hδ χ hbot htop (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, my.box_step_eq_int_convolution hδ hGridBound,
    mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have hAdelicStarBound : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    simp_all
  nlinarith

end
namespace AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable (h : NumberFieldLocalShuktaData L)

namespace GridBoxPairingTest

theorem adjusted_step_degree_bot (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) u :
    fiberField h ν s u ⊥ = 0 := by
  have hr : ∀ p : LiftedFiltration L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p ↦
    NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (by
      rw [lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank, RankedSubspaceSystem.subspace_rank_bot])
  simp [fiberField, h.field_degree_bot_eq_zero, FiltrationLift.local_subspace_map_bot, hr, ValuedFiltration.unit_step_bot_eq_zero, ClosedSubspaceSystem.lattice_degree_bot (ν.n _).pt.2]

theorem adjusted_step_degree_top_of_centered (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) : fiberField h ν s u ⊤ = 0 := by
  have hb : ∀ p : LiftedFiltration L, (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom ⊤) (ν.n p).pt.1 = 0 := fun p ↦ by
    have h1 := ClosedSubspaceSystem.lattice_degree_base_pow (ι := Unit) (ν.n p).pt.2
    have h2 := ν.integerMatrixDegreeDefect p
    simp [FiltrationLift.integerMatrixDegreeDefect] at h2
    have hPowerOrMembershipBound : SubspaceSystem.Sub.pow Unit (h.toPlaceEmbedding p).T.o = (h.toPlaceEmbedding p).T.o := SubspaceSystem.Sub.ext fun x ↦ by
      rw [SubspaceSystem.Sub.mem_subspace_coordinate_power]
      exact ⟨fun hx ↦ hx (), fun hx _ ↦ hx⟩
    rw [FiltrationLift.local_subspace_map_top]
    simp_all
  simp [fiberField, h.field_degree_top_eq_zero, hb, (h.res _).red_top_eq_top, ValuedFiltration.unit_step_top_eq_const_one, ValuedFiltration.pairing_const_eq_mul_moment, hIntegratedFormula]

/-- The squared norm of a centered convolution equals the sum of its pairings with the two input filtrations. -/
theorem centered_box_norm_sq_eq_pairing_sum {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (hm : totalValuation 𝔏 = 1) (x y : ValuedFiltration 𝔏) :
    radialNorm (x ⊞₂ y).centerBySlopeMoment ^ 2 = conePairing x (x ⊞₂ y).centerBySlopeMoment + conePairing y (x ⊞₂ y).centerBySlopeMoment := by
  rw [ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, FiltrationUltralimitTheory.radial_norm_box_sq_eq_pairing_sum]
  simp only [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.pairing_translate_right,
    ValuedFiltration.slope_moment_box_add, cone_pairing_comm (x ⊞₂ y)]
  ring

def scaledBlockComparison R := Real.toNNReal (4 * R)⁻¹

theorem coe_grid_box_scale {R} (hR : 0 < R) : (scaledBlockComparison R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

/-- Centering and scaling a filtration with slopes in the doubled radius interval gives support width at most one. -/
theorem scaled_center_support_width_one {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {B : ValuedFiltration 𝔏} {R} (hR : 0 < R) (hB : HasBoundedSlopeRange B (R + R)) :
    (scaledBlockComparison R • B.centerBySlopeMoment).step ((-(2 * R) - B.slopeMoment) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.slopeMoment) / (4 * R) + 1 < a → (scaledBlockComparison R • B.centerBySlopeMoment).step a = ⊥ := by
  obtain ⟨hB1, hRelTendstoZero⟩ := hB
  have hPrimaryStepRepresentation : ∀ a, (scaledBlockComparison R • B.centerBySlopeMoment).step a = B.step (a * (4 * R) + B.slopeMoment) := fun a ↦ by
    rw [ValuedFiltration.smul_filtration_step (by
    simp_all [scaledBlockComparison]), ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, coe_grid_box_scale hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha ↦ ?_⟩
  · grind
  · rw [hPrimaryStepRepresentation]
    apply hRelTendstoZero
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

/-- The centered convolution of the two reduced filtrations, scaled by the reciprocal of four times the radius. -/
def gridBoxPairingTestFiltration (y z : h.W.M.F) (R : ℝ) (p : LiftedFiltration L) : (h.A.res p.1.P).M.F :=
  scaledBlockComparison R • (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment

theorem grid_box_defect_pairing_formula p y z {R} (hR : 0 < R) :
    h.gridBoxReductionDefect p y z R = conePairing (h.reduceFiltration p y) (gridBoxPairingTestFiltration h y z R p) + conePairing (h.reduceFiltration p z) (gridBoxPairingTestFiltration h y z R p) -
      conePairing (h.reduceFiltration p (y ⊞₂ z)) (gridBoxPairingTestFiltration h y z R p) := by
  let B := h.reduceFiltration p y ⊞₂ h.reduceFiltration p z
  have hcent := ValuedFiltration.centered_innerProd_eq_sub_means (h.residue_unit_total_valuation_eq_one p)
    (h.reduceFiltration p (y ⊞₂ z)) B.centerBySlopeMoment
  rw [ValuedFiltration.centered_idem (h.residue_unit_total_valuation_eq_one p),
    ValuedFiltration.centered_mean_eq_zero (h.residue_unit_total_valuation_eq_one p), mul_zero, sub_zero] at hcent
  unfold NumberFieldLocalShuktaData.gridBoxReductionDefect gridBoxPairingTestFiltration
  rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_smul_right, coe_grid_box_scale hR,
    hcent, centered_box_norm_sq_eq_pairing_sum (h.residue_unit_total_valuation_eq_one p)]
  ring

end GridBoxPairingTest

end AdjustedGridDegrees
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable (h : NumberFieldLocalShuktaData L)

open AdjustedGridDegrees

theorem degreeComparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasGridBoxDefectLowerBound fieldConstant := by
  refine ⟨96, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro y z δ R hδ hMeshLeRadius hLeftFiltrationGenerated hRightFiltrationGenerated my hGridBound ν s hs
  have hR := lt_of_lt_of_le hδ hMeshLeRadius
  let u := GridBoxPairingTest.gridBoxPairingTestFiltration h y z R
  have hIntegratedFormula : ∀ p, (u p).slopeMoment = 0 := fun p ↦ by
    dsimp [u, GridBoxPairingTest.gridBoxPairingTestFiltration]
    rw [ValuedFiltration.slope_moment_smul, ValuedFiltration.centered_mean_eq_zero (h.residue_unit_total_valuation_eq_one p), mul_zero]
  have hRightBoundedSlopes : HasBoundedSlopeRange z R := ⟨hGridBound.2.1, hGridBound.2.2⟩
  have hLocalSlopeSupportBounds := fun p : LiftedFiltration L ↦ GridBoxPairingTest.scaled_center_support_width_one hR
    (HasBoundedSlopeRange.box ((NumberFieldLocalShuktaData.rational_filtration_norm_bound h p (y := y) (δ := δ) (R := R)).1 (⟨my.2.1, my.2.2⟩))
      ((NumberFieldLocalShuktaData.rational_filtration_norm_bound h p (y := z) (δ := δ) (R := R)).1 hRightBoundedSlopes))
  have hIntegratedJoinMeetEstimate := integral_box_supermodularity_bound (fiberField h ν s (u)) {S | h.W.IsGeneratedSubspace S}
    (fun a ha b hb ↦ SubspaceSystem.IsGeneratedSubspace.sup ha hb) (fun a ha b hb ↦ SubspaceSystem.IsGeneratedSubspace.inf ha hb)
    (GridBoxPairingTest.adjusted_step_degree_bot h ν s _) (GridBoxPairingTest.adjusted_step_degree_top_of_centered h ν s _ hIntegratedFormula) (by norm_num : (0 : ℝ) ≤ 4)
    (fun S hS S' hS' ↦ adjusted_step_degree_sup_inf h ν s (u) hs
      (fun p ↦ (-(2 * R) - (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).slopeMoment) / (4 * R)) (fun p ↦ (hLocalSlopeSupportBounds p).1)
      (fun p a ha ↦ (hLocalSlopeSupportBounds p).2 a ha) hS hS') (fun a ↦ hLeftFiltrationGenerated.2 a) (fun a ↦ hRightFiltrationGenerated.2 a) hδ hMeshLeRadius my hGridBound
  rw [integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hLeftFiltrationGenerated, integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hRightFiltrationGenerated,
    integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula (h.pairing_add_inner_le_pairing_box hLeftFiltrationGenerated hRightFiltrationGenerated)] at hIntegratedJoinMeetEstimate
  simp_rw [GridBoxPairingTest.grid_box_defect_pairing_formula h _ y z hR,
    ← show u = GridBoxPairingTest.gridBoxPairingTestFiltration h y z R from rfl,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]
                                          linarith))
  nlinarith

end NumberFieldLocalShuktaData

end
section
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace Ext.ScalarExtendedFiltrations
variable (h : Ext L)

theorem field_extension_preserves_rank U : subspaceRank (h.ext Unit U) = subspaceRank U := by
  have h1 := h.restriction_embedding_rank (h.ext Unit U)
  rw [h.embed_scalar_extension_eq_copies, RankedSubspaceSystem.subspace_rank_product_eq_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by
    rw [← Module.finrank_eq_card_basis h.b]
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  nlinarith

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

theorem stepFiltration_eq_chainToFiltration x (hx : x.HasFiniteFiltrationSupport) : h.W.F x = scalarExtendFiltration h (h.A.F x) :=
  ValuedFiltration.ext (funext fun a ↦ by simp [scalarExtendFiltration, h.extended_realization_step x a hx])

theorem scalar_extend_filtration_generated {y} (hy : h.A.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration (scalarExtendFiltration h y) := by
  refine ⟨?_, fun a ↦ h.is_generated_scalar_extension _ (hy.2 a)⟩
  change (Set.range ((h.ext Unit) ∘ y.step)).Finite
  rw [Set.range_comp]
  exact hy.1.image _

theorem scalar_extend_filtration_degree_eq {y} (hy : h.A.IsFinitelyGeneratedFiltration y) : h.numberFieldFiltrationDegree (scalarExtendFiltration h y) = h.deg.D y := by
  simp only [numberFieldFiltrationDegree, scalarExtendFiltration]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦ h.field_degree_scalar_extension_eq _ (hy.2 a))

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
  have hE : ((h.W.F x).discretizeLevels δ θ hδ).truncateRange a =
      scalarExtendFiltration h.toExt (y.truncateRange a) := by
    rw [stepFiltration_eq_chainToFiltration h.toExt x hx]
    change (scalarExtendFiltration h.toExt y).truncateRange a = _
    exact (ValuedFiltration.map_valuation_preserving_truncate _ _ _ a y).symm
  rw [hE, stepFiltration_eq_chainToFiltration h.toExt x hx, scalar_extend_filtration_norm_eq]
  exact ⟨scalar_extend_filtration_generated h.toExt hgen, (scalar_extend_filtration_degree_eq h.toExt hgen).trans_le
    (hD.trans (mul_le_mul_of_nonneg_right hc (add_nonneg (radial_norm_nonneg _) hδ.le)))⟩

end NumberFieldLocalShuktaData

end
section
open Shukta
namespace NodeCoefficientCuts
variable (h : NumberFieldLocalShuktaData L)

theorem node_subspace_is_generated {k} (E : h.IntegralNumberFieldNodeFamily k) e : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) :=
  ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.node_subspace_is_generated h E e
end NodeCoefficientCuts
namespace FullNodeSubspaceDegrees
variable (h : NumberFieldLocalShuktaData L)

/-- Bounds the degree of the full node subspace below by the negative sum of node filtration degrees and a uniform logarithmic error. -/
theorem exists_full_node_subspace_degree_lower : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    -∑ v, h.numberFieldFiltrationDegree (E.z v) - c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) ≤ h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  obtain ⟨c, hc, hb⟩ := ModifiedNodeEvaluation.NodeEvaluationEstimates.exists_node_pullback_degree_bound h
  refine ⟨4 * c, by positivity, fun {k} E ↦ ?_⟩
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with hz | hr
  · have ht : E.divisorConstrainedLevel 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [hz, mul_zero, ht, h.field_degree_top_eq_zero]
    simpa using neg_nonpos.2 (ModifiedNodeEvaluation.NodeEvaluationEstimates.sum_node_degrees_nonneg h E)
  have H := hb E (2 * E.totalWindowRadius) (by omega) le_rfl
  unfold ModifiedNodeEvaluation.NodeEvaluationEstimates.nodePullbackDegreeBound at H
  have hr' : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hr
  have hlog := ModifiedNodeEvaluation.NodeEvaluationEstimates.node_height_radius_log_nonneg h E
  have hsq : ((E.totalWindowRadius : ℝ) + 1) ^ 2 ≤ 4 * (E.totalWindowRadius : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg hc hlog)]

end FullNodeSubspaceDegrees
end
end
section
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

open Polynomial in
theorem action_monomial_matrix_eq_zero_pad (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    generated_subspace_action h.W.M.W (toF (𝔽 := L) (polynomialMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) x = zeroPadCoefficientPrefix h q x := by
  funext j
  rw [generated_subspace_action_apply]
  simp only [Matrix.map_apply, polynomialMulMatrix, ← pow_add]
  unfold zeroPadCoefficientPrefix
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by omega⟩]
    · simp_all
    · aesop
    simp
  · apply Finset.sum_eq_zero
    aesop

theorem eval_zero_matrix_action {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    generated_subspace_action h.W.M.W (toF (𝔽 := L) (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0)) x = fun _ ↦ x ⟨0, he⟩ := by
  funext u
  rw [generated_subspace_action_apply]
  simp [Matrix.map_apply, PolynomialFiltrations.tensorFunctional]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := by grind
    simp_all
  simp

theorem mem_monomial_tail_iff {q r : ℕ} {G} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (monomialTailSubspace h q G).1 ↔ zeroPadCoefficientPrefix h q x ∈ G.1 := by
  unfold monomialTailSubspace
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_monomial_matrix_eq_zero_pad]

/-- Membership in a leading coefficient subspace is witnessed by a vector with zero earlier coefficients and the prescribed coefficient. -/
theorem mem_leading_coeff_subspace_iff {i r : ℕ} hi {G} {c : Unit → h.W.M.W} :
    c ∈ (localAssociatedGradedSubspace h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold localAssociatedGradedSubspace
  rw [SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_monomial_tail_iff] at hx
    refine ⟨zeroPadCoefficientPrefix h i x, hx, fun j hj ↦ ?_, ?_⟩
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
  rw [SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SubspaceDegreeConstruction.action_reindexingPermutationMatrix]
    convert hx using 1
    aesop
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [SubspaceDegreeConstruction.action_reindexingPermutationMatrix]
    aesop

theorem mem_flat_iff {κ κ'} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.pullbackTensorValuation ((rightBlockInclusionMatrix κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_pullback]
  exact Iff.of_eq (congrArg (· ∈ S.1) (SubspaceDegreeConstruction.action_rightBlockInclusionMatrix (ι := κ) (R := L) x))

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

theorem fin_prefix_sum_equiv_inl {a r} (ha : a ≤ r) (i : Fin a) :
    finPrefixSumEquiv a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [finPrefixSumEquiv]

theorem fin_prefix_sum_equiv_inr {a r} (ha : a ≤ r) (k : Fin (r - a)) :
    finPrefixSumEquiv a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [finPrefixSumEquiv]

theorem fin_prefix_sum_equiv_symm_of_lt {a r} ha (j : Fin r) (hj : (j : ℕ) < a) :
    (finPrefixSumEquiv a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_prefix_sum_equiv_inl]

theorem monomial_tail_eq_reindex_pullback {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)).pullbackTensorValuation ((rightBlockInclusionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      monomialTailSubspace h a G := by
  refine SubspaceSystem.Sub.ext fun x ↦ ?_
  rw [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_monomial_tail_iff]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (finPrefixSumEquiv a r ha).symm) = zeroPadCoefficientPrefix h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (finPrefixSumEquiv a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_prefix_sum_equiv_inl, zeroPadCoefficientPrefix]
    rw [dif_neg (not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_prefix_sum_equiv_inr, zeroPadCoefficientPrefix]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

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
    rw [mem_leftProjectionSubspace_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [mem_reindexShuktaSubspace_iff] at hz
    refine ⟨_, hz, fun j hj ↦ ?_, ?_⟩
    · simp [Function.comp_apply, fin_prefix_sum_equiv_symm_of_lt ha j (by omega)]
      simp_all
    · simp [Function.comp_apply, fin_prefix_sum_equiv_symm_of_lt ha ⟨i, (by omega : i < r)⟩ hi]
      simp_all
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inl, ?_, fun j hj ↦ ?_, ?_⟩
    · rw [mem_leftProjectionSubspace_iff]
      refine ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inr, ?_⟩
      rw [mem_reindexShuktaSubspace_iff]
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
    rw [mem_monomial_tail_iff] at hf
    refine ⟨_, hf, fun t ht ↦ ?_, ?_⟩
    · unfold zeroPadCoefficientPrefix
      grind
    · unfold zeroPadCoefficientPrefix
      simp_all
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t ↦ g ⟨a + t, by omega⟩, ?_, fun t ht ↦ h0 _ (by simp_all), ?_⟩
    · rw [mem_monomial_tail_iff]
      convert hg using 1
      unfold zeroPadCoefficientPrefix
      grind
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
    (h.is_generated_restriction_image _ hS)) (Nat.cast_nonneg (α := ℝ) (Fintype.card h.D))
  have hdecomp := h.field_degree_block_cut_bound S hS
  have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' ha]
  dsimp only [S] at hdecomp
  rw [monomial_tail_eq_reindex_pullback, h.field_degree_reindex_eq _ _ hG, hcard] at hdecomp
  unfold CoefficientSubspaceCuts.prefixProjectionSubspace
  linarith

/-- The degree of a generated coefficient subspace is at most the sum of the leading coefficient subspace degrees plus a dimension-log error. -/
theorem field_degree_le_sum_leading_coeff {r} {G : h.W.M.Sub (Fin r)} (hG : h.W.IsGeneratedSubspace G) :
    h.normalizedLevelObjective G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.field_degree_nonpos_of_generated G hG
    · simp
      rw [leading_coeff_subspace_fin_one, h.field_degree_reindex_eq _ _ hG]
  · set a := (r + 1) / 2 with ha
    have hRoutedReadoutLiterals : a ≤ r := by omega
    have hFirstConstraint : a < r := by omega
    have hb : r - a ≤ a := by omega
    obtain ⟨hprefix, hDecompositionEq⟩ := field_degree_le_block_cut_add_error hRoutedReadoutLiterals hG
    have h1 := ih a hFirstConstraint hprefix
    have h2 := ih (r - a) (by omega) (G := monomialTailSubspace h a G) (SubspaceSystem.IsGeneratedSubspace.comap _ hG)
    have hsplit := Finset.sum_range_add (fun i ↦ h.normalizedLevelObjective (localAssociatedGradedSubspace h i G)) a (r - a)
    rw [Nat.add_sub_cancel' hRoutedReadoutLiterals] at hsplit
    rw [(Finset.sum_congr rfl fun i hi ↦ by rw [leading_coeff_subspace_left_projection hRoutedReadoutLiterals (Finset.mem_range.1 hi)])] at h1
    rw [(Finset.sum_congr rfl fun j hj ↦ by rw [leading_coeff_subspace_monomial_tail hRoutedReadoutLiterals (Finset.mem_range.1 hj)])] at h2
    have hCeilLogSizeComparison : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      simp_all
    have hTailCeilLogLePrefix : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := by gcongr
    have hL : 0 < Real.log 2 := by positivity
    have hRealSizeEqPrefixAddTail : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_cancel' hRoutedReadoutLiterals).symm
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      simp_all
    have hPointwiseFormula : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [hCeilLogSizeComparison]
      grind
    linarith

end CoefficientSubspaceCuts

open CoefficientSubspaceCuts in
/-- A uniform dimension-log error bounds the degree loss from splitting off leading coefficient subspaces and keeping the remaining monomial tail. -/
theorem exists_degree_prefix_tail_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.IsGeneratedSubspace G →
    h.normalizedLevelObjective G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) + h.normalizedLevelObjective (monomialTailSubspace h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  obtain ⟨hprefix, hDecompositionEq⟩ := field_degree_le_block_cut_add_error hq hG
  have h1 := field_degree_le_sum_leading_coeff hprefix
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [leading_coeff_subspace_left_projection hq (Finset.mem_range.1 hi)]] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCeilLogSizeComparison : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have hReindexedWeightCondition : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr hCeilLogSizeComparison hReindexedWeightCondition (Nat.cast_nonneg _)) hL.le
  have hPointwiseFormula : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

open Polynomial in
theorem monomial_tail_common_level_eq (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) n {e i} (hi : i ≤ e) :
    monomialTailSubspace h i (commonLevelSubspace E s n e) = commonLevelSubspace E s n (e - i) := by
  unfold monomialTailSubspace commonLevelSubspace
  rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix,
    RankedSubspaceSystem.matrix_comap_iInf]
  refine iInf_congr fun v ↦ ?_
  have hv : E.g v 0 1 ≠ 0 := by
    simpa [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm] using h₀.2 v
  let U (j : ℕ) := (E.z v).step (((n * (s v : ℤ) : ℤ) : ℝ) - j)
  have hU : Monotone U := fun r t hrt ↦ (E.z v).anti (by gcongr)
  have ht := twisted_frame_pullback_other_pow (g' := 1) (E.det v) hU (by simpa using hv) i (e - i) e (Nat.sub_add_cancel hi).symm
  simpa [PolynomialFiltrations.rowLinearPolynomial, nodeFrameSubspace,
    PolynomialFiltrations.PolynomialFamilyGeneration.chartTransformedFamily,
    PolynomialFiltrations.PolynomialFamilyGeneration.coordinateProductFamily, U] using ht

end LevelSubspaceEstimates
namespace LevelSubspaceEstimates
namespace RescaledNodeRadii
variable {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- A step of evaluation at zero is the image of the common level subspace for the rescaled node radii. -/
theorem zero_eval_step_eq_common_level_image (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) n
    (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (n * s v)) (j : ℕ) :
    (E.evaluationFiber (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1)) (commonLevelSubspace E s n (j + 1)) := by
  have rescaled_node_constraint_eq_level n hR e : (nodeFamilyWithRadii E (fun v ↦ n * s v) hR).divisorConstrainedLevel e = commonLevelSubspace E s n e := by
    simp only [PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel, commonLevelSubspace, nodeFrameSubspace, nodeFamilyWithRadii]
    push_cast
    rfl
  have key := IntegralNodeDegreeEstimates.output_step_eq_node_evaluation (nodeFamilyWithRadii E (fun v ↦ n * s v) hR) h₀ j
  rw [zero_evaluation_change_radii_eq E _ hR h₀, rescaled_node_constraint_eq_level] at key
  have hAggregateEquality : ((nodeFamilyWithRadii E (fun v ↦ n * s v) hR).totalWindowRadius : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum]
  simp_all

end RescaledNodeRadii
end LevelSubspaceEstimates

namespace AffineEvaluationDegrees
variable (h : NumberFieldLocalShuktaData L)

open Polynomial LevelSubspaceEstimates LevelSubspaceEstimates.CoefficientSubspaceCuts

/-- The degree at the evaluation point `(0, 1)` is bounded by the sum of the node degrees and a uniform logarithmic error. -/
theorem exists_zero_eval_degree_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) := by
  obtain ⟨c₂, hc₂, htop⟩ := FullNodeSubspaceDegrees.exists_full_node_subspace_degree_lower h
  refine ⟨c₂ + 4, fun {k} E h₀ ↦ ?_⟩
  have step_bound (e : ℕ) :
      h.normalizedLevelObjective (E.divisorConstrainedLevel (e + 1)) ≤ h.normalizedLevelObjective (E.divisorConstrainedLevel e) +
        h.normalizedLevelObjective ((E.divisorConstrainedLevel (e + 1)).map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + 1))) +
        ((e : ℝ) + 1) * Real.log 2 := by
    let G := E.divisorConstrainedLevel (e + 1)
    have ha : 1 ≤ e + 1 := by omega
    obtain ⟨hp, hcut⟩ := field_degree_le_block_cut_add_error ha (NodeCoefficientCuts.node_subspace_is_generated h E (e + 1))
    have hp' := h.field_degree_reindex_eq finOneEquiv _ hp
    rw [← leading_coeff_subspace_fin_one, leading_coeff_subspace_left_projection ha Nat.zero_lt_one] at hp'
    simp only [localAssociatedGradedSubspace, Nat.sub_zero, to_field_tensor_functional_zero, monomialTailSubspace] at hp'
    rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix,
      pow_zero, PolynomialFiltrations.GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one] at hp'
    have ht : monomialTailSubspace h 1 G = E.divisorConstrainedLevel e := by
      change G.pullbackTensorValuation (toF (polynomialMulMatrix (X ^ 1 : (𝓞 L)[X]) e (e + 1))) = _
      rw [ModifiedNodeEvaluation.NodeEvaluationEstimates.ShiftedNodeSubspaceDegrees.to_field_monomial_mul_matrix, pow_one]
      have hm : polynomialMulMatrix (X : L[X]) e (e + 1) = linearPolynomialMulMatrix (1 : L) 0 e := by
        rw [PolynomialFiltrations.linear_mul_matrix_eq_polynomial_mul]
        simp
      rw [hm]
      exact E.toDivisorFiltrationData.divisor_level_comap_off_divisor
        ⟨by simp, fun v ↦ by
          have := h₀.2 v
          grind [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm]⟩ e
    rw [ht, ← hp'] at hcut
    push_cast at hcut
    linarith
  set X : ℝ := Real.log (2 * E.H * (E.totalWindowRadius + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hl : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have hsum : h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.divisorConstrainedLevel (j + 1)).map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := ModifiedNodeEvaluation.modified_eval_degree_eq_step_sum h E h₀.1
    rw [PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes E.toDivisorFiltrationData h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [IntegralNodeDegreeEstimates.output_step_eq_node_evaluation E.toDivisorFiltrationData h₀ j]
  have h0 : h.normalizedLevelObjective (E.divisorConstrainedLevel 0) = 0 := by
    have : E.divisorConstrainedLevel 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.field_degree_top_eq_zero h.toExt
  have hPointwiseTermControl : ∀ j ∈ Finset.range (2 * E.totalWindowRadius),
      -h.normalizedLevelObjective ((E.divisorConstrainedLevel (j + 1)).map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1))) ≤
        (h.normalizedLevelObjective (E.divisorConstrainedLevel j) - h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1))) + 2 * (E.totalWindowRadius : ℝ) * X := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ 2 * E.totalWindowRadius := by exact_mod_cast Finset.mem_range.1 hj
    have hm : ((j : ℝ) + 1) * Real.log 2 ≤ 2 * (E.totalWindowRadius : ℝ) * X := by gcongr
    linarith [step_bound j]
  have hle := Finset.sum_le_sum hPointwiseTermControl
  rw [Finset.sum_add_distrib, (Finset.sum_range_sub' (fun j ↦ h.normalizedLevelObjective (E.divisorConstrainedLevel j)) _), Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  grind

end AffineEvaluationDegrees
end
namespace LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta MetricCone DigitFiltrations

theorem node_frame_pullback_node_factor_eq {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) v a e :
    SubspaceSystem.Sub.pullbackTensorValuation (linearPolynomialMulMatrix (E.g v 0 0) (E.g v 0 1) e) (nodeFrameSubspace E v (a + 1) (e + 1)) = nodeFrameSubspace E v a e := by
  have hstep : (fun j : ℕ ↦ (E.z v).step (((a + 1 : ℤ) : ℝ) - ↑(j + 1))) =
      fun j : ℕ ↦ (E.z v).step ((a : ℝ) - j) := by
    funext j
    congr 1
    push_cast
    ring
  have hm := twisted_frame_pullback_node_linear (E.det v) (fun j : ℕ ↦ (E.z v).step (((a + 1 : ℤ) : ℝ) - j)) e
  rw [hstep] at hm
  exact hm

theorem node_frame_map_linear_le {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) v a e α β :
    SubspaceSystem.Sub.map (linearPolynomialMulMatrix α β e) (nodeFrameSubspace E v a e) ≤ nodeFrameSubspace E v a (e + 1) := by
  have hg := E.det v
  rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback]
  show SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (filtrationFrameSubspace (E.z v) a e) ≤
    SubspaceSystem.Sub.pullbackTensorValuation _ (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) (e + 1)) (filtrationFrameSubspace (E.z v) a (e + 1)))
  rw [pullback_linear_map_symm_power hg]
  exact subspace_map_mono _ (frame_le_pullback_linear_mul _ _ _ _ _)

open PolynomialFiltrations PolynomialFamilyGeneration

open Polynomial in
/-- Multiplies the first-row linear polynomials of the nodes with the specified level multiplicities. -/
def levelTransitionPolynomial {L} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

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
      nodeFrameSubspace E v a e' = chartTransformedFamily (E.g v) (fun j : ℕ ↦ (E.z v).step ((a : ℝ) - (j : ℝ))) e' := by aesop
  rw [transportSlotNode, transportSlotNode]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ ↦ (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    gcongr
  have hProductEstimate : levelTransitionPolynomial E s =
      rowLinearPolynomial (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, rowLinearPolynomial (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w ↦ rowLinearPolynomial (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, rowLinearPolynomial (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w ↦ rowLinearPolynomial (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (rowLinearPolynomial (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _
    omega
  rw [hProductEstimate, ← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hp (e + ∑ w, s w), ← subspace_pullback_pullback_eq_mul,
    twisted_frame_pullback_node_pow (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    twisted_frame_pullback_other_prod_pow (E.det v) (fun i j hij ↦ hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) (by
    intro w hw
    exact sub_ne_zero.mpr (E.pairwise_distinct_directions (Ne.symm (Finset.ne_of_mem_erase hw)))) e _ rfl]
  push_cast
  ring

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
    e (∑ v, s v) ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _))
  have hc : S.pullbackTensorValuation (polynomialMulMatrix (∏ v, rowLinearPolynomial (E.g v) 0 ^ s v) e m) =
      commonLevelSubspace E s n e := common_level_pullback_factor_prod_eq E s n e
  rw [GradedMatrixCalculus.rank_eq_kernel_part_add_image_rank ht hj S, hc, add_comm]
  gcongr
  let U (v : Fin k) (j : ℕ) := (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ))
  have hle : S.map (GradedMatrixCalculus.simultaneousJetMatrix E.g s m) ≤
      GradedMatrixCalculus.jetBlockProduct s (fun v ↦ coordinateProductFamily (U v) (s v)) := by
    apply GradedMatrixCalculus.matrix_map_le_block_product
    intro v
    refine (subspace_map_mono _ (iInf_le _ v)).trans ?_
    change ((coordinateProductFamily (U v) m).map (homogeneousSubstitutionMatrix (E.g v) m)).map
      (jetExtractionMatrix (E.g v) (s v) m) ≤ _
    rw [subspace_map_map_eq_mul, jetExtractionMatrix, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((homogeneous_substitution_det_ne_zero (E.det v) _).isUnit), Matrix.mul_one]
    exact trunc_map_coordinate_product_family_le (fun i j hij ↦ (E.z v).anti (by gcongr)) _ _
  refine (RankedSubspaceSystem.subspace_rank_mono hle).trans_eq ?_
  rw [GradedMatrixCalculus.rank_jet_block_product]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coordinateProductFamily, rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i ↦ subspaceRank (U v i))]
  simp [U]

end LevelSubspaceEstimates.LevelTransitionMatrices
namespace LevelSubspaceEstimates.LevelTransitionMatrices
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
  have polynomial_coeff_vector_one : polynomialCoeffVector 1 (1 : L[X]) y = fun _ ↦ y := by
    funext r
    fin_cases r
    simp [polynomialCoeffVector]
  rw [polynomial_coeff_vector_one, nodeFrameSubspace, symm_power_matrix_one_eq_one, SubspaceSystem.Sub.subspace_map_one, PolynomialFiltrations.mem_coordinate_product_iff]
  simp_all

theorem coeff_vector_mul_linear_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (p : L × L) :
    polynomialCoeffVector (e + 1) (pairLinearPolynomial p * Q) y ∈ (nodeFrameSubspace E w b (e + 1)).1 := by
  rw [coeff_vector_mul_linear_eq_action p hQ]
  exact SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (node_frame_map_linear_le E w b e p.1 p.2) (SubspaceSystem.Sub.mem_subspace_map.2 ⟨_, hx, rfl⟩)

theorem coeff_vector_mul_node_factor_mem_succ {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) :
    polynomialCoeffVector (e + 1) (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) * Q) y ∈ (nodeFrameSubspace E w (b + 1) (e + 1)).1 := by
  rw [coeff_vector_mul_linear_eq_action _ hQ]
  rw [← node_frame_pullback_node_factor_eq E w b e] at hx
  simp_all

private theorem coeff_vector_mul_pow_mem_frame (p : L × L) (d : ℤ) {y : h.W.M.W}
    (step : ∀ {e : ℕ} {Q : L[X]} {b : ℤ}, Q.natDegree < e →
      polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1 →
      polynomialCoeffVector (e + 1) (pairLinearPolynomial p * Q) y ∈ (nodeFrameSubspace E w (b + d) (e + 1)).1)
    {e : ℕ} {Q : L[X]} {b : ℤ} (hQ : Q.natDegree < e)
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (j : ℕ) :
    polynomialCoeffVector (e + j) (pairLinearPolynomial p ^ j * Q) y ∈ (nodeFrameSubspace E w (b + j * d) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact step ((natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_pow_le p j) le_rfl)).trans_lt (by omega)) ih

theorem coeff_vector_mul_linear_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (p : L × L) j :
    polynomialCoeffVector (e + j) (pairLinearPolynomial p ^ j * Q) y ∈ (nodeFrameSubspace E w b (e + j)).1 := by
  simpa using coeff_vector_mul_pow_mem_frame E w p 0
    (fun hQ hx ↦ by simpa using coeff_vector_mul_linear_mem_frame E w hQ hx p) hQ hx j

/-- A power of the node factor raises both the node frame level and the coefficient dimension by its exponent. -/
theorem coeff_vector_mul_node_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (j : ℕ) :
    polynomialCoeffVector (e + j) (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (nodeFrameSubspace E w (b + j) (e + j)).1 := by
  simpa using coeff_vector_mul_pow_mem_frame E w (E.g w 0 0, E.g w 0 1) 1 (fun hQ hx ↦ coeff_vector_mul_node_factor_mem_succ E w hQ hx) hQ hx j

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
      generated_subspace_action h.W.M.W (PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (fun j ↦ x (Sum.inl j)) +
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

theorem transition_mul_vec_eq_combination_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → L) r :
    (levelTransitionMatrix E s e).mulVec c r = (transitionCombinationPolynomial E c).coeff r := by
  have h1 : ∀ j : Fin e, levelTransitionPolynomial E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (levelTransitionPolynomial E s * X ^ (j : ℕ)) := by grind
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, levelTransitionMatrix, Sum.elim_inl, Sum.elim_inr, transitionCombinationPolynomial, Finset.mul_sum, coeff_add, finsetSum_coeff, coeff_C_mul]
  grind

/-- Reflection reverses the initial coefficient polynomial and exchanges the two entries of every node factor. -/
theorem reflect_transition_combination_eq (he : 2 * ∑ v, s v + 1 ≤ e) c :
    reflect (e + ∑ v, s v - 1) (transitionCombinationPolynomial E c) =
      (∏ v, pairLinearPolynomial ((nodeRowPair E v 0).2, (nodeRowPair E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * transitionBasisPolynomial s e (fun v a ↦ ((nodeRowPair E v a).2, (nodeRowPair E v a).1)) p := by
  unfold transitionCombinationPolynomial
  rw [reflect_add]
  congr 1
  · rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, transition_poly_eq_prod_row_factors,
      reflect_mul _ _ (nat_degree_pair_linear_prod_pow_le _ _ _) (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)), reflect_pair_linear_prod_pow]
  · ext i
    simp only [coeff_reflect, finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← coeff_reflect, reflect_C_mul, reflect_transition_basis_polynomial he]

theorem node_first_row_const_ne_zero (h₀ : E.IsOffDivisor (0, 1)) v : E.g v 0 1 ≠ 0 := by
  simpa [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm] using (h₀.2 v)

/-- The transition matrix has trivial scalar kernel under the off-node and size conditions. -/
theorem transition_matrix_mul_vec_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c} (hc : (levelTransitionMatrix E s e).mulVec c = 0) : c = 0 := by
  have transition_combination_nat_degree_le : (transitionCombinationPolynomial E c).natDegree ≤ e + ∑ v, s v - 1 := by
    unfold transitionCombinationPolynomial
    refine natDegree_add_le_of_degree_le ?_ ?_
    · have h1 := nat_degree_pair_linear_prod_pow_le Finset.univ (fun v ↦ nodeRowPair E v 0) s
      have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      rw [transition_poly_eq_prod_row_factors]
      exact natDegree_mul_le.trans (by omega)
    · exact natDegree_sum_le_of_forall_le _ _ fun p _ ↦ (natDegree_C_mul_le _ _).trans (transition_basis_poly_nat_degree_le he _ p)
  have transition_polynomial_eq_zero_imp {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : transitionCombinationPolynomial E c = 0) : c = 0 := by
    have hrel := reflect_transition_combination_eq E he c
    rw [hc, reflect_zero] at hrel
    have hd := interpolation_coeff_eq_zero_of_relation (fun v ↦ ((nodeRowPair E v 0).2, (nodeRowPair E v 0).1))
      (fun v ↦ ((nodeRowPair E v 1).2, (nodeRowPair E v 1).1)) s (transitionNodeExponent s e) (fun v ↦ node_first_row_const_ne_zero E h₀ v)
      (fun v ↦ pair_linear_is_coprime_of_cross_ne fun h ↦ E.det v (by
        simp [nodeRowPair] at h
        rw [Matrix.det_fin_two]
        simp_all))
      (fun v u hvu ↦ pair_linear_is_coprime_of_cross_ne fun h ↦ E.pairwise_distinct_directions hvu (by
        simp [nodeRowPair] at h
        simp_all))
      _ (fun p ↦ c (Sum.inr p)) hrel.symm
    have hr := fun p ↦ congrFun hd p
    have hπ : levelTransitionPolynomial E s ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ fun h0 ↦ node_first_row_const_ne_zero E h₀ v ?_
      have := congrArg (coeff · 0) h0
      simpa [pairLinearPolynomial, nodeRowPair] using this
    have hx0 := (mul_eq_zero.1 (by
      simpa [transitionCombinationPolynomial, hr] using hc)).resolve_left hπ
    funext i
    rcases i with j | p
    · have := congrArg (coeff · (j : ℕ)) hx0
      simpa [Fin.val_inj] using this
    bound
  apply transition_polynomial_eq_zero_imp
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [transition_mul_vec_eq_combination_coeff] at this
    simp_all
  · exact coeff_eq_zero_of_natDegree_lt (by have := transition_combination_nat_degree_le
                                            omega)

/-- The transition matrix action on coefficient vectors has trivial kernel under the off-node and size conditions. -/
theorem transition_matrix_action_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x} (hx : generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x = 0) : x = 0 := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' (levelTransitionMatrix E s e)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c hc ↦ transition_matrix_mul_vec_eq_zero_imp E h₀ he (by simp_all))
  have hst : LinearMap.toMatrix' g * levelTransitionMatrix E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (levelTransitionMatrix E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = generated_subspace_action h.W.M.W (LinearMap.toMatrix' g * levelTransitionMatrix E s e) x := by simp_all
    _ = generated_subspace_action h.W.M.W (LinearMap.toMatrix' g) (generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x) := generated_subspace_action_mul _ _ _
    _ = 0 := by simp_all

end transitionMatrixInjectivity

end LevelSubspaceEstimates.LevelTransitionMatrices
end
end ShuktaAnalysis.Field
end
end
end
