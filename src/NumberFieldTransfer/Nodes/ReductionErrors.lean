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

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
open Shukta MetricCone CompleteCAT0Space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace EvaluationLogBounds

/-- Bounds the logarithmic level term by the radius times the logarithmic node height and gives a lower bound on the latter. -/
theorem level_log_le_radius_height_log {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLeMajorant : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hTwiceLogExpansion : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have log_node_abs_le_sq : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hTwiceLogExpansion]; exact Real.log_le_log (by positivity) hsq
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) log_node_abs_le_sq hLogArgumentGeOne (by positivity)

theorem dimension_error_le_log_bound {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hPositiveLimitOrScale : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hGeodesicComparison : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hGeodesicComparison hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPositiveLimitOrScale hn2) hGeodesicComparison
  have hErrorMultiplierGeTwo : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hErrorMultiplierGeTwo (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have val_table_size_le_pow : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have two_mul_denom_lt_pow : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hScaleLogProductNonneg : 0 ≤ n * l := mul_nonneg (by linarith) hPositiveLimitOrScale
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end EvaluationLogBounds

/-- The negative degree of the evaluation image of a saturated node subspace is bounded by its original negative degree plus a uniform height-dependent error. -/
theorem exists_eval_image_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
      -h.normalizedLevelObjective ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤ -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) + nodeStepDegreeBound h c E Hp := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hDenominatorCondition : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hUniformConstantNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  refine ⟨2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 hSecondLevelBound => ?_⟩
  have hw : h.W.IsGeneratedSubspace (E.divisorGeneratedFamily e e) := (E.toDivisorFiltrationData.divisor_families_are_generated (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := PolynomialFiltrations.homogeneousEvaluationMatrix p e
  have htF : (toF t : Matrix Unit (Fin e) L) = PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, PolynomialFiltrations.homogeneousEvaluationMatrix]
  have hPointHeightCastGeOne : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have hHouseEstimate : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, PolynomialFiltrations.homogeneousEvaluationMatrix]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have hRestrictedEntryBound := hreg t _ hHouseEstimate
  have hPositiveNormOrScale : 0 < fieldConstant * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le (E.divisorGeneratedFamily e e) hw t hPositiveNormOrScale hRestrictedEntryBound
  rw [htF] at statusFlagWeight
  have hk : h.W.IsGeneratedSubspace (E.divisorGeneratedFamily e e ⊓ (⊥ : h.W.M.Sub Unit).pullbackTensorValuation (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) :=
    SubspaceSystem.IsGeneratedSubspace.inf hw (SubspaceSystem.IsGeneratedSubspace.comap _ (SubspaceSystem.IsGeneratedSubspace.bot _))
  have hK := h.toExt.field_degree_nonpos_of_generated _ hk
  have hτ : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) (E.divisorGeneratedFamily e e)) / Fintype.card h.D :=
    div_nonneg (SubspaceDegreeConstruction.defect_nonneg_of_generated _ (h.is_generated_restriction_image _ hw)) (Nat.cast_nonneg _)
  have hlg : RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
      _ = 1 := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp
  have hLogPowerProductExpansion : Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) = Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogEvaluationEntryBoundNonneg : 0 ≤ Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogPowerProductExpansion]; have := Real.log_nonneg hPointHeightCastGeOne; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at statusFlagWeight
  push_cast at statusFlagWeight
  have hZeroCondition : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hEnumerationBound : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast hSecondLevelBound
  have hLevelAtLeastOneReal : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hLevelLogTermBound⟩ := EvaluationLogBounds.level_log_le_radius_height_log hEnumerationBound hLevelAtLeastOneReal hZeroCondition hSizeComparedToOne
  have hLogarithmicErrorBound : mulLogTwiceNat (e + 1) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))) := by
    unfold mulLogTwiceNat; push_cast; exact hLevelLogTermBound
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogPointHeightNonneg : 0 ≤ Real.log Hp := Real.log_nonneg hPointHeightCastGeOne
  have hPointLogTermLeRadiusBound : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogPointHeightNonneg
  have hImageRankEstimate : RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) *
      Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogEvaluationEntryBoundNonneg
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hDenominatorCondition
  have hCombinedLogBound : Real.log fieldConstant + 2 * ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)))) +
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      nodeStepDegreeBound h (2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [node_step_bound_eq_mul_base]
    unfold nodeHeightDegreeBase
    exact EvaluationLogBounds.dimension_error_le_log_bound (by linarith) hℓ (sum_node_degrees_nonneg h E) hUniformConstantNonneg hDenominatorCondition hLogPointHeightNonneg
  linarith [hLogPowerProductExpansion]

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace EvaluationRankLossBounds

theorem map_node_evaluation_matrix {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (PolynomialFiltrations.homogeneousEvaluationMatrix x e).map φ = PolynomialFiltrations.homogeneousEvaluationMatrix (φ x.1, φ x.2) e := by
  ext i j
  simp [PolynomialFiltrations.homogeneousEvaluationMatrix, map_mul, map_pow]

/-- The rank lost by a matrix image after reduction is bounded by the local matrix defect. -/
theorem eval_rank_loss_le_local_matrix_defect (q : LiftedFiltration L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.IsGeneratedSubspace X)
    (t : Matrix κ' κ (𝓞 L)) :
    RankedSubspaceSystem.subspaceRank (X.map (toF t)) - RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal := by
  have hle := (h.res q).reduction_map_le_and_defect_le t X
  have hc := (h.res q).reduction_rel_le_local_matrix_defect t X
  have hE : h.A.matrixDefectLogSumENNReal (restrictScalarsMatrix h.ω t) (h.e κ X) ≠ ∞ := ArithmeticShukta.matrix_defect_lt_top_of_generated _ (h.is_generated_restriction_image _ hX)
  have hSideCondition : (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞ := by
    have h1 := h.sum_local_defects_le_rational_defect q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (ArithmeticShukta.localMatrixDefect_ne_top_of_logSum (ℓ := q.1.P) hE) h1
  rw [← (h.res q).reduction_preserves_rank (X.map (toF t))]
  have heq : RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [RankedSubspaceSystem.rel_toReal_eq_lattice_rel, ContinuousValuedLattice.rel, inf_eq_right.2 hle, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
  rw [heq]
  exact ENNReal.toReal_mono hSideCondition hc

/-- Bounds the weighted sum of local matrix defects by the ambient logarithmic defect normalized by the field degree. -/
theorem sum_weighted_matrix_defects_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.IsGeneratedSubspace X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (LiftedFiltration L)) :
    ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal * h.normalizedPrimeLogWeight q ≤
      h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.matrixDefectLogSumENNReal (restrictScalarsMatrix h.ω t) (h.e κ X) ≠ ∞ := ArithmeticShukta.matrix_defect_lt_top_of_generated _ (h.is_generated_restriction_image _ hX)
  have hFiberCardOrComparison : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal ≤
      h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.sum_local_defects_le_rational_defect P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have hSideCondition : h.A.localMatrixDefectENNReal P (restrictScalarsMatrix h.ω t) (h.e κ X) ≠ ∞ := ArithmeticShukta.localMatrixDefect_ne_top_of_logSum (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.unitPaddedProduct q).matrixDefectLogSum t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top hSideCondition (le_trans (Finset.single_le_sum (f := fun q => (h.unitPaddedProduct q).matrixDefectLogSum t X)
        (fun _ _ => bot_le) hq) h1)
    rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hSideCondition h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hPointwiseTermControl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.localMatrixDefectReal ℓ (restrictScalarsMatrix h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal * h.normalizedPrimeLogWeight q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal * h.normalizedPrimeLogWeight q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.unitPaddedProduct q).matrixDefectLogSum t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.normalizedPrimeLogWeight, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact hFiberCardOrComparison P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (ArithmeticShukta.summable_log_mul_localMatrixDefect hE).sum_le_tsum _ (fun ℓ _ => hPointwiseTermControl ℓ)

theorem level_log_le_radius_height_log {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLogTwoLeMajorant : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hTwiceLogExpansion : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have log_node_abs_le_sq : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hTwiceLogExpansion]; exact Real.log_le_log (by positivity) hsq
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) log_node_abs_le_sq hLogArgumentGeOne (by positivity)

theorem dimension_error_le_log_bound {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hPositiveLimitOrScale : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hGeodesicComparison : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hGeodesicComparison hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPositiveLimitOrScale hn2) hGeodesicComparison
  have hErrorMultiplierGeTwo : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hErrorMultiplierGeTwo (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have val_table_size_le_pow : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have two_mul_denom_lt_pow : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hScaleLogProductNonneg : 0 ≤ n * l := mul_nonneg (by linarith) hPositiveLimitOrScale
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end EvaluationRankLossBounds

namespace EvaluationRankLossBounds

/-- The negative degree of a saturated node subspace is controlled by a uniform node step majorant. -/
theorem exists_saturated_degree_step_majorant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius → -h.normalizedLevelObjective (E.divisorGeneratedFamily e e) ≤ nodeStepDegreeBound h c E Hp := by
  obtain ⟨c1, hc1, hNodeSubspaceDegreeComparison⟩ := exists_saturated_node_degree_bound h
  obtain ⟨c2, hSecondaryRatePos, hSpanningFamily⟩ := exists_shifted_node_degree_bound h
  obtain ⟨hTransportedIdentity, hc3, hDegreeEstimateAtLevel⟩ := exists_node_pullback_degree_bound h
  refine ⟨c1 + c2 + 2 * max 1 hTransportedIdentity, by linarith [le_max_left (1 : ℝ) hTransportedIdentity],
    fun {k} E Hp hHp e he1 hSecondLevelBound => ?_⟩
  have a1 := hNodeSubspaceDegreeComparison E e he1 hSecondLevelBound
  have a2 := hSpanningFamily E e he1 hSecondLevelBound
  have a3 := hDegreeEstimateAtLevel E e he1 hSecondLevelBound
  have hR : (0 : ℝ) ≤ 2 * (E.totalWindowRadius : ℝ) + 1 := by positivity
  have hPairingSelfFormula : (2 * (E.totalWindowRadius : ℝ) + 1) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) ≤ (2 * (E.totalWindowRadius : ℝ) + 1) * nodePullbackDegreeBound h hTransportedIdentity E :=
    mul_le_mul_of_nonneg_left a3 hR
  have hBoxComparisonBound := pullback_bound_mul_le_node_step_bound h (c := hTransportedIdentity) E hHp
  have val_table_size_le_pow := node_step_bound_one_le h hc1 E hHp
  have two_mul_denom_lt_pow := node_step_bound_one_le h hSecondaryRatePos E hHp
  rw [← node_step_bound_add, ← node_step_bound_add]
  linarith

end EvaluationRankLossBounds

/-- A uniform node height majorant bounds finite weighted sums of the rank lost by evaluation under reduction. -/
theorem exists_weighted_eval_rank_loss_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius → ∀ s : Finset (LiftedFiltration L),
      ∑ q ∈ s, (RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
        RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))) * h.normalizedPrimeLogWeight q ≤
        nodeStepDegreeBound h c E Hp := by
  obtain ⟨fieldConstant, data_const_le_T, hreg⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  obtain ⟨fourCycleCellLabels, hProfileCoeffUpperBound, hneg⟩ := EvaluationRankLossBounds.exists_saturated_degree_step_majorant h
  have hDenominatorCondition : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hUniformConstantNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  refine ⟨2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10 + fourCycleCellLabels, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 hSecondLevelBound s => ?_⟩
  have hw : h.W.IsGeneratedSubspace (E.divisorGeneratedFamily e e) := (E.toDivisorFiltrationData.divisor_families_are_generated (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := PolynomialFiltrations.homogeneousEvaluationMatrix p e
  have htF : (toF t : Matrix Unit (Fin e) L) = PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, PolynomialFiltrations.homogeneousEvaluationMatrix]
  have hcol : ∑ q ∈ s, (RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
        RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))) * h.normalizedPrimeLogWeight q ≤
      h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e (Fin e) (E.divisorGeneratedFamily e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (EvaluationRankLossBounds.sum_weighted_matrix_defects_le h (E.divisorGeneratedFamily e e) hw t s)
    have hwt : 0 ≤ h.normalizedPrimeLogWeight q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hEvaluationMatrixReduction : t.map q.1.ι = PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e := EvaluationRankLossBounds.map_node_evaluation_matrix _ p e
    have hq := EvaluationRankLossBounds.eval_rank_loss_le_local_matrix_defect h q (E.divisorGeneratedFamily e e) hw t
    rw [htF, hEvaluationMatrixReduction] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have hPointHeightCastGeOne : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have hHouseEstimate : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, PolynomialFiltrations.homogeneousEvaluationMatrix]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have hRestrictedEntryBound := hreg t _ hHouseEstimate
  have hPositiveNormOrScale : 0 < fieldConstant * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le (E.divisorGeneratedFamily e e) hw t hPositiveNormOrScale hRestrictedEntryBound
  rw [htF] at statusFlagWeight
  have hk : h.W.IsGeneratedSubspace (E.divisorGeneratedFamily e e ⊓ (⊥ : h.W.M.Sub Unit).pullbackTensorValuation (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) :=
    SubspaceSystem.IsGeneratedSubspace.inf hw (SubspaceSystem.IsGeneratedSubspace.comap _ (SubspaceSystem.IsGeneratedSubspace.bot _))
  have hK := h.toExt.field_degree_nonpos_of_generated _ hk
  have hI := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
      _ = 1 := by rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]; simp
  have hLogPowerProductExpansion : Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) = Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogEvaluationEntryBoundNonneg : 0 ≤ Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogPowerProductExpansion]; have := Real.log_nonneg hPointHeightCastGeOne; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at statusFlagWeight
  push_cast at statusFlagWeight
  have hZeroCondition : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hSizeComparedToOne : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hEnumerationBound : (e : ℝ) ≤ 2 * E.totalWindowRadius := by exact_mod_cast hSecondLevelBound
  have hLevelAtLeastOneReal : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hLevelLogTermBound⟩ := EvaluationRankLossBounds.level_log_le_radius_height_log hEnumerationBound hLevelAtLeastOneReal hZeroCondition hSizeComparedToOne
  have hLogarithmicErrorBound : mulLogTwiceNat (e + 1) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))) := by
    unfold mulLogTwiceNat; push_cast; exact hLevelLogTermBound
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogPointHeightNonneg : 0 ≤ Real.log Hp := Real.log_nonneg hPointHeightCastGeOne
  have hPointLogTermLeRadiusBound : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogPointHeightNonneg
  have hImageRankEstimate : RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) *
      Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (fieldConstant * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogEvaluationEntryBoundNonneg
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hDenominatorCondition
  have hCombinedLogBound : Real.log fieldConstant + 2 * ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.totalWindowRadius : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)))) +
      4 * ((E.totalWindowRadius : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      nodeStepDegreeBound h (2 * Real.log fieldConstant + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [node_step_bound_eq_mul_base]
    unfold nodeHeightDegreeBase
    exact EvaluationRankLossBounds.dimension_error_le_log_bound (by linarith) hℓ (sum_node_degrees_nonneg h E) hUniformConstantNonneg hDenominatorCondition hLogPointHeightNonneg
  have hX := hneg E Hp hHp e he1 hSecondLevelBound
  rw [← node_step_bound_add]
  linarith [hLogPowerProductExpansion]

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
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

namespace GenericEvaluationReduction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem map_evaluation_matrix_pair {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (PolynomialFiltrations.homogeneousEvaluationMatrix x e).map φ = PolynomialFiltrations.homogeneousEvaluationMatrix (φ x.1, φ x.2) e := by
  ext i j
  simp [PolynomialFiltrations.homogeneousEvaluationMatrix, map_mul, map_pow]

theorem rank_matrixSpan_mono_le {K : Type} [CommRing K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    RankedSubspaceSystem.subspaceRank (B.map t) - RankedSubspaceSystem.subspaceRank (A.map t) ≤ RankedSubspaceSystem.subspaceRank B - RankedSubspaceSystem.subspaceRank A := by
  have hA := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel t A
  have hB := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel t B
  have hK : RankedSubspaceSystem.subspaceRank (A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) ≤ RankedSubspaceSystem.subspaceRank (B ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) :=
    RankedSubspaceSystem.strictMono_subspace_rank.monotone (inf_le_inf_right _ hAB)
  linarith

theorem good_parameter_of_reduced_good {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k)
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsOffDivisor (p.1.ι q.1, p.1.ι q.2)) :
    E.IsOffDivisor ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, statusFlagWeight⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v hComponentIdentity => statusFlagWeight v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have hNormalizationStep : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [hNormalizationStep, h2']
  · have hc : (((E.integralNodeMatrices v 0 0 * q.1 + E.integralNodeMatrices v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := hComponentIdentity
      simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.integralNodeMatrices v 0 0 * q.1 + E.integralNodeMatrices v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem shift_sq_mul_rel_le_dist_sq {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k)
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    ContinuousValuedLattice.rel ((E'.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) n))) ≤
      RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel n) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel n) := by
  have hConstructionWitness : (h.res p).red (IntegralNodeDegreeEstimates.lam E.z E.R) = IntegralNodeDegreeEstimates.lam E'.z E.R := by
    simp only [IntegralNodeDegreeEstimates.lam, SubspaceReduction.red_box_subspace_eq]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]
  have hΓ := node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices (fun v => E.cast v) E.one n
  have hBranchBudgetLe := node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hE.1 E.one n
  rw [hE.2.2] at hBranchBudgetLe
  have hReductionComparison : (h.res p).red (E.divisorConstrainedLevel n) ≤ E'.divisorConstrainedLevel n := by
    rw [hΓ, hBranchBudgetLe, ← hConstructionWitness]
    exact SubspaceReduction.red_inf_comap_le (h.res p) _ _
  have hEventuallyLocal : toF (PolynomialFiltrations.homogeneousEvaluationMatrix q n) = PolynomialFiltrations.homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) n := map_evaluation_matrix_pair _ q n
  have hEvaluationMatrixMap : (PolynomialFiltrations.homogeneousEvaluationMatrix q n).map p.1.ι = PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n := map_evaluation_matrix_pair _ q n
  have hJX : ((h.res p).red (E.divisorConstrainedLevel n)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) n)) := by
    rw [← hEventuallyLocal, ← hEvaluationMatrixMap]
    exact (h.res p).reduction_map_le_and_defect_le _ _
  have hJY : ((h.res p).red (E.divisorConstrainedLevel n)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n) := SubspaceSystem.Sub.subspace_map_mono _ hReductionComparison
  have hlen := rank_matrixSpan_mono_le (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n) hReductionComparison
  rw [(h.res p).reduction_preserves_rank] at hlen
  have hmono := RankedSubspaceSystem.strictMono_subspace_rank.monotone (le_inf hJY hJX)
  simp only [ContinuousValuedLattice.rel, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
  linarith

/-- The squared reduction discrepancy at a generic evaluation point is bounded by the total constraint rank gain times four times the radius. -/
theorem generic_eval_red_dist_sq_le_rank_gain {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k)
    (hE : E.IsNodeFamilyReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsOffDivisor (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.totalWindowRadius * ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) := by
  have hoff := good_parameter_of_reduced_good h E p E' hE q hq
  have hAggregateEquality : E'.totalWindowRadius = E.totalWindowRadius := by
    unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius
    rw [hE.2.2]
  have hidx : ∀ a, E'.signedRelRank a = E.signedRelRank a := fun a => by
    unfold PolynomialFiltrations.DivisorFiltrationData.signedRelRank
    rw [hAggregateEquality]
  have hXs : ∀ a, (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.divisorConstrainedLevel (E.signedRelRank a)).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) (E.signedRelRank a))) := fun a => by
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]
    rw [E.divisor_evaluation_filtration_step hoff a]
  have hTargetCompatibility : ∀ a, (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.divisorConstrainedLevel (E.signedRelRank a)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) (E.signedRelRank a)) := fun a => by
    rw [E'.divisor_evaluation_filtration_step hq a, hidx a]
  have hEvaluationSupportWindow : ValuedFiltration.HasPrimeSupportInClosedInterval (E.evaluationFiber ((q.1 : L), (q.2 : L))) E.totalWindowRadius := by
    rw [← E.generated_fiber_eq_of_avoids_nodes hoff]
    exact PolynomialFiltrations.integral_filtration_has_support (E.convolution_fiber_has_integral_cutoff hoff.1)
  have hWY : ValuedFiltration.HasPrimeSupportInClosedInterval (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)) E.totalWindowRadius := by
    rw [← hAggregateEquality, ← E'.generated_fiber_eq_of_avoids_nodes hq]
    exact PolynomialFiltrations.integral_filtration_has_support (E'.convolution_fiber_has_integral_cutoff hq.1)
  have hReducedEvaluationStep : ∀ a, (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.evaluationFiber ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]
  have hReducedEvaluationSupport : ValuedFiltration.HasPrimeSupportInClosedInterval (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) E.totalWindowRadius := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [hReducedEvaluationStep, hEvaluationSupportWindow.low a ha, SubspaceReduction.reduction_top_eq_top2]
    · rw [hReducedEvaluationStep, hEvaluationSupportWindow.high a ha, SubspaceReduction.reduction_bot_eq_bot]
  have hIntegratedFormula : (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)).slopeMoment = (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))).slopeMoment := by
    rw [← E'.generated_fiber_eq_of_avoids_nodes hq, E'.generated_fiber_mean_eq_sum hq.1]
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.slope_moment_map_valuation_preserving]
    rw [← E.generated_fiber_eq_of_avoids_nodes hoff, E.generated_fiber_mean_eq_sum hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.slope_moment_map_valuation_preserving]
  set G : ℕ → ℝ := fun n => ContinuousValuedLattice.rel ((E'.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.divisorConstrainedLevel n).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((q.1 : L), (q.2 : L)) n))) with hIntegrandDef
  have hG : ∀ a, ContinuousValuedLattice.rel ((E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))).step a) = G (E.signedRelRank a) := fun a => by
    rw [hXs, hTargetCompatibility]
  have hint : ∫ a, ContinuousValuedLattice.rel ((E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, G (E.signedRelRank ((i : ℝ) * 1)) := by
    rw [integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold PolynomialFiltrations.DivisorFiltrationData.signedRelRank
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.totalWindowRadius : ℝ) := by linarith
      rw [hWY.low a ha', hReducedEvaluationSupport.low a ha']
      simp [ContinuousValuedLattice.rel]
    · intro a ha
      have ha' : a > (E.totalWindowRadius : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [ContinuousValuedLattice.rel]
  have hSignedRankAtInteger : ∀ i : ℤ, E.signedRelRank ((i : ℝ) * 1) = ((E.totalWindowRadius : ℤ) - i + 1).toNat := fun i => by
    unfold PolynomialFiltrations.DivisorFiltrationData.signedRelRank
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, G (E.signedRelRank ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, G (E.signedRelRank ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel ((E.totalWindowRadius : ℤ) - i + 1).toNat) -
            RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel ((E.totalWindowRadius : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hSignedRankAtInteger]
          exact shift_sq_mul_rel_le_dist_sq h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) := by
          refine Finset.sum_nbij' (fun i => ((E.totalWindowRadius : ℤ) - i + 1).toNat) (fun e => (E.totalWindowRadius : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have hRadiusCastNonneg : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2)) (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.totalWindowRadius * ∫ x, |x.1 - x.2| ∂ValuedFiltration.jointSlopeMeasure (E'.evaluationFiber (p.1.ι q.1, p.1.ι q.2))
          (h.reduceFiltration p (E.evaluationFiber ((q.1 : L), (q.2 : L)))) := (ValuedFiltration.dist_sq_and_norm_sq_sub_le_of_bounded hWY hReducedEvaluationSupport).1
    _ = 2 * E.totalWindowRadius * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, G (E.signedRelRank ((i : ℝ) * 1)))) := by
      rw [ValuedFiltration.integral_abs_slope_sub_eq_twice_rel hIntegratedFormula, hint]
    _ ≤ 2 * E.totalWindowRadius * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)))) := by
      gcongr
    _ = 4 * E.totalWindowRadius * ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) := by ring

end GenericEvaluationReduction

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace RestrictedBlockMatrices


theorem reindexingPermutationMatrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    reindexingPermutationMatrix ℚ f * reindexingPermutationMatrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexingPermutationMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section RestrictionOfScalarsMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem restrict_scalars_reindex_inl : restrictScalarsMatrix b (reindexMatrix L (Sum.inl : κ → κ ⊕ κ')) =
    reindexMatrix ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply]
    · simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix]
  · intro x _ hx
    simp [reindexMatrix, hx]
  · simp

theorem restrict_scalars_reindex_inr : restrictScalarsMatrix b (reindexMatrix L (Sum.inr : κ' → κ ⊕ κ')) =
    reindexMatrix ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply]
  · intro x _ hx
    simp [reindexMatrix, hx]
  · simp

end RestrictionOfScalarsMatrices

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrict_subspace_direct_sum_eq (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.degree_direct_sum_of_generated S') =
      ArithmeticShukta.reindexShuktaSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticShukta.shuktaSubspaceDirectSum (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticShukta.reindexShuktaSubspace, ArithmeticShukta.shuktaSubspaceDirectSum]
  rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (s := reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using reindexingPermutationMatrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (reindexingPermutationMatrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, map_inf, h.restriction_embedding_comap, h.restriction_embedding_comap, SubspaceSystem.Sub.subspace_pullback_inf, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
    SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, restrict_scalars_reindex_inl, restrict_scalars_reindex_inr]


theorem restrict_scalars_matrix_minus_identity {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    restrictScalarsMatrix ω (IntegralNodeDegreeEstimates.graphComparison t) =
      (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [restrictScalarsMatrix, IntegralNodeDegreeEstimates.graphComparison]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [restrictScalarsMatrix, IntegralNodeDegreeEstimates.graphComparison, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [restrictScalarsMatrix, IntegralNodeDegreeEstimates.graphComparison, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [restrictScalarsMatrix, IntegralNodeDegreeEstimates.graphComparison, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [restrictScalarsMatrix, IntegralNodeDegreeEstimates.graphComparison, Matrix.one_apply, Finsupp.single_apply]

theorem restrict_top_direct_sum_eq (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).degree_direct_sum_of_generated S') =
      ArithmeticShukta.reindexShuktaSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticShukta.shuktaSubspaceDirectSum ⊤ (h.e κ' S')) := by
  rw [restrict_subspace_direct_sum_eq, map_top]

end RestrictedBlockMatrices

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace NodeConstraintRankGains

theorem map_matrix_minus_identity_block {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (IntegralNodeDegreeEstimates.graphComparison t).map f = IntegralNodeDegreeEstimates.graphComparison (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [IntegralNodeDegreeEstimates.graphComparison]
  · by_cases hij : i = j <;> simp [IntegralNodeDegreeEstimates.graphComparison, Matrix.one_apply, hij]

theorem rank_comap_eq_rank_add_ker {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RankedSubspaceSystem.subspaceRank (Λ.pullbackTensorValuation t) = RankedSubspaceSystem.subspaceRank ((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ) -
      RankedSubspaceSystem.subspaceRank (((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ).map (IntegralNodeDegreeEstimates.graphComparison t)) := by
  have h1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (IntegralNodeDegreeEstimates.graphComparison t) ((⊤ : M.Sub ι).degree_direct_sum_of_generated Λ)
  have h2 := IntegralNodeDegreeEstimates.endomorphism_graph_rank_eq_unit_rank t Λ
  unfold IntegralNodeDegreeEstimates.chosenEndomorphismGraph at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The rank gain of a reduced node constraint subspace is bounded by the matrix defect of its pullback presentation. -/
theorem node_constraint_rank_gain_le_defect (p : LiftedFiltration L) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k) (hE : E.IsNodeFamilyReduction p E')
    (e : ℕ) (hfin : (h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated (IntegralNodeDegreeEstimates.lam E.z E.R)) ≠ ∞) :
    RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) ≤
      ((h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison (integralNodeConstraintMatrix E.integralNodeMatrices E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated (IntegralNodeDegreeEstimates.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.divisorConstrainedLevel e = (IntegralNodeDegreeEstimates.lam E.z E.R).pullbackTensorValuation ((integralNodeConstraintMatrix E.integralNodeMatrices E.R e).map (algebraMap (𝓞 L) L)) :=
    node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e
  have h2 : E'.divisorConstrainedLevel e = (IntegralNodeDegreeEstimates.lam E'.z E'.R).pullbackTensorValuation ((integralNodeConstraintMatrix E.integralNodeMatrices E'.R e).map p.1.ι) :=
    node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hg E.one e
  have hΛ : IntegralNodeDegreeEstimates.lam E'.z E.R = (h.res p).red (IntegralNodeDegreeEstimates.lam E.z E.R) := by
    unfold IntegralNodeDegreeEstimates.lam
    rw [SubspaceReduction.red_box_subspace_eq]
    congr 1
    funext i
    rw [hz]
    simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := integralNodeConstraintMatrix E.integralNodeMatrices E.R e
  set Λ := IntegralNodeDegreeEstimates.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).degree_direct_sum_of_generated ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).reduction_preserves_direct_sum, SubspaceReduction.reduction_top_eq_top2]
  have hActionCompatibility : ((h.res p).red S).map ((IntegralNodeDegreeEstimates.graphComparison t).map p.1.ι) ≤
      (h.res p).red (S.map ((IntegralNodeDegreeEstimates.graphComparison t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).reduction_map_le_and_defect_le _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((IntegralNodeDegreeEstimates.graphComparison t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((IntegralNodeDegreeEstimates.graphComparison t).map p.1.ι)) ≤ (h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison t) S :=
    (h.res p).reduction_rel_le_local_matrix_defect _ S
  have a1 := rank_comap_eq_rank_add_ker (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := rank_comap_eq_rank_add_ker (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← map_matrix_minus_identity_block] at a1
  rw [← map_matrix_minus_identity_block] at a2
  have a3 := (h.res p).reduction_preserves_rank S
  have hPairingSelfFormula := (h.res p).reduction_preserves_rank (S.map ((IntegralNodeDegreeEstimates.graphComparison t).map (algebraMap (𝓞 L) L)))
  have hBoxComparisonBound := RankedSubspaceSystem.rel_toReal_eq_rank_sub_of_le hActionCompatibility
  have hPairingOrOrderBound := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

/-- At a fixed rational prime, the sum of node constraint rank gains is bounded by the ambient local matrix defect. -/
theorem sum_node_constraint_rank_gains_le (P : Nat.Primes) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hSubspaceGenerated : h.W.IsGeneratedSubspace (IntegralNodeDegreeEstimates.lam E.z E.R))
    (s : Finset (LiftedFiltration L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : LiftedFiltration L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' ∧
      g p = RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) :
    ∑ p ∈ s, g p ≤
      h.A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix h.ω (integralNodeConstraintMatrix E.integralNodeMatrices E.R e)))
        (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) (IntegralNodeDegreeEstimates.lam E.z E.R))) := by
  set t := integralNodeConstraintMatrix E.integralNodeMatrices E.R e
  set Λ := IntegralNodeDegreeEstimates.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).degree_direct_sum_of_generated Λ
  have hW : h.A.IsGeneratedSubspace (SubspaceSystem.Sub.degree_direct_sum_of_generated (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) Λ)) :=
    ArithmeticShukta.isGeneratedSubspace_direct_sum ArithmeticShukta.isGeneratedSubspace_top (h.is_generated_restriction_image _ hSubspaceGenerated)
  have hfin : h.A.localMatrixDefectENNReal P (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix h.ω t))
      (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) Λ)) ≠ ∞ :=
    ArithmeticShukta.localMatrixDefect_ne_top_of_logSum P (h.deg.summable _ _ hW)
  have hA : h.A.localMatrixDefectENNReal P (restrictScalarsMatrix h.ω (IntegralNodeDegreeEstimates.graphComparison t)) (h.e _ S) =
      h.A.localMatrixDefectENNReal P (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix h.ω t)) (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) Λ)) := by
    rw [RestrictedBlockMatrices.restrict_top_direct_sum_eq h.toExt Λ, RestrictedBlockMatrices.restrict_scalars_matrix_minus_identity]
    exact ArithmeticShukta.localMatrixDefect_submatrix_reindex P (Equiv.sumProdDistrib (Fin e) (IntegralNodeDegreeEstimates.NodeStepIndices E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.sum_local_defects_le_rational_defect P s hs (IntegralNodeDegreeEstimates.graphComparison t) S
  rw [hA] at hsum
  have hSideCondition : ∀ p ∈ s, (h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', hPointwiseCompatibility, hgp⟩ := hg p hp
        rw [hgp]
        exact node_constraint_rank_gain_le_defect h p E E' hPointwiseCompatibility e (hSideCondition p hp)
    _ = (∑ p ∈ s, (h.unitPaddedProduct p).matrixDefectLogSum (IntegralNodeDegreeEstimates.graphComparison t) S).toReal := (ENNReal.toReal_sum hSideCondition).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end NodeConstraintRankGains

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

namespace WeightedNodeRankGains
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem card_integral_node_step_indices {k : ℕ} (R : Fin k → ℕ) : Fintype.card (IntegralNodeDegreeEstimates.NodeStepIndices R) = 2 * ∑ v, R v := by
  simp [IntegralNodeDegreeEstimates.NodeStepIndices, Fintype.card_sigma, Finset.mul_sum]

theorem dimension_error_le_log_bound {fieldConstant d H : ℝ} (data_const_le_T : 1 ≤ fieldConstant) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (fieldConstant * (2 * H) ^ (e - 1)) + 3 * mulLogTwiceNat (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log fieldConstant + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hLowerEstimate : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have hTwiceHeightRadiusGeTwo : 2 ≤ 2 * H * n := by nlinarith
  have hLogTwoLeGlobalLog : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) hTwiceHeightRadiusGeTwo
  have hPenaltyNonneg : 0 ≤ Λ := hLowerEstimate.le.trans hLogTwoLeGlobalLog
  have hLogTwoHeightNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have hLogScaleNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  have hLogFieldDimensionNonneg : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log fieldConstant / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg hLogScaleNonneg hLowerEstimate.le
  have hWitnessSecondCondition : 0 ≤ b := div_nonneg hLogFieldDimensionNonneg hLowerEstimate.le
  have hca : Real.log fieldConstant = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have hLogRestrictionConstantLe : Real.log fieldConstant ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left hLogTwoLeGlobalLog ha0
  have hLogDegreeLeScaledLog : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left hLogTwoLeGlobalLog hWitnessSecondCondition
  have hsplit : (80 + 20 * (Real.log fieldConstant + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have hLogArgumentExpansion : Real.log (fieldConstant * (2 * H) ^ (e - 1)) = Real.log fieldConstant + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hLevelCastBound : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have hSummationOrLowerBound : Real.log (fieldConstant * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [hLogArgumentExpansion]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul hLevelCastBound hlH hLogTwoHeightNonneg (by positivity)
    linarith
  have hDimensionLeSixRadius : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have hLogScaleUpperComparison : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have hTermwiseComparison : mulLogTwiceNat (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold mulLogTwiceNat
    exact mul_le_mul hDimensionLeSixRadius hlm (Real.log_nonneg (by linarith)) (by positivity)
  have hIntegralExchangeOrNonneg : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have hDegreeLogDimensionError : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul hIntegralExchangeOrNonneg hLogDegreeLeScaledLog hLogFieldDimensionNonneg (by positivity)
    linarith
  have hScaleProductUpperBound : ((2 * n : ℕ) : ℝ) * Real.log (fieldConstant * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hSummationOrLowerBound (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hScaledRestrictionLogNonneg : 0 ≤ a * Λ := mul_nonneg ha0 hPenaltyNonneg
  have hScaledDegreeLogNonneg : 0 ≤ b * Λ := mul_nonneg hWitnessSecondCondition hPenaltyNonneg
  have hIntersectionComparison : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn hScaledRestrictionLogNonneg
  have hComplementaryIdentity : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn hScaledDegreeLogNonneg
  have hDerivedCompatibility : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn hPenaltyNonneg
  have hFourthComparison : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have hAuxiliaryInequality : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have hRadiusSqLogNonneg : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have param_x_le_two_pow_time : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have cubic_cost_le_amplification_period : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have delta_le_base_volume_mul_two_pow_time : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at hScaleProductUpperBound
  rw [cubic_cost_le_amplification_period] at hDegreeLogDimensionError
  rw [delta_le_base_volume_mul_two_pow_time]
  have hMatrixDimensionLogTermBound : 3 * mulLogTwiceNat (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← param_x_le_two_pow_time]; linarith
  linarith

/-- A uniform expression in the node degrees, total radius, and height bounds the weighted total of the node constraint rank gains. -/
theorem exists_weighted_node_rank_gain_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Finset (LiftedFiltration L)) (x : LiftedFiltration L → ℝ),
    (∀ p ∈ s, ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e))) →
    ∑ p ∈ s, x p * h.normalizedPrimeLogWeight p ≤
      2 * E.totalWindowRadius * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) := by
  classical
  obtain ⟨fieldConstant, data_const_le_T, hN⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log fieldConstant + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, hConstructionWitness⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
  set c := 80 + 20 * (Real.log fieldConstant + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), ∀ g : LiftedFiltration L → ℝ,
      (∀ p ∈ s, ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' ∧
        g p = RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) →
      ∑ p ∈ s, g p * h.normalizedPrimeLogWeight p ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
    intro e he g hg
    obtain ⟨he1, hSecondLevelBound⟩ := Finset.mem_Icc.1 he
    have hConstraintMatrixEntryBound := hN (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (house_integral_node_matrix_entry_le E.integralNodeMatrices E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ fieldConstant * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le data_const_le_T (one_le_pow₀ (by linarith))
    have hm := h.sum_log_pullback_defects_le (IntegralNodeDegreeEstimates.lam E.z E.R) hW (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) hN1 hConstraintMatrixEntryBound
      (s.image fun p => p.1.P)
    rw [card_integral_node_step_indices, Fintype.card_fin] at hm
    have hAggregateLevelErrorBound := dimension_error_le_log_bound (d := (Fintype.card h.D : ℝ)) data_const_le_T hDerivedBoundOrVanishing hH (n := E.totalWindowRadius) he1 hSecondLevelBound
    set T := s.image fun p : LiftedFiltration L => p.1.P with hT
    have hFiberCardOrComparison : ∑ p ∈ s, g p * h.normalizedPrimeLogWeight p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : LiftedFiltration L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.normalizedPrimeLogWeight, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (NodeConstraintRankGains.sum_node_constraint_rank_gains_le h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix h.ω (integralNodeConstraintMatrix E.integralNodeMatrices E.R e)))
            (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) (IntegralNodeDegreeEstimates.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.graphComparison (restrictScalarsMatrix h.ω (integralNodeConstraintMatrix E.integralNodeMatrices E.R e)))
            (SubspaceSystem.Sub.degree_direct_sum_of_generated ⊤ (h.e (IntegralNodeDegreeEstimates.NodeStepIndices E.R) (IntegralNodeDegreeEstimates.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hAggregateEquality : E.totalWindowRadius = ∑ v, E.R v := rfl
    rw [← hAggregateEquality] at hm
    rw [hFiberCardOrComparison]
    linarith
  set g : ℕ → LiftedFiltration L → ℝ := fun e p =>
    if hp : p ∈ s then RankedSubspaceSystem.subspaceRank ((hx p hp).choose.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) else 0 with hAuxiliaryFunctionDef
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = RankedSubspaceSystem.subspaceRank ((hx p hp).choose.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) := by
    intro e p hp
    simp [hAuxiliaryFunctionDef, hp]
  calc ∑ p ∈ s, x p * h.normalizedPrimeLogWeight p = ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), ∑ p ∈ s, g e p * h.normalizedPrimeLogWeight p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius),
          (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.totalWindowRadius * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end WeightedNodeRankGains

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

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem local_red_eq_reduce_number_field (p : LiftedFiltration L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.reduceNumberFieldSubspace p.1.ι S :=
  h.local_red_eq_residue_evaluation p S

theorem field_reduce_filtration_step_eq (p : LiftedFiltration L) (y : h.W.M.F) (a : ℝ) : (h.reduceFiltration p y).step a = (h.res p).red (y.step a) := by
  simp only [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]

theorem reduce_box_le_box_reduce {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* primeFieldAlgClosure P)
    (A : J → h.W.M.Sub Unit) : h.reduceNumberFieldSubspace ι (PolynomialFiltrations.coordinateProduct A) ≤ PolynomialFiltrations.coordinateProduct fun j => h.reduceNumberFieldSubspace ι (A j) := by
  unfold PolynomialFiltrations.coordinateProduct
  refine le_iInf fun j => (h.ext_reduction_monotone ι (iInf_le _ j)).trans ?_
  have h4 := h.ext_reduction_inf_comap_le ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem lifted_node_family_reduction_unique {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) {E₁ E₂ : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k}
    (h₁ : E.IsNodeFamilyReduction p E₁) (h₂ : E.IsNodeFamilyReduction p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', hOtherNodeDetNeZero, ap', z', R', it'⟩
  obtain ⟨hg1, hCriticalValueCondition, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hRescaledBudget⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hCriticalValueCondition v).trans (hz2 v).symm
  have hFirstDerivedBound : R = R' := hR1.trans hRescaledBudget.symm
  subst e1 e2 hFirstDerivedBound
  rfl

theorem sum_Icc_one_eq_sum_range_succ (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

/-- Sums the changes in node constraint subspace ranks over the levels of the node family. -/
def nodeConstraintRankGain {k : ℕ} {K : Type} [Field K] {M' : RankedSubspaceSystem.{0} K} (E : h.IntegralNumberFieldNodeFamily k) (E' : PolynomialFiltrations.DivisorFiltrationData M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e))

variable {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k)

theorem reduce_node_subspace_le_reduced_node (hE : E.IsNodeFamilyReduction p E') (e : ℕ) : (h.res p).red (E.divisorConstrainedLevel e) ≤ E'.divisorConstrainedLevel e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.divisorConstrainedLevel e = (IntegralNodeDegreeEstimates.lam E.z E.R).pullbackTensorValuation ((integralNodeConstraintMatrix E.integralNodeMatrices E.R e).map (algebraMap (𝓞 L) L)) :=
    node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices E.cast E.one e
  have h2 : E'.divisorConstrainedLevel e = (IntegralNodeDegreeEstimates.lam E'.z E'.R).pullbackTensorValuation ((integralNodeConstraintMatrix E.integralNodeMatrices E'.R e).map p.1.ι) :=
    node_subspace_eq_integral_pullback p.1.ι E' E.integralNodeMatrices hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.local_red_eq_reduce_number_field]
  have h3 := h.ext_reduction_inf_comap_le p.1.ι (integralNodeConstraintMatrix E.integralNodeMatrices E.R e) (⊤ : h.W.M.Sub (Fin e)) (IntegralNodeDegreeEstimates.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (SubspaceSystem.Sub.subspace_pullback_mono _ ?_))
  refine (h.reduce_box_le_box_reduce p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold IntegralNodeDegreeEstimates.lam
  congr 1
  funext i
  rw [← h.local_red_eq_reduce_number_field, ← h.field_reduce_filtration_step_eq, hz]

theorem node_constraint_rank_gain_nonneg (hE : E.IsNodeFamilyReduction p E') : 0 ≤ h.nodeConstraintRankGain E E' := by
  unfold nodeConstraintRankGain
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := RankedSubspaceSystem.subspace_rank_mono (h.reduce_node_subspace_le_reduced_node E p E' hE e)
  rwa [(h.res p).reduction_preserves_rank] at h1

/-- The reduced generic evaluation has squared radial norm larger by twice the total constraint rank gain. -/
theorem reduced_norm_sq_eq_add_rank_gain (hE : E.IsNodeFamilyReduction p E') (q : L × L) (q' : primeFieldAlgClosure p.1.P × primeFieldAlgClosure p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    radialNorm ((E'.h (h.A.res p.1.P).mass).evaluationFiber q') ^ 2 = radialNorm ((E.h h.W.mass).evaluationFiber q) ^ 2 + 2 * h.nodeConstraintRankGain E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have hAggregateEquality : E'.totalWindowRadius = E.totalWindowRadius := by unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius; rw [hR]
  have s1 := PolynomialFiltrations.DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E' hq'
  have s2 := PolynomialFiltrations.DivisorFiltrationData.sum_generated_ranks_eq_norm_formula E.toDivisorFiltrationData hq
  have hm : ∀ v, (E'.z v).slopeMoment = (E.z v).slopeMoment := fun v => by rw [hz v]; exact (h.reduceFiltration_mean_eq p _).1
  have m1 : (h.A.res p.1.P).M.totalValuation = 1 := (h.A.res p.1.P).mass
  have hAuxiliaryIdentity : h.W.M.totalValuation = 1 := h.W.mass
  simp only [hm, hAggregateEquality, m1] at s1
  rw [hAuxiliaryIdentity] at s2
  rw [nodeConstraintRankGain, sum_Icc_one_eq_sum_range_succ, Finset.sum_sub_distrib, s1, s2]
  simp only [PolynomialFiltrations.DivisorFiltrationData.h]
  ring

/-- The node-family reduction estimates hold for all constants above a threshold. -/
theorem exists_uniform_node_reduction_bounds : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeFamilyReductionBounds fieldConstant := by
  classical
  obtain ⟨c, hc⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  refine ⟨max c 0, fun fieldConstant data_const_le_T k E => ?_⟩
  let ex : LiftedFiltration L → ℝ := fun p =>
    if hx : ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E' then h.nodeConstraintRankGain E hx.choose else 0
  have hex : ∀ p (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k), E.IsNodeFamilyReduction p E' → ex p = h.nodeConstraintRankGain E E' := by
    intro p E' hE
    have hx : ∃ E'' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.lifted_node_family_reduction_unique E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.node_constraint_rank_gain_nonneg E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.normalizedPrimeLogWeight p =
        ∑ p ∈ s.filter (fun p => ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k, E.IsNodeFamilyReduction p E'), ex p * h.normalizedPrimeLogWeight p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have log_node_abs_le_sq : 0 ≤ Real.log (2 * E.H * E.totalWindowRadius) := by
        rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ fieldConstant := le_trans (le_max_left _ _) data_const_le_T
      have key : c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) ≤ fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) log_node_abs_le_sq
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.reduced_norm_sq_eq_add_rank_gain E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact GenericEvaluationReduction.generic_eval_red_dist_sq_le_rank_gain h E p E' hE q hq

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

namespace RestrictedIndexedProducts

/-- Exchanges the basis index and the product index in a nested product of coordinate types. -/
def swapBasisProductIndex (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section OptionPivotMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem restrict_scalars_reindex_matrix {κ ι : Type} (f : κ → ι) : restrictScalarsMatrix b (reindexMatrix L f) = reindexMatrix ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [restrictScalarsMatrix, reindexMatrix, hi, hc]

theorem reindexing_perm_eq_inverse_reindex (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexingPermutationMatrix R e = reindexMatrix R e.symm := by
  ext k i
  unfold reindexingPermutationMatrix reindexMatrix
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end OptionPivotMatrices

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem finset_inf_pullback_eq {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).pullbackTensorValuation t = s.inf fun j => (X j).pullbackTensorValuation t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, SubspaceSystem.Sub.subspace_pullback_inf, ih]

/-- Restriction of scalars commutes with indexed subspace products after exchanging the product index and the basis coordinate. -/
theorem restrict_indexed_subspace_product_eq {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (SubspaceSystem.Sub.indexedSubspaceProduct A) = ArithmeticShukta.reindexShuktaSubspace (swapBasisProductIndex κ h.D J) (SubspaceSystem.Sub.indexedSubspaceProduct fun j => h.e κ (A j)) := by
  have scalarExtensionGaloisAction : reindexMatrix ℚ ⇑(swapBasisProductIndex κ h.D J).symm * reindexMatrix ℚ ⇑(swapBasisProductIndex κ h.D J) = 1 := by
    rw [reindex_matrix_mul, show (⇑(swapBasisProductIndex κ h.D J) ∘ ⇑(swapBasisProductIndex κ h.D J).symm) = id from
      funext (swapBasisProductIndex κ h.D J).apply_symm_apply, reindex_matrix_id]
  have hst : reindexMatrix ℚ ⇑(swapBasisProductIndex κ h.D J) * reindexMatrix ℚ ⇑(swapBasisProductIndex κ h.D J).symm = 1 := by
    rw [reindex_matrix_mul, show (⇑(swapBasisProductIndex κ h.D J).symm ∘ ⇑(swapBasisProductIndex κ h.D J)) = id from
      funext (swapBasisProductIndex κ h.D J).symm_apply_apply, reindex_matrix_id]
  show _ = SubspaceSystem.Sub.map (reindexingPermutationMatrix ℚ (swapBasisProductIndex κ h.D J)) (SubspaceSystem.Sub.indexedSubspaceProduct fun j => h.e κ (A j))
  rw [SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks A, map_finset_inf, reindexing_perm_eq_inverse_reindex, SubspaceSystem.Sub.subspace_map_eq_pullback_inverse scalarExtensionGaloisAction hst,
    SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks (fun j => h.e κ (A j)), finset_inf_pullback_eq]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).pullbackTensorValuation (reindexMatrix L fun i => (i, j))) = _
  rw [h.restriction_embedding_comap, restrict_scalars_reindex_matrix, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, reindex_matrix_mul]
  rfl

end RestrictedIndexedProducts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem isGeneratedSubspace_pi_subspace {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.IsGeneratedSubspace (A j)) : h.W.IsGeneratedSubspace (SubspaceSystem.Sub.indexedSubspaceProduct A) :=
  SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct hA

/-- The degree of an indexed product of generated number field subspaces is the sum of the factor degrees. -/
theorem field_degree_indexed_product_eq_sum {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.IsGeneratedSubspace (A j)) : h.normalizedLevelObjective (SubspaceSystem.Sub.indexedSubspaceProduct A) = ∑ j, h.normalizedLevelObjective (A j) := by
  have hw : ∀ j, h.A.IsGeneratedSubspace (h.e κ (A j)) := fun j => h.is_generated_restriction_image (A j) (hA j)
  unfold Ext.normalizedLevelObjective
  rw [RestrictedIndexedProducts.restrict_indexed_subspace_product_eq h.toExt A, h.deg.reindex _ _ (SubspaceSystem.IsGeneratedSubspace.indexedSubspaceProduct hw), h.deg.degree_indexed_direct_sum hw, Finset.sum_div]

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem node_degree_estimate_of_uniform_bound {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.IsGeneratedSubspace S) :
    (∀ q : LiftedFiltration L, (h.unitPaddedProduct q).matrixDefectLogSum t S ≠ ∞) ∧ ∀ s : Finset (LiftedFiltration L),
      ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t S).toReal * h.normalizedPrimeLogWeight q ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.IsGeneratedSubspace (h.e κ S) := h.is_generated_restriction_image S hS
  have hMatrixDefectLogSumFinite : h.A.matrixDefectLogSumENNReal (restrictScalarsMatrix h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have hAllLocalMatrixDefectsFinite : ∀ P : Nat.Primes, h.A.localMatrixDefectENNReal P (restrictScalarsMatrix h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    ArithmeticShukta.localMatrixDefect_ne_top_of_logSum P hMatrixDefectLogSumFinite
  have hSideCondition : ∀ q : LiftedFiltration L, (h.unitPaddedProduct q).matrixDefectLogSum t S ≠ ∞ := by
    intro q
    have hs := h.sum_local_defects_le_rational_defect q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (hAllLocalMatrixDefectsFinite _) hs
  refine ⟨hSideCondition, fun s => ?_⟩
  set T := s.image fun p : LiftedFiltration L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.unitPaddedProduct q).matrixDefectLogSum t S).toReal ≤
      h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ S) := by
    intro P
    have hs := h.sum_local_defects_le_rational_defect P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal, ← ENNReal.toReal_sum (fun q _ => hSideCondition q)]
    exact ENNReal.toReal_mono (hAllLocalMatrixDefectsFinite P) hs
  have log_node_abs_le_sq : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hFiberCardOrComparison : ∑ q ∈ s, ((h.unitPaddedProduct q).matrixDefectLogSum t S).toReal * h.normalizedPrimeLogWeight q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.unitPaddedProduct q).matrixDefectLogSum t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : LiftedFiltration L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hFilterOrSupportCondition := (Finset.mem_filter.1 hq).2
    simp only [Ext.normalizedPrimeLogWeight, hFilterOrSupportCondition]
    ring
  rw [hFiberCardOrComparison]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.unitPaddedProduct q).matrixDefectLogSum t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (log_node_abs_le_sq P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.localMatrixDefectReal P (restrictScalarsMatrix h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (log_node_abs_le_sq P)
          (by rw [ArithmeticShukta.localMatrixDefectReal_eq_toReal]; exact ENNReal.toReal_nonneg)) (ArithmeticShukta.summable_log_mul_localMatrixDefect hMatrixDefectLogSumFinite)
    _ = h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω t) (h.e κ S) := rfl

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
open Shukta

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace ShiftSpanMatrixDefects

theorem node_constraint_subspace_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := by
  unfold PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

theorem restrict_int_matrix_entries_bound {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : HasBoundedRatMatrixEntries (castIntMatrix ℚ t) N) :
    HasBoundedRatMatrixEntries (restrictScalarsMatrix h.b (toF (toshiftedReference t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toshiftedReference t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toshiftedReference]
  simp only [restrictScalarsMatrix, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

/-- The normalized defect of the shift-span assembly matrix is bounded by the sum of its input negative degrees and dimension terms. -/
theorem shift_span_matrix_defect_le_degree {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e' - e + 1) => E.divisorConstrainedLevel e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.normalizedLevelObjective (E.divisorConstrainedLevel e) +
        (2 * mulLogTwiceNat (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := node_constraint_subspace_generated h E e
  have hS : h.W.IsGeneratedSubspace (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e' - e + 1) => E.divisorConstrainedLevel e) := isGeneratedSubspace_pi_subspace h _ fun _ => hG
  have hN := restrict_int_matrix_entries_bound h (NodeReductionEstimates.scalar_shift_compat e e') zero_le_one (NodeReductionEstimates.monomial_block_entries_le_one e e')
  have statusFlagWeight := h.toExt.field_degree_matrix_defect_le _ hS (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.inf hS (SubspaceSystem.IsGeneratedSubspace.comap
    (toF (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (SubspaceSystem.IsGeneratedSubspace.bot _)))
  have hi := h.toExt.field_degree_nonpos_of_generated _ (SubspaceSystem.IsGeneratedSubspace.map
    (toF (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := field_degree_indexed_product_eq_sum h (fun _ : Fin (e' - e + 1) => E.divisorConstrainedLevel e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at statusFlagWeight
  rw [hpi] at statusFlagWeight
  linarith

/-- When the dimension is at most four times the squared radius, its dimension-log term is bounded by a multiple of the logarithmic height. -/
theorem mul_log_twice_nat_le_height_log {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    mulLogTwiceNat m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold mulLogTwiceNat
  have hFirstIndexLowerBound : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hScaledSizeComparison : n ≤ H * n := by nlinarith
  have hRadiusCubeLeHeightRadiusCube : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) hScaledSizeComparison 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log hFirstIndexLowerBound hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

/-- Absorbs the matrix dimension errors into the standard logarithmic node step bound. -/
theorem dimension_log_error_le_step_bound {x e ld S terminalInputIndex m dimensionLogTerm : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (hSecondLevelBound : e ≤ 2 * x) (hCoordinateBound : 0 ≤ ld)
    (hS : 0 ≤ S) (hCoordinateCountBound : 1 / 2 ≤ terminalInputIndex) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (hLogarithmicErrorBound : dimensionLogTerm ≤ 3 * m * terminalInputIndex) :
    2 * dimensionLogTerm + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * terminalInputIndex) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have hProductDimensionBound : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have hLogFactorNonneg : 0 ≤ terminalInputIndex := by linarith
  have h1 : 2 * dimensionLogTerm ≤ 24 * n ^ 2 * terminalInputIndex := by nlinarith [mul_le_mul_of_nonneg_right hProductDimensionBound hLogFactorNonneg]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right hProductDimensionBound hCoordinateBound]
  have hRadiusSqLeCube : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * terminalInputIndex ≤ 24 * n ^ 3 * terminalInputIndex := by nlinarith [mul_le_mul_of_nonneg_right hRadiusSqLeCube hLogFactorNonneg]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * terminalInputIndex := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hRadiusSqLeCube hCoordinateBound
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hCoordinateCountBound b]
  have h5 : (24 + 16 * ld) * n ^ 3 * terminalInputIndex ≤ (24 + 16 * ld) * n * (S + n ^ 2 * terminalInputIndex) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * terminalInputIndex) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * terminalInputIndex := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end ShiftSpanMatrixDefects

open ShiftSpanMatrixDefects in
/-- The normalized ambient defect of the matrix assembling the shifted node span admits a uniform step degree majorant. -/
theorem exists_shift_span_matrix_defect_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L)))
        (h.e _ (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e)) / Fintype.card h.D ≤
      nodeStepDegreeBound h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := exists_node_pullback_degree_bound h
  have hCoordinateBound : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 hSecondLevelBound => ?_⟩
  have hUniformCoreExistence := shift_span_matrix_defect_le_degree h E e (e + 2 * E.totalWindowRadius)
  have hc : e + 2 * E.totalWindowRadius - e + 1 = 2 * E.totalWindowRadius + 1 := by omega
  have shift_scale_tendsto_atTop : ((e + 2 * E.totalWindowRadius - e + 1 : ℕ) : ℝ) = 2 * (E.totalWindowRadius : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.totalWindowRadius - e + 1) : ℕ) : ℝ) + ((e + 2 * E.totalWindowRadius : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.totalWindowRadius + 1) + ((e : ℝ) + 2 * E.totalWindowRadius) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.totalWindowRadius - e + 1) + (e + 2 * E.totalWindowRadius) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.totalWindowRadius + 1) + ((e : ℝ) + 2 * E.totalWindowRadius) := by rw [← hK]; push_cast; ring
  rw [shift_scale_tendsto_atTop, hK] at hUniformCoreExistence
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
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.totalWindowRadius - e + 1) + (e + 2 * E.totalWindowRadius) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have hProductDimensionBound : ((e * (e + 2 * E.totalWindowRadius - e + 1) + (e + 2 * E.totalWindowRadius) : ℕ) : ℝ) ≤ 4 * ((E.totalWindowRadius : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have hLogarithmicErrorBound := mul_log_twice_nat_le_height_log hm1 hProductDimensionBound (by linarith) hH
  rw [hM] at hLogarithmicErrorBound
  have hAggregateLevelErrorBound := dimension_log_error_le_step_bound hx hLevelCastBound hLevelCastLeTwiceRadius hCoordinateBound (sum_node_degrees_nonneg h E) hCoordinateCountBound rfl hLogarithmicErrorBound
  have hDegreeEstimateAtLevel := hg E e he1 hSecondLevelBound
  have hcop := pullback_bound_mul_le_node_step_bound h (c := c0) E (Hp := 1) le_rfl
  have hIdealNeBot : (0 : ℝ) ≤ 2 * (E.totalWindowRadius : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hDegreeEstimateAtLevel hIdealNeBot
  rw [← node_step_bound_add]
  have hb : nodeStepDegreeBound h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.totalWindowRadius : ℝ) + 1) *
        (∑ v, h.numberFieldFiltrationDegree (E.z v) + ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1))) := by
    unfold nodeStepDegreeBound; simp
  rw [hb]
  linarith

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction.SaturatedSubspaceReduction
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
open Shukta MetricCone CompleteCAT0Space

namespace SaturatedSubspaceReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The product of integral node linear factors defining saturation, with each factor taken to twice its node radius. -/
def integralSaturationPolynomial {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, PolynomialFiltrations.rowLinearPolynomial (integralNodeMatrices v) 0 ^ (2 * R v)

theorem map_node_first_linear_factor {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (PolynomialFiltrations.rowLinearPolynomial g 0).map φ = PolynomialFiltrations.rowLinearPolynomial (g.map φ) 0 := by
  simp [PolynomialFiltrations.rowLinearPolynomial, Matrix.map_apply]

theorem node_factor_matrix_eq_integral_cast {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e e' : ℕ) :
    PolynomialFiltrations.polynomialMulMatrix E.divisorVanishingPolynomial e e' = toF (PolynomialFiltrations.polynomialMulMatrix (integralSaturationPolynomial E.integralNodeMatrices E.R) e e') := by
  show _ = (PolynomialFiltrations.polynomialMulMatrix (integralSaturationPolynomial E.integralNodeMatrices E.R) e e').map (algebraMap (𝓞 L) L)
  rw [PolynomialFiltrations.polynomial_mul_matrix_map]
  congr 1
  simp only [PolynomialFiltrations.DivisorFiltrationData.divisorVanishingPolynomial, integralSaturationPolynomial, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, map_node_first_linear_factor]

/-- The multiplication matrix of the integral saturation polynomial reduces to the corresponding matrix of the reduced node family. -/
theorem map_saturation_mul_matrix_eq {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k)
    (hE : E.IsNodeFamilyReduction q E') (e e' : ℕ) :
    (PolynomialFiltrations.polynomialMulMatrix (integralSaturationPolynomial E.integralNodeMatrices E.R) e e').map q.1.ι = PolynomialFiltrations.polynomialMulMatrix E'.divisorVanishingPolynomial e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [PolynomialFiltrations.polynomial_mul_matrix_map]
  congr 1
  simp only [PolynomialFiltrations.DivisorFiltrationData.divisorVanishingPolynomial, integralSaturationPolynomial, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, map_node_first_linear_factor]

theorem to_field_int_matrix_eq_cast {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toshiftedReference t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = castIntMatrix L t := by
  ext i j
  simp [toF, toshiftedReference, castIntMatrix]

theorem map_int_matrix_to_residue_eq_cast {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toshiftedReference t : Matrix κ' κ (𝓞 L)).map ι = castIntMatrix (primeFieldAlgClosure P) t := by
  ext i j
  simp [toshiftedReference, castIntMatrix]

theorem reduce_node_power_le_reduced_node_power {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k)
    (hE : E.IsNodeFamilyReduction q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : J => E.divisorConstrainedLevel e) ≤ SubspaceSystem.Sub.indexedSubspaceProduct fun _ : J => E'.divisorConstrainedLevel e := by
  rw [SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks, SubspaceSystem.Sub.indexed_product_eq_inf_pullbacks]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.divisorConstrainedLevel e).pullbackTensorValuation (reindexMatrix L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.divisorConstrainedLevel e).pullbackTensorValuation (reindexMatrix L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (reindexMatrix L fun i : Fin e => (i, j)) = toF (reindexMatrix (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, reindex_matrix_map]
  rw [h2] at h1
  refine h1.trans (((h.res q).red_inf_comap_le _ _).trans ?_)
  rw [reindex_matrix_map]
  exact SubspaceSystem.Sub.subspace_pullback_mono _ (h.reduce_node_subspace_le_reduced_node E q E' hE e)

theorem node_subspace_is_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := by
  unfold PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

/-- The relative rank between a reduced saturated subspace and the saturation of the reduced family is bounded by a local assembly defect. -/
theorem saturated_reduction_rel_le_defect {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) (he : e ≤ 2 * E.totalWindowRadius) (q : LiftedFiltration L)
    (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k) (hE : E.IsNodeFamilyReduction q E')
    (hfin : (h.unitPaddedProduct q).matrixDefectLogSum (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))
      (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e) ≠ ∞) :
    ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤
      ((h.unitPaddedProduct q).matrixDefectLogSum (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))
        (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e)).toReal := by
  have hAggregateEquality : E'.totalWindowRadius = E.totalWindowRadius := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.totalWindowRadius + 1) = e := by omega
  have hF : E.divisorGeneratedFamily e e = (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)).pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix E.divisorVanishingPolynomial e (e + 2 * E.totalWindowRadius)) := by
    unfold PolynomialFiltrations.DivisorFiltrationData.divisorGeneratedFamily
    rw [hm]
  have hF' : E'.divisorGeneratedFamily e e = (E'.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)).pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix E'.divisorVanishingPolynomial e (e + 2 * E.totalWindowRadius)) := by
    unfold PolynomialFiltrations.DivisorFiltrationData.divisorGeneratedFamily
    rw [hAggregateEquality, hm]
  have shift_scale_tendsto_atTop : E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius) = (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e).map
      (toF (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))) := by
    rw [NodeReductionEstimates.section_extension_eq_monomial_image, to_field_int_matrix_eq_cast]
  have s1 : (h.res q).red (E.divisorGeneratedFamily e e) ≤
      ((h.res q).red (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))).pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix E'.divisorVanishingPolynomial e (e + 2 * E.totalWindowRadius)) := by
    rw [hF, node_factor_matrix_eq_integral_cast, ← map_saturation_mul_matrix_eq h E q E' hE]
    exact (h.res q).red_inf_comap_le _ _
  have s2 : ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤
      ContinuousValuedLattice.rel ((h.res q).red (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))) (E'.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius)) := by
    rw [hF']
    refine (ContinuousValuedLattice.rel_le_rel_of_left_le s1 _).trans ?_
    have := RelativeRankSubspaceSystem.rel_matrix_comap_le _ (PolynomialFiltrations.polynomialMulMatrix E'.divisorVanishingPolynomial e (e + 2 * E.totalWindowRadius))
      ((h.res q).red (E.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))) (E'.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius))
    rw [← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, ← RankedSubspaceSystem.rel_toReal_eq_lattice_rel]
    exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) this
  have hInstantiatedEstimate : ((h.res q).red (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e)).map
      ((toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.monomialGeneratedLevel e (e + 2 * E.totalWindowRadius) := by
    rw [NodeReductionEstimates.section_extension_eq_monomial_image, map_int_matrix_to_residue_eq_cast]
    exact SubspaceSystem.Sub.subspace_map_mono _ (reduce_node_power_le_reduced_node_power h E q E' hE e _)
  have hPairingComparisonFormula := (h.res q).reduction_rel_le_local_matrix_defect (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L))
    (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e)
  refine s2.trans ((ContinuousValuedLattice.rel_le_rel_of_right_ge _ hInstantiatedEstimate).trans ?_)
  rw [← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, shift_scale_tendsto_atTop]
  exact ENNReal.toReal_mono hfin hPairingComparisonFormula

end SaturatedSubspaceReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open SaturatedSubspaceReduction in
/-- The local saturation discrepancies admit nonnegative majorants with a uniform weighted sum bound. -/
theorem exists_saturated_reduction_error_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.totalWindowRadius →
    ∃ g : LiftedFiltration L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, g q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h c E 1) ∧
      ∀ (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' →
        ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) ≤ g q := by
  obtain ⟨c, hc, statusFlagWeight⟩ := exists_shift_span_matrix_defect_bound h
  refine ⟨c, hc, fun {k} E e he1 hSecondLevelBound => ?_⟩
  have hX : h.W.IsGeneratedSubspace (SubspaceSystem.Sub.indexedSubspaceProduct fun _ : Fin (e + 2 * E.totalWindowRadius - e + 1) => E.divisorConstrainedLevel e) :=
    isGeneratedSubspace_pi_subspace h _ fun _ => node_subspace_is_generated h E e
  obtain ⟨hfin, hsum⟩ := node_degree_estimate_of_uniform_bound h (toshiftedReference (NodeReductionEstimates.scalar_shift_compat e (e + 2 * E.totalWindowRadius)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (statusFlagWeight E e he1 hSecondLevelBound),
    fun q E' hE => saturated_reduction_rel_le_defect h E e hSecondLevelBound q E' hE (hfin q)⟩

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates.ModifiedEvaluationReduction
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

namespace ModifiedEvaluationReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem map_node_evaluation_matrix {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (PolynomialFiltrations.homogeneousEvaluationMatrix x e).map φ = PolynomialFiltrations.homogeneousEvaluationMatrix (φ x.1, φ x.2) e := by
  ext i j
  simp [PolynomialFiltrations.homogeneousEvaluationMatrix, map_mul, map_pow]

theorem valuation_rel_matrix_image_le {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : ContinuousValuedLattice.rel (A.map t) (B.map t) ≤ ContinuousValuedLattice.rel A B := by
  rw [← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, ← RankedSubspaceSystem.rel_toReal_eq_lattice_rel]
  exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ t A B)

theorem node_family_reduction_unique {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : LiftedFiltration L) {E₁ E₂ : PolynomialFiltrations.DivisorFiltrationData (h.A.res p.1.P).M k}
    (h₁ : E.IsNodeFamilyReduction p E₁) (h₂ : E.IsNodeFamilyReduction p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', hOtherNodeDetNeZero, ap', z', R', it'⟩
  obtain ⟨hg1, hCriticalValueCondition, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hRescaledBudget⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hCriticalValueCondition v).trans (hz2 v).symm
  have hFirstDerivedBound : R = R' := hR1.trans hRescaledBudget.symm
  subst e1 e2 hFirstDerivedBound
  rfl

theorem node_constraint_rank_diff_nonneg {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k) (hE : E.IsNodeFamilyReduction q E')
    (e : ℕ) : 0 ≤ RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) := by
  have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (h.reduce_node_subspace_le_reduced_node E q E' hE e)
  rw [(h.res q).reduction_preserves_rank] at h1
  linarith

theorem residue_eval_image_le_reduce_image {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (q : LiftedFiltration L) (e : ℕ) :
    ((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) := by
  have hEventuallyLocal : toF (PolynomialFiltrations.homogeneousEvaluationMatrix p e) = PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e := map_node_evaluation_matrix _ p e
  have hEvaluationMatrixMap : (PolynomialFiltrations.homogeneousEvaluationMatrix p e).map q.1.ι = PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e := map_node_evaluation_matrix _ p e
  rw [← hEventuallyLocal, ← hEvaluationMatrixMap]
  exact (h.res q).reduction_map_le_and_defect_le _ _

theorem modified_eval_rank_loss_nonneg {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (q : LiftedFiltration L) (e : ℕ) :
    0 ≤ RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
      RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) (((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (residue_eval_image_le_reduce_image h E p q e)
  rw [(h.res q).reduction_preserves_rank] at h1
  linarith

theorem point_valuation_dist_le_sqrt_rank_dist {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : LiftedFiltration L)
    (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k) (hE : E.IsNodeFamilyReduction q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)))
        ((E'.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
        RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) (((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))) +
        ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e)) +
      (RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) := by
  have hxa := residue_eval_image_le_reduce_image h E p q e
  set a := (h.res q).red ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) a =
      RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) := (h.res q).reduction_preserves_rank _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have hNormalizationStep : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext hNormalizationStep h2'
  have hGenericImageRankEqSlope : RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) = E.asymptoticSlope e := by
    rw [← E.divisor_generated_eval_eq_diagonal e hp', PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp', E.divisor_generated_rank_eq_slope]
  have hReducedImageRankEqSlope : RankedSubspaceSystem.subspaceRank b = E'.asymptoticSlope e := by
    rw [hb, ← E'.divisor_generated_eval_eq_diagonal e hq, PolynomialFiltrations.SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hq, E'.divisor_generated_rank_eq_slope]
  have hRelativeRankBoundOrEq : ContinuousValuedLattice.rel a b ≤ ContinuousValuedLattice.rel a x + ContinuousValuedLattice.rel x b := ContinuousValuedLattice.rel_triangle_bound _ _ _
  have hax : ContinuousValuedLattice.rel a x = RankedSubspaceSystem.subspaceRank a - RankedSubspaceSystem.subspaceRank x := by
    rw [ContinuousValuedLattice.rel_eq_val_sup_sub, sup_eq_left.2 hxa, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
  have hxb : ContinuousValuedLattice.rel x b ≤ ContinuousValuedLattice.rel ((h.res q).red (E.divisorGeneratedFamily e e)) (E'.divisorGeneratedFamily e e) :=
    valuation_rel_matrix_image_le _ _ _
  have hd : ContinuousValuedLattice.valuationDistance a b = 2 * ContinuousValuedLattice.rel a b + (RankedSubspaceSystem.subspaceRank b - RankedSubspaceSystem.subspaceRank a) := by
    have statusFlagWeight := ContinuousValuedLattice.val_sub_eq_rel_sub_rel a b
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank] at statusFlagWeight
    rw [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel]
    linarith
  have hg1 := node_constraint_rank_diff_nonneg h E q E' hE (e - 1)
  have hPointwiseRankOrTermBound : E'.asymptoticSlope e - E.asymptoticSlope e ≤ RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) := by
    unfold PolynomialFiltrations.DivisorFiltrationData.asymptoticSlope
    linarith
  rw [hd]
  linarith

end ModifiedEvaluationReduction

namespace ModifiedEvaluationReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The aggregate node constraint rank gain majorant is bounded by the standard node step majorant with an adjusted constant. -/
theorem weighted_rank_gain_bound_le_step_bound {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (c : ℝ) :
    2 * (E.totalWindowRadius : ℝ) * (∑ v, h.numberFieldFiltrationDegree (E.z v) + c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤
      nodeStepDegreeBound h (2 + 2 * max c 0) E 1 := by
  have hS := sum_node_degrees_nonneg h E
  have hΛ := node_height_radius_log_nonneg h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have hSecondBasisCoordinateEq : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [node_step_bound_eq_mul_base]
  unfold nodeHeightDegreeBase
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.numberFieldFiltrationDegree (E.z v)
  set r : ℝ := (E.totalWindowRadius : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.totalWindowRadius := by
        rcases Nat.eq_zero_or_pos E.totalWindowRadius with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.totalWindowRadius : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) hPositiveLimitOrScale
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl hPositiveLimitOrScale (by positivity)
      have hFirstDerivedBound : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end ModifiedEvaluationReduction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open ModifiedEvaluationReduction in
theorem card_mul_inv_T_pow_five_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → LiftedFiltration L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.totalWindowRadius → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, ε e q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h c E Hp) ∧
      ∀ (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)))
          ((E'.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := exists_weighted_eval_rank_loss_bound h
  obtain ⟨c2, hSecondaryRatePos, H2⟩ := exists_saturated_reduction_error_bound h
  obtain ⟨hTransportedIdentity, hCombinedCheckCircuit⟩ := WeightedNodeRankGains.exists_weighted_node_rank_gain_bound h
  have hc3 : 0 ≤ 2 + 2 * max hTransportedIdentity 0 := by have := le_max_right hTransportedIdentity 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max hTransportedIdentity 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → LiftedFiltration L → ℝ := fun e q =>
    RankedSubspaceSystem.subspaceRank ((E.divisorGeneratedFamily e e).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((p.1 : L), (p.2 : L)) e)) -
      RankedSubspaceSystem.subspaceRank (M := (h.A.res q.1.P).M) (((h.res q).red (E.divisorGeneratedFamily e e)).map (PolynomialFiltrations.homogeneousEvaluationMatrix (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → LiftedFiltration L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.totalWindowRadius then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : LiftedFiltration L → ℝ := fun q =>
    if hx : ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k, E.IsNodeFamilyReduction q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.totalWindowRadius), (RankedSubspaceSystem.subspaceRank (hx.choose.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e)) else 0
  have hQuantityNonneg : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => node_constraint_rank_diff_nonneg h E q _ hx.choose_spec e
    · exact le_rfl
  have hRankGainWeightedSumBound : ∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, X q * h.normalizedPrimeLogWeight q ≤ nodeStepDegreeBound h (2 + 2 * max hTransportedIdentity 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.normalizedPrimeLogWeight q =
        ∑ q ∈ s.filter (fun q => ∃ E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k, E.IsNodeFamilyReduction q E'), X q * h.normalizedPrimeLogWeight q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (hCombinedCheckCircuit E _ X fun q hq => ?_).trans (weighted_rank_gain_bound_le_step_bound h E hTransportedIdentity)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 hSecondLevelBound
  have hG : G e = Classical.choose (H2 E e he1 hSecondLevelBound) := by simp only [G, dif_pos (And.intro he1 hSecondLevelBound)]
  have hMajorantSummable := Classical.choose_spec (H2 E e he1 hSecondLevelBound)
  rw [← hG] at hMajorantSummable
  obtain ⟨hRequiredSideCondition, hSaturationErrorWeightedBound, hPointwiseApproximationBound⟩ := hMajorantSummable
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := modified_eval_rank_loss_nonneg h E p q e
    have := hRequiredSideCondition q
    have := hQuantityNonneg q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 hSecondLevelBound s
    have h2 := hSaturationErrorWeightedBound s
    have h3 := hRankGainWeightedSumBound s
    have hb1 := node_step_bound_one_le h hSecondaryRatePos E hHp
    have hBetaCubeAtLeastOne := node_step_bound_one_le h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.normalizedPrimeLogWeight q =
        2 * ∑ q ∈ s, ev e q * h.normalizedPrimeLogWeight q + 2 * ∑ q ∈ s, G e q * h.normalizedPrimeLogWeight q + ∑ q ∈ s, X q * h.normalizedPrimeLogWeight q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have hScaledErrorAndValuationBounds : nodeStepDegreeBound h (2 * c1 + 2 * c2 + (2 + 2 * max hTransportedIdentity 0)) E Hp =
        2 * nodeStepDegreeBound h c1 E Hp + 2 * nodeStepDegreeBound h c2 E Hp + nodeStepDegreeBound h (2 + 2 * max hTransportedIdentity 0) E Hp := by
      simp only [node_step_bound_eq_mul_base]; ring
    rw [hScaledErrorAndValuationBounds]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := point_valuation_dist_le_sqrt_rank_dist h E p hp q E' hE hq e
    have hrel := hPointwiseApproximationBound q E' hE
    have hConstraintRankGainLeTotal : RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e) ≤ X q := by
      have hx : ∃ E'' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k, E.IsNodeFamilyReduction q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := node_family_reduction_unique h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => RankedSubspaceSystem.subspaceRank (E'.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (E.divisorConstrainedLevel e))
        (fun e _ => node_constraint_rank_diff_nonneg h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, hSecondLevelBound⟩)
    simp only [ev]
    linarith

end ShuktaAnalysis.Field.ModifiedNodeEvaluation.NodeEvaluationEstimates
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.ModifiedNodeEvaluation
open Shukta MetricCone CompleteCAT0Space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

def totalAbsSize (c : ℝ) {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (Hp : ℕ) : ℝ :=
  c * ((E.totalWindowRadius : ℝ) + 1) * (∑ v, h.numberFieldFiltrationDegree (E.z v) +
    ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) + ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp)

/-- Every relevant modified evaluation step has bounded negative degree and a nonnegative local reduction error majorant with bounded weighted sum. -/
theorem exists_modified_eval_step_bounds : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → LiftedFiltration L → ℝ, ∀ j < 2 * E.totalWindowRadius, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ q ∈ s, ε j q * h.normalizedPrimeLogWeight q ≤ totalAbsSize h c E Hp) ∧
      -h.normalizedLevelObjective ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)) ≤ totalAbsSize h c E Hp ∧
      ∀ (q : LiftedFiltration L) (E' : PolynomialFiltrations.DivisorFiltrationData (h.A.res q.1.P).M k), E.IsNodeFamilyReduction q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ContinuousValuedLattice.valuationDistance ((h.res q).red ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j)))
          ((E'.divisorFiltration.evaluationFiber (q.1.ι p.1, q.1.ι p.2)).step (E.totalWindowRadius - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := NodeEvaluationEstimates.exists_node_pullback_degree_bound h
  obtain ⟨c2, hSecondaryRatePos, H2⟩ := NodeEvaluationEstimates.exists_shifted_node_degree_bound h
  obtain ⟨hTransportedIdentity, hc3, hCombinedCheckCircuit⟩ := NodeEvaluationEstimates.exists_saturated_node_degree_bound h
  obtain ⟨fourCycleCellLabels, hProfileCoeffUpperBound, hUniformStepEstimate⟩ := NodeEvaluationEstimates.exists_eval_image_degree_bound h
  obtain ⟨shiftedCellLabel, hErrorScaleNonneg, hEvaluationReductionErrorEstimate⟩ := NodeEvaluationEstimates.card_mul_inv_T_pow_five_le h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + hTransportedIdentity + fourCycleCellLabels + shiftedCellLabel, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := hEvaluationReductionErrorEstimate E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have hSecondLevelBound : j + 1 ≤ 2 * E.totalWindowRadius := by omega
  obtain ⟨hε0, hErrorSqRelation, hStepErrorAtReducedNode⟩ := hε (j + 1) he1 hSecondLevelBound
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have hPrimaryStepRepresentation := NodeEvaluationEstimates.modified_eval_step_eq_saturated_image E.toDivisorFiltrationData hq j
  have hlb : ∀ c, totalAbsSize h c E Hp = NodeEvaluationEstimates.nodeStepDegreeBound h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (hErrorSqRelation s).trans (NodeEvaluationEstimates.node_step_bound_mono_constant h ?_ E hHp)
    linarith
  · rw [hPrimaryStepRepresentation, hlb]
    have g1 := H1 E (j + 1) he1 hSecondLevelBound
    have g2 := H2 E (j + 1) he1 hSecondLevelBound
    have hFiberwiseKeyValidity := hCombinedCheckCircuit E (j + 1) he1 hSecondLevelBound
    have hSpecializedComparison := hUniformStepEstimate E p Hp hp hHp hp1 hp2 (j + 1) he1 hSecondLevelBound
    have two_mul_denom_lt_pow := NodeEvaluationEstimates.node_step_bound_one_le h hSecondaryRatePos E hHp
    have first_block_card_le_two_pow_time := NodeEvaluationEstimates.node_step_bound_one_le h hc3 E hHp
    have val_table_size_le_pow := NodeEvaluationEstimates.pullback_bound_mul_le_node_step_bound h (c := c1) E hHp
    have hAggregateEquality : (0 : ℝ) ≤ 2 * (E.totalWindowRadius : ℝ) + 1 := by positivity
    have hSecondDualImage : (2 * (E.totalWindowRadius : ℝ) + 1) * -h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) ≤ (2 * (E.totalWindowRadius : ℝ) + 1) * NodeEvaluationEstimates.nodePullbackDegreeBound h c1 E :=
      mul_le_mul_of_nonneg_left g1 hAggregateEquality
    have hsum : NodeEvaluationEstimates.nodeStepDegreeBound h (2 * max 1 c1) E Hp + NodeEvaluationEstimates.nodeStepDegreeBound h c2 E Hp + NodeEvaluationEstimates.nodeStepDegreeBound h hTransportedIdentity E Hp +
        NodeEvaluationEstimates.nodeStepDegreeBound h fourCycleCellLabels E Hp + NodeEvaluationEstimates.nodeStepDegreeBound h shiftedCellLabel E Hp =
        NodeEvaluationEstimates.nodeStepDegreeBound h (2 * max 1 c1 + c2 + hTransportedIdentity + fourCycleCellLabels + shiftedCellLabel) E Hp := by
      simp only [NodeEvaluationEstimates.node_step_bound_add]
    have setup_cost_le_two_pow_time : 0 ≤ NodeEvaluationEstimates.nodeStepDegreeBound h shiftedCellLabel E Hp := by
      rw [NodeEvaluationEstimates.node_step_bound_eq_mul_base]
      have := NodeEvaluationEstimates.node_height_degree_base_nonneg h E hHp
      have : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have hScaledReferenceCompatible : E'.totalWindowRadius = E.totalWindowRadius := by
      unfold PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius
      rw [hE.2.2]
    have hOppositeStepsCentral := NodeEvaluationEstimates.modified_eval_step_eq_saturated_image E' hq' j
    rw [hScaledReferenceCompatible] at hOppositeStepsCentral
    rw [hPrimaryStepRepresentation, hOppositeStepsCentral]
    exact hStepErrorAtReducedNode q E' hE hq'

end ShuktaAnalysis.Field.ModifiedNodeEvaluation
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

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The modified node evaluation degree and its weighted reduction error satisfy the uniform estimate for sufficiently large constants. -/
theorem exists_node_evaluation_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasNodeEvaluationDegreeBound fieldConstant := by
  obtain ⟨c1, hc1, hUniformWitnessBound⟩ := ModifiedNodeEvaluation.exists_modified_eval_step_bounds h
  refine ⟨2 * c1, fun fieldConstant data_const_le_T => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := hUniformWitnessBound E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hZeroCondition : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hQuantityNonneg : 0 ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) +
      ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) := Finset.sum_nonneg fun v _ => h.number_field_filtration_degree_nonneg (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have hNormOrOrbitWitness : ((2 * E.totalWindowRadius : ℕ) : ℝ) * ModifiedNodeEvaluation.totalAbsSize h c1 E Hp ≤ h.nodeEvaluationDegreeMajorant fieldConstant E Hp := by
    unfold ModifiedNodeEvaluation.totalAbsSize NumberFieldLocalShuktaData.nodeEvaluationDegreeMajorant
    set X := ∑ v, h.numberFieldFiltrationDegree (E.z v) + ((E.totalWindowRadius : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) +
      ((E.totalWindowRadius : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ fieldConstant := data_const_le_T
    have hn : (0 : ℝ) ≤ ((E.totalWindowRadius : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) hQuantityNonneg
    have hcast : ((2 * E.totalWindowRadius : ℕ) : ℝ) = 2 * (E.totalWindowRadius : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.totalWindowRadius : ℝ) * (c1 * ((E.totalWindowRadius : ℝ) + 1) * X) ≤ 2 * c1 * (((E.totalWindowRadius : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) + 1)) hQuantityNonneg
      nlinarith
    calc 2 * (E.totalWindowRadius : ℝ) * (c1 * ((E.totalWindowRadius : ℝ) + 1) * X) ≤ 2 * c1 * (((E.totalWindowRadius : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ fieldConstant * (((E.totalWindowRadius : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = fieldConstant * ((E.totalWindowRadius : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨ModifiedNodeEvaluation.modified_evaluation_finitely_generated h E p hp, ?_, ?_⟩
  · rw [ModifiedNodeEvaluation.modified_eval_degree_eq_step_sum h E hP]
    refine le_trans ?_ hNormOrOrbitWitness
    calc ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))).step (E.totalWindowRadius - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.totalWindowRadius), ModifiedNodeEvaluation.totalAbsSize h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.totalWindowRadius : ℕ) : ℝ) * ModifiedNodeEvaluation.totalAbsSize h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.totalWindowRadius), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ hNormOrOrbitWitness
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.totalWindowRadius), ε j q) * h.normalizedPrimeLogWeight q
          = ∑ j ∈ Finset.range (2 * E.totalWindowRadius), ∑ q ∈ s, ε j q * h.normalizedPrimeLogWeight q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.totalWindowRadius), ModifiedNodeEvaluation.totalAbsSize h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.totalWindowRadius : ℕ) : ℝ) * ModifiedNodeEvaluation.totalAbsSize h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (ModifiedNodeEvaluation.modified_eval_red_dist_sq_le_step_sum h E p q E' hE hq) ?_
      have hFourRadiusNonneg : (0 : ℝ) ≤ 4 * E.totalWindowRadius := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hFourRadiusNonneg
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

def fiberField (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.normalizedLevelObjective S + ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (ValuedFiltration.unitStep ((h.res p).red S)) (u p)

end ShuktaAnalysis.Field.AdjustedGridDegrees
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space

/-- A filtration's lower and upper support bounds give two-sided estimates on the pairing change under inclusion of unit subspaces. -/
theorem step_pairing_gap_between_slope_bounds {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (u : ValuedFiltration 𝔏) {lo hi : ℝ} (hPositiveMultiplicity : 0 ≤ lo) (hEndpointsOrdered : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (ValuedFiltration.unitStep B) u - conePairing (ValuedFiltration.unitStep A) u ∧
      conePairing (ValuedFiltration.unitStep B) u - conePairing (ValuedFiltration.unitStep A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a =>
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint : Integrable g := (ValuedFiltration.integrable_centered_val_inf_step B u).sub (ValuedFiltration.integrable_centered_val_inf_step A u)
  have heq : conePairing (ValuedFiltration.unitStep B) u - conePairing (ValuedFiltration.unitStep A) u = ∫ a, g a := by
    rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf, ValuedFiltration.pairing_unit_step_eq_integral_val_inf,
      ← integral_sub (ValuedFiltration.integrable_centered_val_inf_step B u) (ValuedFiltration.integrable_centered_val_inf_step A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha => top_unique (hlo ▸ u.anti ha)
  have hmono : ∀ a, 0 ≤ val (B ⊓ u.step a) - val (A ⊓ u.step a) := fun a =>
    sub_nonneg.2 (ValuedFiltration.val_le_val_of_le (inf_le_inf_right _ hAB))
  have hle : ∀ a, val (B ⊓ u.step a) - val (A ⊓ u.step a) ≤ D := fun a => by
    have := ContinuousValuedLattice.val_inf_increment_le (u.step a) hAB
    rw [inf_comm (u.step a) B, inf_comm (u.step a) A] at this
    exact this
  have hind : ∀ c : ℝ, Integrable ((Ioc (0 : ℝ) c).indicator fun _ => D) := fun c =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have rayClassCharacterData : ∀ c : ℝ, 0 ≤ c → ∫ a, (Ioc (0 : ℝ) c).indicator (fun _ => D) a = c * D := fun c hc => by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hc]
  refine ⟨?_, ?_⟩
  · rw [heq, ← rayClassCharacterData lo hPositiveMultiplicity]
    refine integral_mono (hind lo) hint fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hPositiveMultiplicity)
      have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ lo
      · have hs := htop a h1
        have hmem : a ∈ Ioc (0 : ℝ) lo := ⟨lt_of_not_ge h0, h1⟩
        simp [g, indicator_of_mem hmem, h0, hs, D]
      · have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => h1 h.2
        rw [indicator_of_notMem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hmono a
  · rw [heq, ← rayClassCharacterData hi (hPositiveMultiplicity.trans hEndpointsOrdered)]
    refine integral_mono hint (hind hi) fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hPositiveMultiplicity)
      have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ hi
      · have hmem : a ∈ Ioc (0 : ℝ) hi := ⟨lt_of_not_ge h0, h1⟩
        rw [indicator_of_mem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hle a
      · have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => h1 h.2
        have hs := hhi a (lt_of_not_ge h1)
        rw [indicator_of_notMem hmem]
        simp [g, h0, hs]

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space
open Set

/-- Bounds the cone-pairing difference for nested subspaces by their valuation difference times the two filtration support endpoints. -/
theorem step_pairing_gap_bounds_signed {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (u : ValuedFiltration 𝔏) {lo hi : ℝ} (hEndpointsOrdered : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (ValuedFiltration.unitStep B) u - conePairing (ValuedFiltration.unitStep A) u ∧
      conePairing (ValuedFiltration.unitStep B) u - conePairing (ValuedFiltration.unitStep A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.translateLevels (-lo)).step 0 = ⊤ := by rw [ValuedFiltration.step_translate_levels]; simpa using hlo
  have hSubgradBound : ∀ a, hi - lo < a → (u.translateLevels (-lo)).step a = ⊥ := fun a ha => by
    rw [ValuedFiltration.step_translate_levels]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := ShuktaAnalysis.Field.step_pairing_gap_between_slope_bounds (u.translateLevels (-lo)) le_rfl (by linarith) hs0 hSubgradBound hAB
  rw [ValuedFiltration.pairing_translate_right, ValuedFiltration.pairing_translate_right, ValuedFiltration.slope_moment_unit_step, ValuedFiltration.slope_moment_unit_step] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end ShuktaAnalysis.Field.AdjustedGridDegrees
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace FiniteJoinDefects

theorem direct_sum_map_fold_eq_sup {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.degree_direct_sum_of_generated B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [ShiftedLatticeCompletion.direct_sum_eq_sup_row_embeddings, SubspaceSystem.Sub.subspace_map_sup, SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem to_field_int_fold_matrix {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toshiftedReference (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem local_join_defect_eq_fold_matrix_defect {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : RankedSubspaceSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.localJoinDefect S S' = B.matrixDefectLogSum (toshiftedReference (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.degree_direct_sum_of_generated S') := by
  unfold PrimeLocalScalarExtension.localJoinDefect PrimeLocalScalarExtension.matrixDefectLogSum PrimeLocalScalarExtension.ofComparison
  rw [to_field_int_fold_matrix, direct_sum_map_fold_eq_sup, B.localization_preserves_direct_sum, B.iso_map, OrderIso.apply_symm_apply,
    direct_sum_map_fold_eq_sup]

theorem reindexingPermutationMatrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    reindexingPermutationMatrix ℚ f * reindexingPermutationMatrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexingPermutationMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section RestrictionOfScalarsMatrices
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem restrict_scalars_reindex_inl : restrictScalarsMatrix b (reindexMatrix L (Sum.inl : κ → κ ⊕ κ')) =
    reindexMatrix ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply]
    · simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix]
  · intro x _ hx
    simp [reindexMatrix, hx]
  · simp

theorem restrict_scalars_reindex_inr : restrictScalarsMatrix b (reindexMatrix L (Sum.inr : κ' → κ ⊕ κ')) =
    reindexMatrix ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [restrictScalarsMatrix, reindexMatrix, reindexingPermutationMatrix, Finsupp.single_apply]
  · intro x _ hx
    simp [reindexMatrix, hx]
  · simp

end RestrictionOfScalarsMatrices

theorem restrict_scalars_int_fold_matrix {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    restrictScalarsMatrix ω (toshiftedReference (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [restrictScalarsMatrix, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [restrictScalarsMatrix, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [restrictScalarsMatrix, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [restrictScalarsMatrix, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrict_subspace_direct_sum_eq (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.degree_direct_sum_of_generated S') =
      ArithmeticShukta.reindexShuktaSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticShukta.shuktaSubspaceDirectSum (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticShukta.reindexShuktaSubspace, ArithmeticShukta.shuktaSubspaceDirectSum]
  rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (s := reindexingPermutationMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using reindexingPermutationMatrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (reindexingPermutationMatrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, map_inf, h.restriction_embedding_comap, h.restriction_embedding_comap, SubspaceSystem.Sub.subspace_pullback_inf, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
    SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, restrict_scalars_reindex_inl, restrict_scalars_reindex_inr]

theorem map_int_cast_fold_matrix_to_residue {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toshiftedReference (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem local_join_defect_ne_top_of_generated (h : NumberFieldLocalShuktaData L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') (p : LiftedFiltration L) : (h.unitPaddedProduct p).localJoinDefect S S' ≠ ∞ := by
  classical
  have hX : h.A.IsGeneratedSubspace (ArithmeticShukta.shuktaSubspaceDirectSum (h.e κ S) (h.e κ S')) := ArithmeticShukta.isGeneratedSubspace_direct_sum (h.is_generated_restriction_image S hS) (h.is_generated_restriction_image S' hS')
  have hfin : h.A.matrixDefectLogSumENNReal (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (ArithmeticShukta.shuktaSubspaceDirectSum (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.localMatrixDefectENNReal p.1.P (restrictScalarsMatrix h.ω (toshiftedReference (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.degree_direct_sum_of_generated S')) =
        h.A.localMatrixDefectENNReal p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (ArithmeticShukta.shuktaSubspaceDirectSum (h.e κ S) (h.e κ S')) := by
    rw [restrict_subspace_direct_sum_eq, restrict_scalars_int_fold_matrix]
    exact ArithmeticShukta.localMatrixDefect_submatrix_reindex p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.sum_local_defects_le_rational_defect p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toshiftedReference (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.degree_direct_sum_of_generated S')
  rw [Finset.sum_singleton, hA] at hle
  rw [local_join_defect_eq_fold_matrix_defect]
  exact ne_top_of_le_ne_top (ArithmeticShukta.localMatrixDefect_ne_top_of_logSum p.1.P hfin) hle

end FiniteJoinDefects
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped ENNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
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

theorem local_subspace_map_inf (S S' : M.Sub κ) : B.localSubspaceOrderHom (S ⊓ S') = B.localSubspaceOrderHom S ⊓ B.localSubspaceOrderHom S' := by
  classical
  have h := B.localization_inf_comap (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, SubspaceSystem.Sub.subspace_pullback_one] using h

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field.AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace LocalJoinDefectCorrections

/-- The local point pairing satisfies the join-meet inequality up to the local join defect. -/
theorem local_point_pairing_sup_inf_bound (ν : h.PrimeLocalPointFamily) (p : LiftedFiltration L) {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1 + (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S') (ν.n p).pt.1 -
        ((h.unitPaddedProduct p).localJoinDefect S S').toReal ≤
      (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊔ S')) (ν.n p).pt.1 +
        (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := FiniteJoinDefects.local_join_defect_ne_top_of_generated h S S' hS hS' p
  have hMeetFormula : (h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊓ S') = (h.toPlaceEmbedding p).localSubspaceOrderHom S ⊓ (h.toPlaceEmbedding p).localSubspaceOrderHom S' := (h.unitPaddedProduct p).local_subspace_map_inf S S'
  rw [hMeetFormula]
  exact ClosedSubspaceSystem.lattice_degree_add_le_of_sup_le ((h.unitPaddedProduct p).local_image_pure_and_rank_eq S).1 ((h.unitPaddedProduct p).local_image_pure_and_rank_eq S').1 ((h.unitPaddedProduct p).local_image_pure_and_rank_eq (S ⊔ S')).1
    (sup_le ((h.unitPaddedProduct p).localSubspaceOrderHom.mono le_sup_left) ((h.unitPaddedProduct p).localSubspaceOrderHom.mono le_sup_right)) hfin (ν.n p).pt.2

/-- The valuation gap between the reduced join and the join of the reductions is bounded by the local join defect. -/
theorem reduced_join_val_gap_le_join_defect (p : LiftedFiltration L) {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.unitPaddedProduct p).localJoinDefect S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).reduction_rel_le_local_matrix_defect (toshiftedReference (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.degree_direct_sum_of_generated S')
  rw [FiniteJoinDefects.to_field_int_fold_matrix, FiniteJoinDefects.direct_sum_map_fold_eq_sup, (h.res p).reduction_preserves_direct_sum,
    FiniteJoinDefects.map_int_cast_fold_matrix_to_residue, FiniteJoinDefects.direct_sum_map_fold_eq_sup, ← FiniteJoinDefects.local_join_defect_eq_fold_matrix_defect] at hc
  have ht := ENNReal.toReal_mono (FiniteJoinDefects.local_join_defect_ne_top_of_generated h S S' hS hS' p) hc
  rw [RankedSubspaceSystem.rel_toReal_eq_lattice_rel] at ht
  unfold ContinuousValuedLattice.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem pairing_box_two_smul_formula (p : LiftedFiltration L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    conePairing (ValuedFiltration.unitStep ((h.res p).red S)) u + conePairing (ValuedFiltration.unitStep ((h.res p).red S')) u - ((h.unitPaddedProduct p).localJoinDefect S S').toReal ≤
      conePairing (ValuedFiltration.unitStep ((h.res p).red (S ⊔ S'))) u + conePairing (ValuedFiltration.unitStep ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨one_le_index1, -⟩ := step_pairing_gap_bounds_signed u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, three_le_two_pow_i1⟩ := step_pairing_gap_bounds_signed u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have hScaledPrimeConv := ValuedFiltration.pairing_unit_step_supermodular u ((h.res p).red S) ((h.res p).red S')
  have m1 := ContinuousValuedLattice.val_sup_add_val_inf ((h.res p).red S) ((h.res p).red S')
  have hAuxiliaryIdentity : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [RankedSubspaceSystem.lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank]
    exact RankedSubspaceSystem.subspace_rank_modular S S'
  have hγ := reduced_join_val_gap_le_join_defect h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at three_le_two_pow_i1
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end LocalJoinDefectCorrections

/-- The locally adjusted step degree satisfies the join-meet inequality up to four when the correction filtrations are centered and have support width one. -/
theorem adjusted_step_degree_sup_inf (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : LiftedFiltration L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.IsGeneratedSubspace S) (hS' : h.W.IsGeneratedSubspace S') :
    fiberField h ν s u S + fiberField h ν s u S' - 4 ≤ fiberField h ν s u (S ⊔ S') + fiberField h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : LiftedFiltration L, 0 ≤ h.normalizedPrimeLogWeight p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have hWitnessQuantitativeBound := NumberFieldLocalShuktaData.field_degree_sup_inf_with_local_defect h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at hWitnessQuantitativeBound
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hWitnessQuantitativeBound
  have h1 : ∑ p ∈ ν.supp, (h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1 +
        h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊔ S')) (ν.n p).pt.1 +
        h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (S ⊓ S')) (ν.n p).pt.1 +
        h.normalizedPrimeLogWeight p * ((h.unitPaddedProduct p).localJoinDefect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (LocalJoinDefectCorrections.local_point_pairing_sup_inf_bound h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.normalizedPrimeLogWeight p * conePairing (ValuedFiltration.unitStep ((h.res p).red S)) (u p) +
        h.normalizedPrimeLogWeight p * conePairing (ValuedFiltration.unitStep ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.normalizedPrimeLogWeight p * conePairing (ValuedFiltration.unitStep ((h.res p).red (S ⊔ S'))) (u p) +
        h.normalizedPrimeLogWeight p * conePairing (ValuedFiltration.unitStep ((h.res p).red (S ⊓ S'))) (u p) +
        h.normalizedPrimeLogWeight p * ((h.unitPaddedProduct p).localJoinDefect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (LocalJoinDefectCorrections.pairing_box_two_smul_formula h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold fiberField
  linarith

end ShuktaAnalysis.Field.AdjustedGridDegrees
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- The integral of the adjusted step degree equals the negative adjusted filtration degree plus the weighted residue pairings. -/
theorem integral_adjusted_step_degree_eq (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) :
    ∫ a, fiberField h ν s u (y.step a) = -h.localPointAdjustedFiltrationDegree ν y + ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (y.step a)) (ν.n p).pt.1 := fun p =>
    ValuedFiltration.integrable_apply_step_of_finite_range hfin (fun S => (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom S) (ν.n p).pt.1)
      (by rw [FiltrationLift.local_subspace_map_bot]; exact ClosedSubspaceSystem.lattice_degree_bot (ν.n p).pt.2)
      (by rw [FiltrationLift.local_subspace_map_top, ClosedSubspaceSystem.SaturatedLatticeEmbedding.lattice_degree_origin_eq_degree_defect (ν.n p).pt.2]; exact ν.integerMatrixDegreeDefect p)
  have hPrimaryStepRepresentation : ∀ p a, (h.reduceFiltration p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration, ValuedFiltration.step_map_valuation_preserving]
  have hip : ∀ p, Integrable fun a => conePairing (ValuedFiltration.unitStep ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [hPrimaryStepRepresentation, hIntegratedFormula] using ValuedFiltration.integrable_centered_weighted_tail (h.reduceFiltration p y) (u p)
  have hReducedPairingIntegral : ∀ p, conePairing (h.reduceFiltration p y) (u p) = ∫ a, conePairing (ValuedFiltration.unitStep ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [ValuedFiltration.pairing_eq_integral_centered_step]; simp [hPrimaryStepRepresentation, hIntegratedFormula]
  have hLocalPairingIntegral : ∀ p, (h.toPlaceEmbedding p).b y (ν.n p) =
      ∫ a, (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.toPlaceEmbedding p).busemann_eq_integral_on_degree_zero y hfin _ (ν.integerMatrixDegreeDefect p)
  have hd := Ext.integrable_field_degree_steps h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.normalizedPrimeLogWeight p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.normalizedPrimeLogWeight p)
  have hChosenWitnessMem : Integrable fun a => h.normalizedLevelObjective (y.step a) +
      ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [fiberField]
  rw [integral_add hChosenWitnessMem hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.normalizedPrimeLogWeight p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.normalizedPrimeLogWeight p)]
  simp only [integral_const_mul, ← hLocalPairingIntegral, ← hReducedPairingIntegral, NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, Ext.numberFieldFiltrationDegree]
  ring

end ShuktaAnalysis.Field.AdjustedGridDegrees
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space

/-- The integral of a function vanishing at top and bottom over bounded grid steps equals the mesh times its finite grid sum. -/
theorem integral_steps_eq_grid_sum {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : ValuedFiltration 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : IsBoundedGridFiltration y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, hLeftGridStepRecovery⟩ := Shukta.IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  have hFunctionEquality : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (Shukta.IsBoundedGridFiltration.step_eq_at_grid_ceil my a)
  rw [hFunctionEquality]
  refine Shukta.integral_ceil_eq_mesh_mul_sum hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hLeftGridStepRecovery]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

/-- The integral over the convolution steps of bounded grid filtrations is the mesh times a finite sum over discrete convolution steps. -/
theorem integral_box_steps_eq_grid_conv_sum {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : ValuedFiltration 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : IsBoundedGridFiltration y δ R) (hGridBound : IsBoundedGridFiltration z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (Shukta.DiscreteLatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, hLeftGridStepRecovery⟩ := Shukta.IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨integerNodeProjectiveConv, hRightGridStepRecovery⟩ := Shukta.IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ hGridBound (le_refl ⌊R / δ⌋₊)
  have hFunctionEquality : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (Shukta.DiscreteLatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (Shukta.IsBoundedGridFiltration.box_step_eq_int_convolution hδ my hGridBound c)
  rw [hFunctionEquality]
  refine Shukta.integral_ceil_eq_mesh_mul_sum hδ (fun i : ℤ => χ (Shukta.DiscreteLatticeConvolution.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have hCriticalValueCondition : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hRightGridStepRecovery]
      exact integerNodeProjectiveConv.anti (by omega)
    have h1 : Shukta.DiscreteLatticeConvolution.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := Shukta.DiscreteLatticeConvolution.inf_le_bounded_int_convolution hY integerNodeProjectiveConv.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [hLeftGridStepRecovery, hCriticalValueCondition, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [Shukta.DiscreteLatticeConvolution.int_convolution_eq_bot_of_large_index integerNodeProjectiveConv hi, hbot]

/-- A join-meet inequality with error on a sublattice gives an integral convolution inequality for bounded grid filtrations. -/
theorem integral_box_supermodularity_bound {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : ValuedFiltration 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (hMeshLeRadius : δ ≤ R)
    (my : IsBoundedGridFiltration y δ R) (hGridBound : IsBoundedGridFiltration z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr hMeshLeRadius
  obtain ⟨q, hq, hqb⟩ := Shukta.exists_dyadic_length_log_bound hx
  obtain ⟨hY, hLeftGridStepRecovery⟩ := Shukta.IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨integerNodeProjectiveConv, hRightGridStepRecovery⟩ := Shukta.IsBoundedGridFiltration.bounded_int_steps_and_left_eq_top hδ hGridBound (le_refl ⌊R / δ⌋₊)
  have hNormEstimate := Shukta.DiscreteLatticeConvolution.int_convolution_sum_lower_bound hY integerNodeProjectiveConv hq (hLeftGridStepRecovery.trans hRightGridStepRecovery.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at hNormEstimate
  beta_reduce at hNormEstimate
  rw [integral_steps_eq_grid_sum χ hbot htop hδ my, integral_steps_eq_grid_sum χ hbot htop hδ hGridBound,
    integral_box_steps_eq_grid_conv_sum χ hbot htop hδ my hGridBound]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have hAdelicStarBound : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left hNormEstimate hδ.le
  have h5 := mul_le_mul_of_nonneg_left hAdelicStarBound he
  nlinarith [h4, h5]

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.AdjustedGridDegrees
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

namespace GridBoxPairingTest

theorem adjusted_step_degree_bot (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F) :
    fiberField h ν s u ⊥ = 0 := by
  have hr : ∀ p : LiftedFiltration L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (by
      rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, (h.res p).reduction_preserves_rank, RankedSubspaceSystem.subspace_rank_bot])
  simp [fiberField, h.field_degree_bot_eq_zero, FiltrationLift.local_subspace_map_bot, hr, ValuedFiltration.unit_step_bot_eq_zero, ClosedSubspaceSystem.lattice_degree_bot (ν.n _).pt.2]

theorem adjusted_step_degree_top_of_centered (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)
    (hIntegratedFormula : ∀ p, (u p).slopeMoment = 0) : fiberField h ν s u ⊤ = 0 := by
  have hb : ∀ p : LiftedFiltration L, (h.toPlaceEmbedding p).T.latticeDegree ((h.toPlaceEmbedding p).localSubspaceOrderHom ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := ClosedSubspaceSystem.lattice_degree_base_pow (ι := Unit) (ν.n p).pt.2
    have h2 := ν.integerMatrixDegreeDefect p
    simp only [FiltrationLift.integerMatrixDegreeDefect] at h2
    have hPowerOrMembershipBound : SubspaceSystem.Sub.pow Unit (h.toPlaceEmbedding p).T.o = (h.toPlaceEmbedding p).T.o := SubspaceSystem.Sub.ext fun x => by
      rw [SubspaceSystem.Sub.mem_subspace_coordinate_power]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [FiltrationLift.local_subspace_map_top]
    rw [hPowerOrMembershipBound] at h1
    simpa [h2] using h1
  simp [fiberField, h.field_degree_top_eq_zero, hb, (h.res _).red_top_eq_top, ValuedFiltration.unit_step_top_eq_const_one, ValuedFiltration.pairing_const_eq_mul_moment, hIntegratedFormula]

theorem residue_unit_total_valuation_eq_one (p : LiftedFiltration L) : totalValuation ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact (h.A.res p.1.P).mass

theorem pairing_center_right_eq_sub_mean {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (hm : totalValuation 𝔏 = 1) (x B : ValuedFiltration 𝔏) :
    conePairing x B.centerBySlopeMoment = conePairing x B - x.slopeMoment * B.slopeMoment := by
  have h1 := ValuedFiltration.centered_innerProd_eq_sub_means hm x B.centerBySlopeMoment
  have h2 := ValuedFiltration.centered_innerProd_eq_sub_means hm x B
  rw [ValuedFiltration.centered_idem hm, ValuedFiltration.centered_mean_eq_zero hm, mul_zero, sub_zero] at h1
  linarith

theorem pairing_center_both_eq_center_right {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (hm : totalValuation 𝔏 = 1) (x B : ValuedFiltration 𝔏) :
    conePairing x.centerBySlopeMoment B.centerBySlopeMoment = conePairing x B.centerBySlopeMoment := by
  have h1 := ValuedFiltration.centered_innerProd_eq_sub_means hm x B.centerBySlopeMoment
  rw [ValuedFiltration.centered_idem hm, ValuedFiltration.centered_mean_eq_zero hm, mul_zero, sub_zero] at h1
  exact h1

/-- The squared norm of a centered convolution equals the sum of its pairings with the two input filtrations. -/
theorem centered_box_norm_sq_eq_pairing_sum {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (hm : totalValuation 𝔏 = 1) (x y : ValuedFiltration 𝔏) :
    radialNorm (x ⊞₂ y).centerBySlopeMoment ^ 2 = conePairing x (x ⊞₂ y).centerBySlopeMoment + conePairing y (x ⊞₂ y).centerBySlopeMoment := by
  rw [pairing_center_right_eq_sub_mean hm, pairing_center_right_eq_sub_mean hm, ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, FiltrationUltralimitTheory.radial_norm_box_sq_eq_pairing_sum, ValuedFiltration.slope_moment_box_add,
    cone_pairing_comm x, cone_pairing_comm y]
  ring

def scaledBlockComparison (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem coe_grid_box_scale {R : ℝ} (hR : 0 < R) : (scaledBlockComparison R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

/-- Centering and scaling a filtration with slopes in the doubled radius interval gives support width at most one. -/
theorem scaled_center_support_width_one {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {B : ValuedFiltration 𝔏} {R : ℝ} (hR : 0 < R) (hB : HasBoundedSlopeRange B (R + R)) :
    (scaledBlockComparison R • B.centerBySlopeMoment).step ((-(2 * R) - B.slopeMoment) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.slopeMoment) / (4 * R) + 1 < a → (scaledBlockComparison R • B.centerBySlopeMoment).step a = ⊥ := by
  unfold HasBoundedSlopeRange at hB
  obtain ⟨hB1, hRelTendstoZero⟩ := hB
  have hSideCondition : scaledBlockComparison R ≠ 0 := by
    intro h0
    have h1 := coe_grid_box_scale hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have hPrimaryStepRepresentation : ∀ a, (scaledBlockComparison R • B.centerBySlopeMoment).step a = B.step (a * (4 * R) + B.slopeMoment) := fun a => by
    rw [ValuedFiltration.smul_filtration_step hSideCondition, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.step_translate_levels, coe_grid_box_scale hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [hPrimaryStepRepresentation]
    have he : (-(2 * R) - B.slopeMoment) / (4 * R) * (4 * R) + B.slopeMoment = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [hPrimaryStepRepresentation]
    apply hRelTendstoZero
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

/-- The centered convolution of the two reduced filtrations, scaled by the reciprocal of four times the radius. -/
def gridBoxPairingTestFiltration (y z : h.W.M.F) (R : ℝ) (p : LiftedFiltration L) : (h.A.res p.1.P).M.F :=
  scaledBlockComparison R • (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).centerBySlopeMoment

theorem grid_box_defect_pairing_formula (p : LiftedFiltration L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.gridBoxReductionDefect p y z R = conePairing (h.reduceFiltration p y) (gridBoxPairingTestFiltration h y z R p) + conePairing (h.reduceFiltration p z) (gridBoxPairingTestFiltration h y z R p) -
      conePairing (h.reduceFiltration p (y ⊞₂ z)) (gridBoxPairingTestFiltration h y z R p) := by
  have hm := residue_unit_total_valuation_eq_one h p
  unfold NumberFieldLocalShuktaData.gridBoxReductionDefect gridBoxPairingTestFiltration
  rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_smul_right, coe_grid_box_scale hR, pairing_center_both_eq_center_right hm, centered_box_norm_sq_eq_pairing_sum hm]
  rw [div_eq_mul_inv]; ring

end GridBoxPairingTest

theorem degreeComparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasGridBoxDefectLowerBound fieldConstant := by
  refine ⟨96, fun fieldConstant data_const_le_T => ?_⟩
  intro y z δ R hδ hMeshLeRadius hLeftFiltrationGenerated hRightFiltrationGenerated my hGridBound ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ hMeshLeRadius
  have hIntegratedFormula : ∀ p, (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R p).slopeMoment = 0 := fun p => by
    unfold GridBoxPairingTest.gridBoxPairingTestFiltration
    rw [ValuedFiltration.slope_moment_smul, ValuedFiltration.centered_mean_eq_zero (GridBoxPairingTest.residue_unit_total_valuation_eq_one h p), mul_zero]
  have hStepDegreeIntegrable : HasBoundedSlopeRange y R := by unfold HasBoundedSlopeRange; exact ⟨my.2.1, my.2.2⟩
  have hRightBoundedSlopes : HasBoundedSlopeRange z R := by unfold HasBoundedSlopeRange; exact ⟨hGridBound.2.1, hGridBound.2.2⟩
  have hLocalSlopeSupportBounds := fun p : LiftedFiltration L => GridBoxPairingTest.scaled_center_support_width_one hR
    (HasBoundedSlopeRange.box ((NumberFieldLocalShuktaData.rational_filtration_norm_bound h p (y := y) (δ := δ) (R := R)).1 hStepDegreeIntegrable)
      ((NumberFieldLocalShuktaData.rational_filtration_norm_bound h p (y := z) (δ := δ) (R := R)).1 hRightBoundedSlopes))
  have hsup : ∀ S ∈ {S | h.W.IsGeneratedSubspace S}, ∀ S' ∈ {S | h.W.IsGeneratedSubspace S},
      fiberField h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R) S + fiberField h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R) S' - 4 ≤
        fiberField h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R) (S ⊔ S') + fiberField h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R) (S ⊓ S') :=
    fun S hS S' hS' => adjusted_step_degree_sup_inf h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R) hs
      (fun p => (-(2 * R) - (h.reduceFiltration p y ⊞₂ h.reduceFiltration p z).slopeMoment) / (4 * R)) (fun p => (hLocalSlopeSupportBounds p).1)
      (fun p a ha => (hLocalSlopeSupportBounds p).2 a ha) hIntegratedFormula hS hS'
  have hIntegratedJoinMeetEstimate := ShuktaAnalysis.Field.integral_box_supermodularity_bound (fiberField h ν s (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R)) {S | h.W.IsGeneratedSubspace S}
    (fun a ha b hb => SubspaceSystem.IsGeneratedSubspace.sup ha hb) (fun a ha b hb => SubspaceSystem.IsGeneratedSubspace.inf ha hb)
    (GridBoxPairingTest.adjusted_step_degree_bot h ν s _) (GridBoxPairingTest.adjusted_step_degree_top_of_centered h ν s _ hIntegratedFormula) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => hLeftFiltrationGenerated.2 a) (fun a => hRightFiltrationGenerated.2 a) hδ hMeshLeRadius my hGridBound
  rw [integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hLeftFiltrationGenerated, integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula hRightFiltrationGenerated,
    integral_adjusted_step_degree_eq h ν s _ hIntegratedFormula (h.pairing_add_inner_le_pairing_box hLeftFiltrationGenerated hRightFiltrationGenerated)] at hIntegratedJoinMeetEstimate
  have hsum : ∑ p ∈ s, h.normalizedPrimeLogWeight p * h.gridBoxReductionDefect p y z R =
      ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p y) (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R p) +
        ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p z) (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R p) -
        ∑ p ∈ s, h.normalizedPrimeLogWeight p * conePairing (h.reduceFiltration p (y ⊞₂ z)) (GridBoxPairingTest.gridBoxPairingTestFiltration h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [GridBoxPairingTest.grid_box_defect_pairing_formula h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ fieldConstant * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right data_const_le_T hl
  rw [hsum]
  nlinarith

end ShuktaAnalysis.Field.AdjustedGridDegrees
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

variable (ν : h.PrimeLocalPointFamily) (s : Finset (LiftedFiltration L)) (u : ∀ p : LiftedFiltration L, (h.A.res p.1.P).M.F)

theorem degreeComparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasGridBoxDefectLowerBound fieldConstant := by
  exact AdjustedGridDegrees.degreeComparison h

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace Ext.ScalarExtendedFiltrations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_basis_index_pos : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem field_extension_preserves_rank (U : h.A.M.Sub Unit) : RankedSubspaceSystem.subspaceRank (h.ext Unit U) = RankedSubspaceSystem.subspaceRank U := by
  have h1 := h.restriction_embedding_rank (h.ext Unit U)
  rw [h.embed_scalar_extension_eq_copies, RankedSubspaceSystem.subspace_rank_product_eq_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_basis_index_pos h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem scalar_extension_unit_top : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.embed_scalar_extension_eq_copies, map_top]
  simp

theorem field_extension_preserves_inf (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies]
  exact (SubspaceSystem.Sub.indexed_subspace_product_inf _ _)

/-- Extends a rational Shukta filtration to the number field system by applying scalar extension to each step. -/
def scalarExtendFiltration (y : h.A.M.F) : h.W.M.F :=
  ValuedFiltration.mapValuationPreserving (h.ext Unit) (fun U => field_extension_preserves_rank h U) (scalar_extension_unit_top h) y

theorem stepFiltration_eq_chainToFiltration (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) : h.W.F x = scalarExtendFiltration h (h.A.F x) :=
  ValuedFiltration.ext (funext fun a => by simp [scalarExtendFiltration, ValuedFiltration.step_map_valuation_preserving, h.extended_realization_step x a hx])

theorem scalar_extend_filtration_discretize (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    scalarExtendFiltration h (y.discretizeLevels δ θ hδ) = (scalarExtendFiltration h y).discretizeLevels δ θ hδ :=
  ValuedFiltration.ext (funext fun a => by simp [scalarExtendFiltration, ValuedFiltration.step_map_valuation_preserving, ValuedFiltration.step_discretize_levels])

theorem scalar_extend_filtration_clip (y : h.A.M.F) (a : ℝ≥0) : scalarExtendFiltration h (y.truncateRange a) = (scalarExtendFiltration h y).truncateRange a :=
  ValuedFiltration.map_valuation_preserving_truncate _ _ _ a y

theorem scalar_extend_filtration_generated {y : h.A.M.F} (hy : h.A.IsFinitelyGeneratedFiltration y) : h.IsFinitelyGeneratedFiltration (scalarExtendFiltration h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (scalarExtendFiltration h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [scalarExtendFiltration, ValuedFiltration.step_map_valuation_preserving]
    rw [this]; exact hy.1.image _
  · simp only [scalarExtendFiltration, ValuedFiltration.step_map_valuation_preserving]
    exact h.is_generated_scalar_extension _ (hy.2 a)

theorem scalar_extend_filtration_degree_eq {y : h.A.M.F} (hy : h.A.IsFinitelyGeneratedFiltration y) : h.numberFieldFiltrationDegree (scalarExtendFiltration h y) = h.deg.D y := by
  simp only [Ext.numberFieldFiltrationDegree, ShuktaDegree.D, scalarExtendFiltration, ValuedFiltration.step_map_valuation_preserving]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.field_degree_scalar_extension_eq _ (hy.2 a))

theorem scalar_extend_filtration_norm_eq (y : h.A.M.F) : radialNorm (scalarExtendFiltration h y) = radialNorm y := by
  have h0 : scalarExtendFiltration h 0 = 0 := ValuedFiltration.map_valuation_preserving_zero _ _ _
  unfold radialNorm
  rw [← h0]
  exact (ValuedFiltration.isometry_map_of_preserves_inf _ _ _ (field_extension_preserves_inf h)).dist_eq y 0

end Ext.ScalarExtendedFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Ext.ScalarExtendedFiltrations in
/-- The discretized and clipped realization has the same degree and equivalent finite generation before and after extension of scalars. -/
theorem discretized_realization_scalar_extend (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.IsFinitelyGeneratedFiltration (((h.W.F x).discretizeLevels δ θ hδ).truncateRange a) ↔ h.A.IsFinitelyGeneratedFiltration (((h.A.F x).discretizeLevels δ θ hδ).truncateRange a)) ∧
      h.numberFieldFiltrationDegree (((h.W.F x).discretizeLevels δ θ hδ).truncateRange a) = h.deg.D (((h.A.F x).discretizeLevels δ θ hδ).truncateRange a) := by
  have hA := (h.degree_bounds_at_two_thousand.discretized_realization_degree_bound x δ θ hδ a hx).1
  have hE : ((h.W.F x).discretizeLevels δ θ hδ).truncateRange a = scalarExtendFiltration h.toExt (((h.A.F x).discretizeLevels δ θ hδ).truncateRange a) := by
    rw [stepFiltration_eq_chainToFiltration h.toExt x hx, scalar_extend_filtration_clip, scalar_extend_filtration_discretize]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => scalar_extend_filtration_generated h.toExt hA⟩, scalar_extend_filtration_degree_eq h.toExt hA⟩

open Ext.ScalarExtendedFiltrations in
theorem vector_realization_norm_eq (x : IndexedPartitionFiltration RichIndex) (hx : x.HasFiniteFiltrationSupport) : radialNorm (h.W.F x) = radialNorm (h.A.F x) := by
  rw [stepFiltration_eq_chainToFiltration h.toExt x hx, scalar_extend_filtration_norm_eq]

/-- The discretized realization degree estimate holds for every constant above a threshold. -/
theorem exists_discretized_realization_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasDiscretizedRealizationDegreeBound2 fieldConstant := by
  refine ⟨2000, fun fieldConstant hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, hProjectiveHeightEstimate⟩ := h.discretized_realization_scalar_extend x hx hδ a
  obtain ⟨hA, hD⟩ := h.degree_bounds_at_two_thousand.discretized_realization_degree_bound x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [hProjectiveHeightEstimate, h.vector_realization_norm_eq x hx]
  have hn : 0 ≤ radialNorm (h.A.F x) + δ := add_nonneg (radial_norm_nonneg _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end NumberFieldLocalShuktaData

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
namespace NodeCoefficientCuts
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Splits a successor-sized finite index into its zero index and the remaining indices. -/
def finSuccUnitSumEquiv (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem field_reindex_perm_mul_inverse {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : reindexingPermutationMatrix L σ * reindexingPermutationMatrix L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexingPermutationMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem reindexed_right_inclusion_eq_mul_X (e : ℕ) :
    reindexingPermutationMatrix L (finSuccUnitSumEquiv e).symm * (rightBlockInclusionMatrix Unit (Fin e)).map (Int.castRingHom L) = PolynomialFiltrations.linearPolynomialMulMatrix (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, reindexingPermutationMatrix, rightBlockInclusionMatrix, Matrix.map_apply, PolynomialFiltrations.linearPolynomialMulMatrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [finSuccUnitSumEquiv]
    exact (ite_self _).symm
  | succ i =>
    simp [finSuccUnitSumEquiv]
    by_cases hij : j = i
    · subst hij; simp
    · have hSideCondition : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, hSideCondition]

omit [NumberField L] [IsGalois ℚ L] in
theorem reindexed_left_projection_eq_eval_zero (e : ℕ) :
    (leftBlockProjectionMatrix Unit (Fin e)).map (Int.castRingHom L) * reindexingPermutationMatrix L (finSuccUnitSumEquiv e) = PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, reindexingPermutationMatrix, leftBlockProjectionMatrix, Matrix.map_apply, PolynomialFiltrations.homogeneousEvaluationMatrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [finSuccUnitSumEquiv]
  | succ i => simp [finSuccUnitSumEquiv]

theorem node_subspace_is_generated {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (e : ℕ) : h.W.IsGeneratedSubspace (E.divisorConstrainedLevel e) := by
  unfold PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel
  exact PolynomialFiltrations.PolynomialFamilyGeneration.generated_subspace_iInf fun v =>
    SubspaceSystem.IsGeneratedSubspace.map _ (PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ => (E.fin v).2 _)

/-- Bounds the successor coefficient subspace degree by the degree of the preceding subspace and the degree of its evaluation at zero, with logarithmic error. -/
theorem exists_node_degree_successor_cut_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) → ∀ e : ℕ,
    h.normalizedLevelObjective (E.divisorConstrainedLevel (e + 1)) ≤ h.normalizedLevelObjective (E.divisorConstrainedLevel e) + h.normalizedLevelObjective ((E.divisorConstrainedLevel (e + 1)).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := node_subspace_is_generated h E (e + 1)
  set S := E.divisorConstrainedLevel (e + 1) with hS
  set σ := finSuccUnitSumEquiv e
  have hReindexedSubspaceGenerated : h.W.IsGeneratedSubspace (S.map (reindexingPermutationMatrix L σ)) := SubspaceSystem.IsGeneratedSubspace.map _ hw
  have hDecompositionEq := h.toExt.field_degree_block_cut_bound (κ := Unit) (κ' := Fin e) (S.map (reindexingPermutationMatrix L σ)) hReindexedSubspaceGenerated
  have hRealPartFormula : h.normalizedLevelObjective (S.map (reindexingPermutationMatrix L σ)) = h.normalizedLevelObjective S := h.toExt.field_degree_reindex_eq σ S hw
  have affineIncidenceSection : E.IsOffDivisor (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (reindexingPermutationMatrix L σ)).pullbackTensorValuation ((rightBlockInclusionMatrix Unit (Fin e)).map (Int.castRingHom L)) = E.divisorConstrainedLevel e := by
    rw [SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (field_reindex_perm_mul_inverse σ)
      (by simpa using field_reindex_perm_mul_inverse (L := L) σ.symm), SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
      reindexed_right_inclusion_eq_mul_X, hS]
    exact E.toDivisorFiltrationData.divisor_level_comap_off_divisor affineIncidenceSection e
  have hActionCompatibility : (S.map (reindexingPermutationMatrix L σ)).map ((leftBlockProjectionMatrix Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + 1)) := by
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, reindexed_left_projection_eq_eval_zero]
  rw [hcomap, hActionCompatibility, hRealPartFormula] at hDecompositionEq
  have hDefectEstimate : 0 ≤ h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (toshiftedReference (leftBlockProjectionMatrix Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (reindexingPermutationMatrix L σ))) /
      Fintype.card h.D :=
    div_nonneg (SubspaceDegreeConstruction.defect_nonneg_of_generated _ (h.is_generated_restriction_image _ hReindexedSubspaceGenerated)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at hDecompositionEq
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have log_node_abs_le_sq : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left log_node_abs_le_sq he
  nlinarith

end NodeCoefficientCuts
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
namespace FullNodeSubspaceDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Bounds the degree of the full node subspace below by the negative sum of node filtration degrees and a uniform logarithmic error. -/
theorem exists_full_node_subspace_degree_lower : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k),
    -∑ v, h.numberFieldFiltrationDegree (E.z v) - c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) ≤ h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  set K0 : ℝ := 2 * Real.log fieldConstant + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have hLogRestrictionBoundNonneg : 0 ≤ Real.log fieldConstant := Real.log_nonneg data_const_le_T
  have hLogBasisCardNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogTwelveNonneg : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hDegreeBudgetNonneg : 0 ≤ K0 := by rw [hK0]; linarith
  have hLowerEstimate : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg hDegreeBudgetNonneg hLowerEstimate.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.totalWindowRadius + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.totalWindowRadius + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have hQuantityNonneg : 0 ≤ X := le_trans hLowerEstimate.le hX2
  obtain ⟨hSubspaceGenerated, hNodeBoxNegativeDegreeLe⟩ := NodeStepBoxDegree.node_step_box_generated_and_degree_le h E
  have hSectionSpaceEq : E.divisorConstrainedLevel (2 * E.totalWindowRadius) = (IntegralNodeDegreeEstimates.lam E.z E.R).pullbackTensorValuation (toF (integralNodeConstraintMatrix E.integralNodeMatrices E.R (2 * E.totalWindowRadius))) :=
    node_subspace_eq_integral_pullback (algebraMap (𝓞 L) L) E.toDivisorFiltrationData E.integralNodeMatrices (fun v => E.cast v) E.one (2 * E.totalWindowRadius)
  have hHouseEstimate : ∀ i j, NumberField.house ((integralNodeConstraintMatrix E.integralNodeMatrices E.R (2 * E.totalWindowRadius) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius - 1) :=
    fun i j => house_integral_node_matrix_entry_le E.integralNodeMatrices (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.totalWindowRadius) i j
  have hN1 : (1 : ℝ) ≤ fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.field_degree_pullback_lower_bound h.toExt (IntegralNodeDegreeEstimates.lam E.z E.R) hSubspaceGenerated (integralNodeConstraintMatrix E.integralNodeMatrices E.R (2 * E.totalWindowRadius)) hN1
    (hnorm (integralNodeConstraintMatrix E.integralNodeMatrices E.R (2 * E.totalWindowRadius)) _ hHouseEstimate)
  have hcard : Fintype.card (IntegralNodeDegreeEstimates.NodeStepIndices E.R) = 2 * E.totalWindowRadius := IntegralNodeDegreeEstimates.card_node_step_indices _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [hSectionSpaceEq]
  have hLogPowerProductExpansion : Real.log (fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius - 1)) ≤ Real.log fieldConstant + 2 * (E.totalWindowRadius : ℝ) * X := by
    have hLogHeightLe : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ hLogHeightLe.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log hLogHeightLe (by nlinarith)
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.totalWindowRadius - 1 : ℕ) : ℝ) ≤ 2 * (E.totalWindowRadius : ℝ) := by
      have : 2 * E.totalWindowRadius - 1 ≤ 2 * E.totalWindowRadius := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.totalWindowRadius - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hLogarithmicErrorBound : mulLogTwiceNat (2 * E.totalWindowRadius + 2 * (2 * E.totalWindowRadius)) ≤ 6 * (E.totalWindowRadius : ℝ) * (Real.log 12 + X) := by
    unfold mulLogTwiceNat
    have he : ((2 * E.totalWindowRadius + 2 * (2 * E.totalWindowRadius) : ℕ) : ℝ) = 6 * (E.totalWindowRadius : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.totalWindowRadius : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have tagInvariantSpliceProduct : 2 * (E.totalWindowRadius : ℝ) * Real.log (fieldConstant * (2 * (E.H : ℝ)) ^ (2 * E.totalWindowRadius - 1)) ≤
      2 * (E.totalWindowRadius : ℝ) * (Real.log fieldConstant + 2 * (E.totalWindowRadius : ℝ) * X) :=
    mul_le_mul_of_nonneg_left hLogPowerProductExpansion (by positivity)
  have hWeightedComparison : (E.totalWindowRadius : ℝ) ≤ (E.totalWindowRadius : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast h0
      nlinarith
  have hMainEstimateComparison : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ hLowerEstimate.ne'] at this
  have hUniformUpperBound : (E.totalWindowRadius : ℝ) * K0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right hWeightedComparison hDegreeBudgetNonneg) (mul_le_mul_of_nonneg_left hMainEstimateComparison (by positivity))
  have G2 : (E.totalWindowRadius : ℝ) * X ≤ (E.totalWindowRadius : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right hWeightedComparison hQuantityNonneg
  have hUniformConstructionBound : (E.totalWindowRadius : ℝ) * Real.log 12 * 18 + (E.totalWindowRadius : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.totalWindowRadius : ℝ) * Real.log fieldConstant * 2 = (E.totalWindowRadius : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [tagInvariantSpliceProduct, hLogarithmicErrorBound, hUniformUpperBound, G2, hUniformConstructionBound, hNodeBoxNegativeDegreeLe, hcomap]

end FullNodeSubspaceDegrees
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

/-- The degree at the evaluation point `(0, 1)` is bounded by the sum of the node degrees and a uniform logarithmic error. -/
theorem exists_zero_eval_degree_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) + c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * (E.totalWindowRadius + 1)) := by
  obtain ⟨c₁, hc₁, hPrimaryStepRepresentation⟩ := NodeCoefficientCuts.exists_node_degree_successor_cut_bound h
  obtain ⟨c₂, hc₂, htop⟩ := FullNodeSubspaceDegrees.exists_full_node_subspace_degree_lower h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.totalWindowRadius + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hZeroCondition : (0 : ℝ) ≤ E.totalWindowRadius := Nat.cast_nonneg _
  have hA : 2 * ((E.totalWindowRadius : ℝ) + 1) ≤ 2 * E.H * (E.totalWindowRadius + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.totalWindowRadius : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.totalWindowRadius), -h.normalizedLevelObjective ((E.divisorConstrainedLevel (j + 1)).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := ModifiedNodeEvaluation.modified_eval_degree_eq_step_sum h E h₀.1
    rw [PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes E.toDivisorFiltrationData h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [IntegralNodeDegreeEstimates.output_step_eq_node_evaluation E.toDivisorFiltrationData h₀ j]
  have h0 : h.normalizedLevelObjective (E.divisorConstrainedLevel 0) = 0 := by
    have : E.divisorConstrainedLevel 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.field_degree_top_eq_zero h.toExt
  have hPointwiseTermControl : ∀ j ∈ Finset.range (2 * E.totalWindowRadius),
      -h.normalizedLevelObjective ((E.divisorConstrainedLevel (j + 1)).map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1))) ≤
        (h.normalizedLevelObjective (E.divisorConstrainedLevel j) - h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1))) + c₁ * (2 * (E.totalWindowRadius : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.totalWindowRadius := Finset.mem_range.1 hj
    have hSuccIndexLeTwiceRadius : (j : ℝ) + 1 ≤ 2 * (E.totalWindowRadius : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have log_node_abs_le_sq : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.totalWindowRadius + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.totalWindowRadius : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul hSuccIndexLeTwiceRadius log_node_abs_le_sq hPositiveLimitOrScale (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.totalWindowRadius : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.totalWindowRadius : ℝ)) * (2 * X) := by ring
    have hs := hPrimaryStepRepresentation E h₀ j
    linarith
  have hAccumulatedBound : ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (h.normalizedLevelObjective (E.divisorConstrainedLevel j) - h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1))) =
      h.normalizedLevelObjective (E.divisorConstrainedLevel 0) - h.normalizedLevelObjective (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) :=
    Finset.sum_range_sub' (fun j => h.normalizedLevelObjective (E.divisorConstrainedLevel j)) _
  have hle := Finset.sum_le_sum hPointwiseTermControl
  rw [Finset.sum_add_distrib, hAccumulatedBound, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.totalWindowRadius : ℕ) : ℝ) = 2 * (E.totalWindowRadius : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.totalWindowRadius : ℝ) * (c₁ * (2 * (E.totalWindowRadius : ℝ)) * (2 * X)) = 8 * c₁ * ((E.totalWindowRadius : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.totalWindowRadius : ℝ) ^ 2 * X = c₂ * ((E.totalWindowRadius : ℝ) ^ 2 * X) + 8 * c₁ * ((E.totalWindowRadius : ℝ) ^ 2 * X) := by
    ring
  have hFirstDerivedBound : c₂ * (E.totalWindowRadius : ℝ) ^ 2 * X = c₂ * ((E.totalWindowRadius : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [hFirstDerivedBound] at ht
  linarith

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

namespace CoefficientSubspaceCuts

/-- Inserts a prefix of zeros before a vector of polynomial coefficients. -/
def zeroPadCoefficientPrefix (h : NumberFieldLocalShuktaData L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem action_monomial_matrix_eq_zero_pad (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    Shukta.generated_subspace_action h.W.M.W (toF (𝔽 := L) (PolynomialFiltrations.polynomialMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) x = zeroPadCoefficientPrefix h q x := by
  funext j
  rw [Shukta.generated_subspace_action_apply]
  simp only [toF, Matrix.map_apply, PolynomialFiltrations.polynomialMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold zeroPadCoefficientPrefix
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem eval_zero_matrix_action {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    Shukta.generated_subspace_action h.W.M.W (toF (𝔽 := L) (PolynomialFiltrations.tensorFunctional (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [Shukta.generated_subspace_action_apply]
  simp only [toF, Matrix.map_apply, PolynomialFiltrations.tensorFunctional]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem mem_monomial_tail_iff {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (monomialTailSubspace h q G).1 ↔ zeroPadCoefficientPrefix h q x ∈ G.1 := by
  unfold monomialTailSubspace
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_monomial_matrix_eq_zero_pad]

/-- Membership in a leading coefficient subspace is witnessed by a vector with zero earlier coefficients and the prescribed coefficient. -/
theorem mem_leading_coeff_subspace_iff {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (localAssociatedGradedSubspace h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold localAssociatedGradedSubspace
  rw [SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_monomial_tail_iff] at hx
    refine ⟨zeroPadCoefficientPrefix h i x, hx, fun j hj => ?_, ?_⟩
    · simp [zeroPadCoefficientPrefix, not_le.mpr hj]
    · rw [eval_zero_matrix_action (by omega)]
      simp [zeroPadCoefficientPrefix]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [mem_monomial_tail_iff]
      convert hg using 1
      funext j
      unfold zeroPadCoefficientPrefix
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [eval_zero_matrix_action (by omega)]
      funext u
      simpa using hc

theorem action_reindexingPermutationMatrix {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    Shukta.generated_subspace_action h.W.M.W (reindexingPermutationMatrix L σ) x = x ∘ σ.symm := by
  funext k'
  rw [Shukta.generated_subspace_action_apply, Finset.sum_eq_single (σ.symm k')]
  · simp [reindexingPermutationMatrix]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [reindexingPermutationMatrix, this]
  · simp

theorem mem_reindexShuktaSubspace_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (reindexingPermutationMatrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [action_reindexingPermutationMatrix]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [action_reindexingPermutationMatrix]
    funext k'
    simp

theorem action_rightBlockInclusionMatrix {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    Shukta.generated_subspace_action h.W.M.W ((rightBlockInclusionMatrix κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [Shukta.generated_subspace_action_apply]
  rcases j with i | k'
  · simp [rightBlockInclusionMatrix]
  · simp [rightBlockInclusionMatrix]

theorem action_leftBlockProjectionMatrix {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    Shukta.generated_subspace_action h.W.M.W ((leftBlockProjectionMatrix κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [Shukta.generated_subspace_action_apply, Fintype.sum_sum_type]
  simp [leftBlockProjectionMatrix]

theorem mem_flat_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.pullbackTensorValuation ((rightBlockInclusionMatrix κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_rightBlockInclusionMatrix]

theorem mem_leftProjectionSubspace_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((leftBlockProjectionMatrix κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [action_leftBlockProjectionMatrix, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [action_leftBlockProjectionMatrix]; rfl⟩

/-- Concatenates the first block and the remaining block into a single finite coordinate type. -/
def finPrefixSumEquiv (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_prefix_sum_equiv_inl {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    finPrefixSumEquiv a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [finPrefixSumEquiv]

theorem fin_prefix_sum_equiv_inr {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    finPrefixSumEquiv a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [finPrefixSumEquiv]

theorem fin_prefix_sum_equiv_symm_of_lt {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (finPrefixSumEquiv a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_prefix_sum_equiv_inl]

theorem monomial_tail_eq_reindex_pullback {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)).pullbackTensorValuation ((rightBlockInclusionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      monomialTailSubspace h a G := by
  refine SubspaceSystem.Sub.ext fun x => ?_
  rw [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_monomial_tail_iff]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (finPrefixSumEquiv a r ha).symm) = zeroPadCoefficientPrefix h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (finPrefixSumEquiv a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_prefix_sum_equiv_inl, zeroPadCoefficientPrefix]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_prefix_sum_equiv_inr, zeroPadCoefficientPrefix]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem leading_coeff_subspace_left_projection {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    localAssociatedGradedSubspace h i ((G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r ha).symm)).map ((leftBlockProjectionMatrix (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = localAssociatedGradedSubspace h i G := by
  refine SubspaceSystem.Sub.ext fun c => ?_
  rw [mem_leading_coeff_subspace_iff hi, mem_leading_coeff_subspace_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [mem_leftProjectionSubspace_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [mem_reindexShuktaSubspace_iff] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, fin_prefix_sum_equiv_symm_of_lt ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_prefix_sum_equiv_symm_of_lt ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [mem_leftProjectionSubspace_iff]
      refine ⟨g ∘ finPrefixSumEquiv a r ha ∘ Sum.inr, ?_⟩
      rw [mem_reindexShuktaSubspace_iff]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (finPrefixSumEquiv a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, fin_prefix_sum_equiv_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_prefix_sum_equiv_inl]
      exact hc

theorem leading_coeff_subspace_monomial_tail {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    localAssociatedGradedSubspace h j (monomialTailSubspace h a G) = localAssociatedGradedSubspace h (a + j) G := by
  refine SubspaceSystem.Sub.ext fun c => ?_
  rw [mem_leading_coeff_subspace_iff hj, mem_leading_coeff_subspace_iff (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [mem_monomial_tail_iff] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold zeroPadCoefficientPrefix
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold zeroPadCoefficientPrefix
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [mem_monomial_tail_iff]
      convert hg using 1
      funext t
      unfold zeroPadCoefficientPrefix
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem leading_coeff_subspace_fin_one (G : h.W.M.Sub (Fin 1)) : localAssociatedGradedSubspace h 0 G = G.map (reindexingPermutationMatrix L finOneEquiv) := by
  refine SubspaceSystem.Sub.ext fun c => ?_
  rw [mem_leading_coeff_subspace_iff (by norm_num), mem_reindexShuktaSubspace_iff]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

/-- The degree of a generated subspace is bounded by the sum of its block pullback and projection degrees plus a dimension error. -/
theorem field_degree_le_block_cut_add_error {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.IsGeneratedSubspace S) :
    h.normalizedLevelObjective S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedLevelObjective (S.pullbackTensorValuation ((rightBlockInclusionMatrix κ κ').map (Int.castRingHom L))) +
        h.normalizedLevelObjective (S.map ((leftBlockProjectionMatrix κ κ').map (Int.castRingHom L))) := by
  have hc := h.field_degree_block_cut_bound S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.normalizedLevelObjective S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedLevelObjective S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

/-- The degree of a generated coefficient subspace is at most the sum of the leading coefficient subspace degrees plus a dimension-log error. -/
theorem field_degree_le_sum_leading_coeff {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.IsGeneratedSubspace G) :
    h.normalizedLevelObjective G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.field_degree_nonpos_of_generated G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [leading_coeff_subspace_fin_one, h.field_degree_reindex_eq _ _            hG]
  · set a := (r + 1) / 2 with ha
    have hRoutedReadoutLiterals : a ≤ r := by omega
    have hFirstConstraint : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.IsGeneratedSubspace (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r hRoutedReadoutLiterals).symm)) := SubspaceSystem.IsGeneratedSubspace.map _ hG
    have hWitnessQuantitativeBound : h.normalizedLevelObjective (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r hRoutedReadoutLiterals).symm)) = h.normalizedLevelObjective G := h.field_degree_reindex_eq _ _ hG
    have hDecompositionEq := field_degree_le_block_cut_add_error _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hRoutedReadoutLiterals]
    rw [monomial_tail_eq_reindex_pullback, hWitnessQuantitativeBound, hcard] at hDecompositionEq
    have h1 := ih a hFirstConstraint (G := (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r hRoutedReadoutLiterals).symm)).map
      ((leftBlockProjectionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (SubspaceSystem.IsGeneratedSubspace.map _ hG')
    have h2 := ih (r - a) hb1 (G := monomialTailSubspace h a G) (SubspaceSystem.IsGeneratedSubspace.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.normalizedLevelObjective (localAssociatedGradedSubspace h i ((G.map (reindexingPermutationMatrix L (finPrefixSumEquiv a r hRoutedReadoutLiterals).symm)).map
        ((leftBlockProjectionMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [leading_coeff_subspace_left_projection hRoutedReadoutLiterals (Finset.mem_range.1 hi)]
    have hComplexSumBound : ∑ j ∈ Finset.range (r - a), h.normalizedLevelObjective (localAssociatedGradedSubspace h j (monomialTailSubspace h a G)) =
        ∑ j ∈ Finset.range (r - a), h.normalizedLevelObjective (localAssociatedGradedSubspace h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [leading_coeff_subspace_monomial_tail hRoutedReadoutLiterals (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.normalizedLevelObjective (localAssociatedGradedSubspace h i G)) a (r - a)
    rw [Nat.add_sub_cancel' hRoutedReadoutLiterals] at hsplit
    rw [hs1] at h1
    rw [hComplexSumBound] at h2
    rw [hsplit]
    have hCeilLogSizeComparison : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have hTailCeilLogLePrefix : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hRealSizeEqPrefixAddTail : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub hRoutedReadoutLiterals]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast hTailCeilLogLePrefix
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have hPointwiseFormula : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [hCeilLogSizeComparison]
      push_cast
      rw [hRealSizeEqPrefixAddTail]
      ring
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
  have hG' : h.W.IsGeneratedSubspace (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv q r hq).symm)) := SubspaceSystem.IsGeneratedSubspace.map _ hG
  have hWitnessQuantitativeBound : h.normalizedLevelObjective (G.map (reindexingPermutationMatrix L (finPrefixSumEquiv q r hq).symm)) = h.normalizedLevelObjective G := h.field_degree_reindex_eq _ _ hG
  have hDecompositionEq := field_degree_le_block_cut_add_error _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [monomial_tail_eq_reindex_pullback, hWitnessQuantitativeBound, hcard] at hDecompositionEq
  have h1 := field_degree_le_sum_leading_coeff (SubspaceSystem.IsGeneratedSubspace.map ((leftBlockProjectionMatrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.normalizedLevelObjective (localAssociatedGradedSubspace h i ((G.map (reindexingPermutationMatrix L (finPrefixSumEquiv q r hq).symm)).map
      ((leftBlockProjectionMatrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.normalizedLevelObjective (localAssociatedGradedSubspace h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [leading_coeff_subspace_left_projection hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCeilLogSizeComparison : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have hReindexedWeightCondition : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr hCeilLogSizeComparison hReindexedWeightCondition (Nat.cast_nonneg _)) hL.le
  have hPointwiseFormula : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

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
namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- A linear factor transverse to the node's first row pulls the larger node frame back to the smaller frame at the same level. -/
theorem node_frame_pullback_linear_eq (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (hSideCondition : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (nodeFrameSubspace E v a (e + 1)) = nodeFrameSubspace E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have hFirstDerivedBound : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [hFirstDerivedBound]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm hSideCondition))
  show SubspaceSystem.Sub.pullbackTensorValuation _ (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) (e + 1)) (filtrationFrameSubspace (E.z v) a (e + 1))) =
    SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (filtrationFrameSubspace (E.z v) a e)
  rw [pullback_linear_map_symm_power hg, frame_pullback_linear_of_const_ne_zero _ _ _ _ hb]

open Polynomial in
/-- Under the nonvanishing node condition, pulling a node frame back by multiplication by a monomial gives the smaller frame at the same level. -/
theorem node_frame_pullback_monomial_eq (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (statusFlagWeight : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix (X ^ i : L[X]) m e) (nodeFrameSubspace E v a e) = nodeFrameSubspace E v a m := by
  induction i with
  | zero =>
    intro m e hDimensionOrProductComparison
    subst hDimensionOrProductComparison
    simp [PolynomialFiltrations.GradedMatrixCalculus.polynomial_mul_one_square]
  | succ i ih =>
    intro m e hDimensionOrProductComparison
    subst hDimensionOrProductComparison
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← PolynomialFiltrations.GradedMatrixCalculus.polynomial_mul_matrix_mul (X ^ i) hp, ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : PolynomialFiltrations.polynomialMulMatrix (X : L[X]) m (m + 1) = PolynomialFiltrations.linearPolynomialMulMatrix (1 : L) 0 m := by
      rw [PolynomialFiltrations.linear_mul_matrix_eq_polynomial_mul]; simp
    rw [hl]
    exact node_frame_pullback_linear_eq E v a m (by simpa using statusFlagWeight)

open Polynomial in
theorem monomial_tail_common_level_eq (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    monomialTailSubspace h i (commonLevelSubspace E s n e) = commonLevelSubspace E s n (e - i) := by
  have hc : (toF (PolynomialFiltrations.polynomialMulMatrix (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      PolynomialFiltrations.polynomialMulMatrix (X ^ i : L[X]) (e - i) e := by
    change (PolynomialFiltrations.polynomialMulMatrix (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [PolynomialFiltrations.polynomial_mul_matrix_map]
    simp
  unfold monomialTailSubspace commonLevelSubspace
  rw [hc, RankedSubspaceSystem.matrix_comap_iInf]
  refine iInf_congr fun v => ?_
  have statusFlagWeight : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm] using this
  exact node_frame_pullback_monomial_eq E v statusFlagWeight _ i (e - i) e (Nat.sub_add_cancel hi)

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
namespace LevelSubspaceEstimates
namespace RescaledNodeRadii
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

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

theorem rescaled_node_constraint_eq_level (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (n * s v)) (e : ℕ) :
    (nodeFamilyWithRadii E (fun v => n * s v) hR).divisorConstrainedLevel e = commonLevelSubspace E s n e := by
  simp only [PolynomialFiltrations.DivisorFiltrationData.divisorConstrainedLevel, commonLevelSubspace, nodeFrameSubspace, nodeFamilyWithRadii]
  push_cast
  rfl

/-- A step of evaluation at zero is the image of the common level subspace for the rescaled node radii. -/
theorem zero_eval_step_eq_common_level_image (E : h.IntegralNumberFieldNodeFamily k) (h₀ : E.IsOffDivisor (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (E.z v) (n * s v)) (j : ℕ) :
    (E.evaluationFiber (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousEvaluationMatrix ((0 : L), (1 : L)) (j + 1)) (commonLevelSubspace E s n (j + 1)) := by
  have h₀' : (nodeFamilyWithRadii E (fun v => n * s v) hR).IsOffDivisor (0, 1) := h₀
  have key := IntegralNodeDegreeEstimates.output_step_eq_node_evaluation (nodeFamilyWithRadii E (fun v => n * s v) hR) h₀' j
  rw [zero_evaluation_change_radii_eq E _ hR h₀, rescaled_node_constraint_eq_level] at key
  have hAggregateEquality : ((nodeFamilyWithRadii E (fun v => n * s v) hR).totalWindowRadius : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, nodeFamilyWithRadii, Finset.mul_sum]
  rw [hAggregateEquality] at key
  exact key

end RescaledNodeRadii
end LevelSubspaceEstimates
end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta MetricCone DigitFiltrations

theorem node_frame_pullback_node_factor_eq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (E.g v 0 0) (E.g v 0 1) e) (nodeFrameSubspace E v (a + 1) (e + 1)) = nodeFrameSubspace E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have hFirstComponentCondition : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hWitnessSideConditions : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show SubspaceSystem.Sub.pullbackTensorValuation _ (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) (e + 1)) (filtrationFrameSubspace (E.z v) (a + 1) (e + 1))) =
    SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (filtrationFrameSubspace (E.z v) a e)
  rw [pullback_linear_map_symm_power hg, hFirstComponentCondition, hWitnessSideConditions, frame_pullback_mul_X_eq]

theorem node_frame_map_linear_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : L) :
    SubspaceSystem.Sub.map (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (nodeFrameSubspace E v a e) ≤ nodeFrameSubspace E v a (e + 1) := by
  have hg := E.det v
  rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback]
  show SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) e) (filtrationFrameSubspace (E.z v) a e) ≤
    SubspaceSystem.Sub.pullbackTensorValuation _ (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix (E.g v) (e + 1)) (filtrationFrameSubspace (E.z v) a (e + 1)))
  rw [pullback_linear_map_symm_power hg]
  exact SubspaceSystem.Sub.subspace_map_mono _ (frame_le_pullback_linear_mul _ _ _ _ _)

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta MetricCone DigitFiltrations PolynomialFiltrations PolynomialFamilyGeneration

open Polynomial in
/-- Multiplies the first-row linear polynomials of the nodes with the specified level multiplicities. -/
def levelTransitionPolynomial {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) : L[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

/-- Pullback of the successor common level subspace along the node factor product recovers the preceding common level subspace. -/
theorem common_level_pullback_factor_prod_eq {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) =
      commonLevelSubspace E s n e := by
  classical
  have hinf : ∀ X : Fin k → h.W.M.Sub (Fin (e + ∑ v, s v)),
      SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show generated_subspace_action h.W.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, SubspaceSystem.Sub.pullbackTensorValuation _ (X v)).1
    rw [GradedMatrixCalculus.mem_iInf_subspace_iff, GradedMatrixCalculus.mem_iInf_subspace_iff]
    rfl
  unfold commonLevelSubspace
  rw [hinf]
  congr 1
  funext v
  have transportSlotNode : ∀ (a : ℤ) (e' : ℕ),
      nodeFrameSubspace E v a e' = chartTransformedFamily (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [transportSlotNode, transportSlotNode]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hProductEstimate : levelTransitionPolynomial E s =
      rowLinearPolynomial (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, rowLinearPolynomial (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => rowLinearPolynomial (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, rowLinearPolynomial (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => rowLinearPolynomial (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (rowLinearPolynomial (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.pairwise_distinct_directions (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [hProductEstimate, ← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hp (e + ∑ w, s w), ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
    twisted_frame_pullback_node_pow (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    twisted_frame_pullback_other_prod_pow (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

/-- The rank increase across a common level transition is bounded by the sum of the ranks in the added node steps. -/
theorem common_level_succ_rank_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    RankedSubspaceSystem.subspaceRank (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) ≤
      RankedSubspaceSystem.subspaceRank (commonLevelSubspace E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        RankedSubspaceSystem.subspaceRank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := simultaneous_jet_matrix_exact (M := h.W.M) E.g E.det E.pairwise_distinct_directions s e
  dsimp only at H
  obtain ⟨-, shift_scale_tendsto_atTop⟩ := H
  have hq : (∏ v, rowLinearPolynomial (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (HomogeneousPolynomialMatrices.first_row_polynomial_ne_zero (E.det v))
  have hWitnessQuantitativeBound : (∏ v, rowLinearPolynomial (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _)
  have ht := pullback_bot_polynomial_mul_matrix (M := h.W.M) hq e (∑ v, s v) hWitnessQuantitativeBound
  have hlg := GradedMatrixCalculus.rank_eq_kernel_part_add_image_rank ht shift_scale_tendsto_atTop (commonLevelSubspace E s (n + 1) (e + ∑ v, s v))
  have hc : SubspaceSystem.Sub.pullbackTensorValuation (polynomialMulMatrix (∏ v, rowLinearPolynomial (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) = commonLevelSubspace E s n e := common_level_pullback_factor_prod_eq E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → h.W.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : SubspaceSystem.Sub.map (fun i j => jetExtractionMatrix (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) ≤
      GradedMatrixCalculus.blockSubspaceProduct (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => coordinateProductFamily (U v) (s v)) := by
    apply GradedMatrixCalculus.matrix_map_le_block_product
    intro v
    have hsub : (Matrix.submatrix (fun i j => jetExtractionMatrix (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = jetExtractionMatrix (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (homogeneousSubstitutionMatrix (E.g v) (e + ∑ v, s v)).det := (homogeneous_substitution_det_ne_zero (E.det v) _).isUnit
    have hCoordinateImageBound : jetExtractionMatrix (E.g v) (s v) (e + ∑ v, s v) * homogeneousSubstitutionMatrix (E.g v) (e + ∑ v, s v) =
        trunc L (s v) (e + ∑ v, s v) := by
      unfold jetExtractionMatrix
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc SubspaceSystem.Sub.map (jetExtractionMatrix (E.g v) (s v) (e + ∑ v, s v)) (commonLevelSubspace E s (n + 1) (e + ∑ v, s v))
        ≤ SubspaceSystem.Sub.map (jetExtractionMatrix (E.g v) (s v) (e + ∑ v, s v))
            (nodeFrameSubspace E v ((n + 1) * s v) (e + ∑ v, s v)) := SubspaceSystem.Sub.subspace_map_mono _ (iInf_le _ v)
      _ = SubspaceSystem.Sub.map (trunc L (s v) (e + ∑ v, s v)) (coordinateProductFamily (U v) (e + ∑ v, s v)) := by
          show SubspaceSystem.Sub.map _ (SubspaceSystem.Sub.map (homogeneousSubstitutionMatrix (E.g v) _) (coordinateProductFamily (U v) _)) = _
          rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hCoordinateImageBound]
      _ ≤ coordinateProductFamily (U v) (s v) := trunc_map_coordinate_product_family_le (hmono v) _ _
  refine (RankedSubspaceSystem.subspace_rank_mono hle).trans (le_of_eq ?_)
  rw [GradedMatrixCalculus.rank_block_product_eq_sum (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold coordinateProductFamily
  rw [PolynomialFiltrations.rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i => RankedSubspaceSystem.subspaceRank (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring


end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

/-- Returns the first coefficients of a scalar polynomial acting on a fixed module vector. -/
def polynomialCoeffVector (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem coeff_vector_mul_linear_eq_action (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    polynomialCoeffVector (e + 1) (pairLinearPolynomial p * Q) y = generated_subspace_action h.W.M.W (PolynomialFiltrations.linearPolynomialMulMatrix p.1 p.2 e) (polynomialCoeffVector e Q y) := by
  funext ⟨r, hr⟩
  rw [action_linear_mul_matrix_apply]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [polynomialCoeffVector, mul_smul, pairLinearPolynomial, he]
  · by_cases hr1 : r + 1 < e
    · simp [polynomialCoeffVector, coeff_succ_pair_linear_mul, add_smul, mul_smul, hr1]
    · simp [polynomialCoeffVector, coeff_succ_pair_linear_mul, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem polynomial_coeff_vector_one (y : h.W.M.W) : polynomialCoeffVector 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [polynomialCoeffVector]

variable {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (w : Fin k)

theorem coeff_vector_mem_frame_congr_dim {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    polynomialCoeffVector e₁ Q y ∈ (nodeFrameSubspace E w b e₁).1 ↔ polynomialCoeffVector e₂ Q y ∈ (nodeFrameSubspace E w b e₂).1 := by
  subst hee
  rfl

theorem coeff_vector_one_mem_node_frame {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    polynomialCoeffVector 1 (1 : L[X]) y ∈ (nodeFrameSubspace E w a 1).1 := by
  rw [polynomial_coeff_vector_one, nodeFrameSubspace, symm_power_matrix_one_eq_one, SubspaceSystem.Sub.subspace_map_one, PolynomialFiltrations.mem_coordinate_product_iff]
  intro j
  fin_cases j
  simpa using hy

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
  exact SubspaceSystem.Sub.mem_subspace_pullback.1 hx

theorem coeff_vector_mul_linear_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (p : L × L) (j : ℕ) :
    polynomialCoeffVector (e + j) (pairLinearPolynomial p ^ j * Q) y ∈ (nodeFrameSubspace E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (pairLinearPolynomial p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_pow_le p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (pairLinearPolynomial p ^ j) (pairLinearPolynomial p), mul_assoc, ← Nat.add_assoc]
    exact coeff_vector_mul_linear_mem_frame E w hd ih p

/-- A power of the node factor raises both the node frame level and the coefficient dimension by its exponent. -/
theorem coeff_vector_mul_node_pow_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (j : ℕ) :
    polynomialCoeffVector (e + j) (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (nodeFrameSubspace E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (pairLinearPolynomial (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_pow_le _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (pairLinearPolynomial _ ^ j) (pairLinearPolynomial _), mul_assoc, ← Nat.add_assoc]
    have := coeff_vector_mul_node_factor_mem_succ E w hd ih
    push_cast
    rwa [← add_assoc]

/-- Multiplication by a product of arbitrary linear factors preserves frame membership at the same level as the coefficient dimension increases. -/
theorem coeff_vector_mul_factor_prod_mem_frame {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    polynomialCoeffVector (e + ∑ u ∈ S, f u) ((∏ u ∈ S, pairLinearPolynomial (q u) ^ f u) * Q) y ∈ (nodeFrameSubspace E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (coeff_vector_mem_frame_congr_dim E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, pairLinearPolynomial (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_pair_linear_prod_pow_le S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (coeff_vector_mem_frame_congr_dim E w (by omega)).1 (coeff_vector_mul_linear_pow_mem_frame E w hd ih (q a) (f a))

end Vec

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (transitionBasisPolynomial transitionNodeExponent transition_basis_total_exponent_eq transition_basis_poly_nat_degree_le reflect_transition_basis_polynomial coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le reflect_pair_linear reflect_pair_linear_pow reflect_pair_linear_prod_pow pair_linear_is_coprime_of_cross_ne pair_linear_not_dvd_nonzero_const interpolation_coeff_eq_zero_of_relation)

section ComponentwiseSubmodules
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ)
  (e : ℕ)

def nodeRowPair (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def levelTransitionMatrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (levelTransitionPolynomial E s * X ^ (j : ℕ)).coeff r)
    (fun p => (transitionBasisPolynomial s e (nodeRowPair E) p).coeff r) c

theorem transition_poly_eq_prod_row_factors : levelTransitionPolynomial E s = ∏ v, pairLinearPolynomial (nodeRowPair E v 0) ^ s v := rfl

theorem transition_matrix_apply_inl (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    levelTransitionMatrix E s e r (Sum.inl j) = PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v) r j := rfl

theorem transition_matrix_apply_inr (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    levelTransitionMatrix E s e r (Sum.inr p) = (transitionBasisPolynomial s e (nodeRowPair E) p).coeff r := rfl

theorem action_transition_matrix_eq_block_sum (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x =
      generated_subspace_action h.W.M.W (PolynomialFiltrations.polynomialMulMatrix (levelTransitionPolynomial E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, polynomialCoeffVector (e + ∑ v, s v) (transitionBasisPolynomial s e (nodeRowPair E) p) (x (Sum.inr p)) := by
  funext r
  simp only [generated_subspace_action_apply, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, polynomialCoeffVector, transition_matrix_apply_inl, transition_matrix_apply_inr]

end ComponentwiseSubmodules

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (transitionBasisPolynomial transitionNodeExponent transition_basis_total_exponent_eq transition_basis_poly_nat_degree_le reflect_transition_basis_polynomial coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le reflect_pair_linear reflect_pair_linear_pow reflect_pair_linear_prod_pow pair_linear_is_coprime_of_cross_ne pair_linear_not_dvd_nonzero_const interpolation_coeff_eq_zero_of_relation)

section transitionMatrixInjectivity
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {e : ℕ}

/-- Combines the transition polynomial times an initial coefficient polynomial with the weighted node interpolation polynomials. -/
def transitionCombinationPolynomial (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  levelTransitionPolynomial E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * transitionBasisPolynomial s e (nodeRowPair E) p

theorem transition_mul_vec_eq_combination_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (levelTransitionMatrix E s e).mulVec c r = (transitionCombinationPolynomial E c).coeff r := by
  have h1 : ∀ j : Fin e, levelTransitionPolynomial E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (levelTransitionPolynomial E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, transition_matrix_apply_inl, transition_matrix_apply_inr, PolynomialFiltrations.polynomialMulMatrix,
    transitionCombinationPolynomial, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem transition_combination_nat_degree_le (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (transitionCombinationPolynomial E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold transitionCombinationPolynomial
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := nat_degree_pair_linear_prod_pow_le Finset.univ (fun v => nodeRowPair E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [transition_poly_eq_prod_row_factors]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (transition_basis_poly_nat_degree_le he _ p)

theorem polynomial_reflect_finset_sum {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

/-- Reflection reverses the initial coefficient polynomial and exchanges the two entries of every node factor. -/
theorem reflect_transition_combination_eq (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (transitionCombinationPolynomial E c) =
      (∏ v, pairLinearPolynomial ((nodeRowPair E v 0).2, (nodeRowPair E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * transitionBasisPolynomial s e (fun v a => ((nodeRowPair E v a).2, (nodeRowPair E v a).1)) p := by
  unfold transitionCombinationPolynomial
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, transition_poly_eq_prod_row_factors,
      reflect_mul _ _ (nat_degree_pair_linear_prod_pow_le _ _ _) h2, reflect_pair_linear_prod_pow]
  · rw [polynomial_reflect_finset_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflect_transition_basis_polynomial he]

theorem node_first_row_const_ne_zero (h₀ : E.IsOffDivisor (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm] using this

/-- A zero interpolation polynomial forces all coefficients in the transition input to vanish. -/
theorem transition_polynomial_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : transitionCombinationPolynomial E c = 0) : c = 0 := by
  have hrel := reflect_transition_combination_eq E he c
  rw [hc, reflect_zero] at hrel
  have hd := interpolation_coeff_eq_zero_of_relation (fun v => ((nodeRowPair E v 0).2, (nodeRowPair E v 0).1))
    (fun v => ((nodeRowPair E v 1).2, (nodeRowPair E v 1).1)) s (transitionNodeExponent s e) (fun v => node_first_row_const_ne_zero E h₀ v)
    (fun v => pair_linear_is_coprime_of_cross_ne fun h => E.det v (by
      simp only [nodeRowPair] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => pair_linear_is_coprime_of_cross_ne fun h => E.pairwise_distinct_directions hvu (by
      simp only [nodeRowPair] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : levelTransitionPolynomial E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [transitionCombinationPolynomial, hr] using hc
  have hπ : levelTransitionPolynomial E s ≠ 0 := by
    rw [transition_poly_eq_prod_row_factors]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => node_first_row_const_ne_zero E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [pairLinearPolynomial, nodeRowPair] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

/-- The transition matrix has trivial scalar kernel under the off-node and size conditions. -/
theorem transition_matrix_mul_vec_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (levelTransitionMatrix E s e).mulVec c = 0) : c = 0 := by
  apply transition_polynomial_eq_zero_imp E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [transition_mul_vec_eq_combination_coeff] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := transition_combination_nat_degree_le E he c; omega)

/-- The transition matrix action on coefficient vectors has trivial kernel under the off-node and size conditions. -/
theorem transition_matrix_action_eq_zero_imp (h₀ : E.IsOffDivisor (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x = 0) : x = 0 := by
  have hKernelCondition : LinearMap.ker (Matrix.toLin' (levelTransitionMatrix E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => transition_matrix_mul_vec_eq_zero_imp E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (levelTransitionMatrix E s e)).exists_leftInverse_of_injective hKernelCondition
  have hst : LinearMap.toMatrix' g * levelTransitionMatrix E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (levelTransitionMatrix E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = generated_subspace_action h.W.M.W (LinearMap.toMatrix' g * levelTransitionMatrix E s e) x := by rw [hst]; simp
    _ = generated_subspace_action h.W.M.W (LinearMap.toMatrix' g) (generated_subspace_action h.W.M.W (levelTransitionMatrix E s e) x) := generated_subspace_action_mul _ _ _
    _ = 0 := by rw [hx, map_zero]



end transitionMatrixInjectivity

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
end
end
end
