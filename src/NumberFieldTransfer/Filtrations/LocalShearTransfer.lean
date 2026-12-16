module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Windows.InterpolationScales
public import Amplification.Windows.QuarticTiles
public import Amplification.Theta.ProfileInterlacing
public import NumberFieldTransfer.Scalars.PrimeComponents
public import DigitFiltration.Projective.IndexedConvolution
public import PolynomialFiltration.GeneratedPairings
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Windows.AnalyticSetup
public import PrimeEstimate.TiledWindowSums
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Probability.FreshBlockSampling
public import Filtration.Partition.EntropyInputs
public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Lifts.PlaneWindowEstimates
import Filtration.Geometry.CatZeroSpaces
import Filtration.Valued.OppositePairings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ShuktaDegree.AdelicConstruction
import ShuktaDegree.Nodes.GridMidpointEstimates
public import DigitFiltration.Probability.SampleSpaces
import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Shears.CarrylessComparison
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Establishes isometric local embeddings of partition filtrations and transfers projective and pairing bounds through quotient splitting and coordinate shears. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv
open Shukta Finset NumberField Matrix Function DigitFiltrations PolynomialFiltrations IsGridStep
  DivisorFiltrationData SpecialLinearGroup SubspaceReduction Ext ValuedFiltration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
/-- Produces a rational filtration whose special-fiber reductions approximate the projective convolution outside an exceptional prime set of weight delta. -/
theorem exists_rational_projective_conv_approx (w : ShuktaAnalyticData L) ω {S δ} (hS : 100 ≤ S) (hω : w.HasFiniteSupportBound ω)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * (p.1 : 𝓞 L) + integralNodeMatrices v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hScaledSizeComparison : 1 ≤ Hn) (log_node_abs_le_sq : Real.log Hn ≤ S) (hProjectiveHeightEstimate : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.fieldConstant * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin k → OnePoint (primeFieldAlgClosure P), Injective nd →
        (∀ v, w.ι P hP (integralNodeMatrices v 0 0) * (toRealCoordinates (nd v)).1 + w.ι P hP (integralNodeMatrices v 0 1) * (toRealCoordinates (nd v)).2 = 0) → ∀ s : OnePoint (primeFieldAlgClosure P), s ∉ Set.range nd →
        (toRealCoordinates s).1 * (p.2 : primeFieldAlgClosure P) = (toRealCoordinates s).2 * (p.1 : primeFieldAlgClosure P) → ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
          dist (w.reducedSubspaceHom P x) (projectiveConv (P : ℕ) (univ.image nd) z s) ≤
            ∑ v, dist (w.reducedSubspaceHom P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).slopeMoment| := by
  choose u fin grid deg near mean using fun v ↦ (hy v).discretizeLevels one_pos le_rfl
  simp at grid
  have hu v := integral_slope_bound_of_unit_grid $ grid v
  let E := boundedIntegralNodeFrame w _ hMatrixDetNeZero hap u _ hu fin _ hScaledSizeComparison hH
  have off := integral_frame_eval_point_admissible w hMatrixDetNeZero hap
    (p := (_, _)) hp.intCast hoff u _ hu
  simp at off
  have est := w.uniform_field_degree_estimates
  obtain ⟨hf, hd⟩ := (est.integral_evaluation_degree_bound E).2 p hp off
  have hr := bounded_slope_range_of_integral_grid $ E.convolution_fiber_has_integral_cutoff off.1
  have hm := E.generated_fiber_mean_eq_sum off.1
  erw [projective_eval_eq_affine_eval _ off] at hr hm

  obtain ⟨bound, large⟩ : E.totalWindowRadius ≤ k * (R + 3) ∧ (k = 0 ∨ 3 ≤ k * (R + 3)) := by
    cases k <;> simp [E, boundedIntegralNodeFrame, integral_frame_total_radius_eq]
    have hR := (hy 0).range.radius_nonneg_of_mass_one w.W.mass
    have := Nat.ceil_lt_add_one $ add_nonneg hR zero_le_two
    constructor <;> nlinarith
  have hrs := le_trans bound hρ
  have hsum := univ.sum_le_sum fun i _ ↦ deg i
  refine ⟨_, .mono (.centerBySlopeMoment hf hr) (add_le_add bound ?_)
    (le_trans hd $ add_le_add hsum ?_), ?_⟩
  · erw [hm]
    grw [abs_sum_le_sum_abs]
    simpa [mul_comm] using! univ.sum_le_sum fun i _ ↦ mean i
  · rcases large with rfl | h
    · simp_all
    exact quad_log_height_overhead_le (by linarith [est.hundred]) (by positivity) bound h (by norm_cast)
      (Real.log_natCast_nonneg _) hProjectiveHeightEstimate

  obtain ⟨f, hf0, hbound, good⟩ := est.goodReduction E
  have dpos := lt_of_lt_of_le (by positivity) hδ
  have card := w.basis_card_cast_pos
  let g P := if h : P ∈ w.CoordinateSubspace then
    16 * E.totalWindowRadius * f (w.selectedPair P h) / δ ^ 2 else 0
  refine .mono ω (ω.exceptional_weight_le_of_log_sum g ?_ one_pos ?_)
    (exceptional_prime_ratio_le_delta hS hδ (by positivity) hrs
      (split_decay_le_half_of_card_ge hS hc card.le (le_trans est.generated_integral_le_generic_pairing hc)
        (by positivity) (by norm_cast
                            omega) hrs (le_trans hsum hB) (by norm_cast) log_node_abs_le_sq) hΛ) ?_
  · unfold g
    bound
  · grw (transparency := default) [← hbound $ ω.S.attach.map
      ⟨fun P ↦ w.selectedPair _ (hω P.2), by simp [Injective, ShuktaAnalyticData.selectedPair]⟩,
      ← sum_attach, sum_map, mul_sum, mul_sum, sum_div]
    gcongr with P
    simp [g, hω P.2, normalizedPrimeLogWeight]
    field_simp
    rfl

  intro P _ small hP nd inj hnd s hs cross z
  let pr := w.selectedPair P hP
  let m i := (integralNodeMatrices i).map (w.ι P hP)
  have det i : (m i).det = 1 := det_map_eq_one_of_det_eq_one _ _ $ hMatrixDetNeZero i
  have unique i {x} := onePoint_eq_of_linear_annihilation
    (isCoprime_row ⟨m i, det i⟩ 0).ne_zero_or_ne_zero (hnd i) (y := x)
  let D : DivisorFiltrationData (w.A.res P).M _ :=
    ⟨m, by grind,
      fun i j h e ↦ h $ inj $ unique i $ by grind only [det_fin_two, map_apply],
      w.reduceFiltration pr ∘ u, E.R,
      fun i ↦ (w.res pr).reduce_preserves_finite_level $ hu i⟩

  have nz := (hp.intCast (R := primeFieldAlgClosure P)).ne_zero_or_ne_zero
  have off' : D.IsOffDivisor _ :=
    ⟨mt Prod.mk_eq_zero.mp $ not_and_or.mpr nz,
      fun i h ↦ hs ⟨i, unique i $ by
        grind only [DivisorFiltrationData.windowLogLinearForm]⟩⟩
  have key := (good pr D ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩).2 (p.1, p.2) $
    by simpa

  simp [g, hP, ShuktaAnalyticData.reducedSubspaceHom, NumberFieldLocalShuktaData.reduceFiltration,
    reduce_filtration_center_eq] at key small ⊢
  field_simp at small
  have lip := dist_projective_conv_le P (univ.image nd) (extend nd D.z z) z s
  rw [projective_conv_eq_divisor_fiber _ _ _ _ D nd (by simp) hnd
    (by simp [inj.extend_apply]),
    frame_eval_eq_of_cross_mul_eq _ (projective_point_rep_ne_zero _) off' cross,
    sum_image inj.injOn] at lip
  rw [add_comm _ δ]
  refine le_trans (dist_triangle ..) $ add_le_add
    (le_trans (centered_dist_le_dist (total_valuation_eq_one _) ..) $
      le_trans (dist_triangle ..) $ add_le_add
        (le_of_sq_le_sq (le_trans key ?_) dpos.le) (le_trans lip ?_)) ?_
  · nlinarith
  · simpa [inj.extend_apply, sum_add_distrib, add_comm, mul_comm] using!
      univ.sum_le_sum fun i _ ↦ le_trans (dist_triangle _ _ (z (nd i))) $
        add_le_add_left (le_trans (w.reduceFiltration_inner_eq pr ..) $ near i) _
  · rw [dist_centered_eq_abs_mean, degree_projective_conv, sum_image inj.injOn]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Public form of the rational projective-convolution approximation theorem with explicit exceptional-prime weight bound. -/
theorem exists_rational_projective_conv (w : ShuktaAnalyticData L) ω {S δ} (hS : 100 ≤ S) (hω : w.HasFiniteSupportBound ω)
    (hc : w.fieldConstant ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ}
    (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * (p.1 : 𝓞 L) + integralNodeMatrices v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (hScaledSizeComparison : 1 ≤ Hn) (log_node_abs_le_sq : Real.log Hn ≤ S) (hProjectiveHeightEstimate : ht p ≤ Real.log Hn) {y : Fin k → w.W.M.F} {R : ℝ}
    {B : Fin k → ℝ} (hy : ∀ v, w.IsRat (y v) R (B v)) (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S)
    (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.fieldConstant * (k * (R + 3)) ^ 2 * Real.log (2 * Hn * (k * (R + 3)))) ∧
      ω.HasSmallExceptionalPrimeWeight δ fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin k → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
        (∀ v, mappedFirstRowForm (w.ι P hP) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ s : OnePoint (primeFieldAlgClosure P), s ∉ Set.range nd →
        (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : primeFieldAlgClosure P) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : primeFieldAlgClosure P) → ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
          dist (w.reducedSubspaceHom P x) (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.reducedSubspaceHom P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).slopeMoment| := GaloisProjectiveConv.exists_rational_projective_conv_approx w ω hS hω hc hδ hδ₁ integralNodeMatrices hMatrixDetNeZero hap hH hp hoff hScaledSizeComparison log_node_abs_le_sq hProjectiveHeightEstimate hy hρ hB
    hΛ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationBounds

theorem total_degree_cost_le {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2) with hM
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hCountLeScaleG : N ≤ G := by linarith
  have hScalarNeZero : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hRoutedLoadUpper : M ≤ 2 * G ^ 2 := by nlinarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]
                                linarith
  have log_node_abs_le_sq : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have h1 : e * (N * G) ≤ G ^ 2 := by nlinarith
  have hk : 0 ≤ c * N * M := by positivity
  have h2 : e * (c * N * M * Real.log (2 * M / e)) ≤ 2 * c * N * M ^ 2 := by
    have :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_node_abs_le_sq hk) he.le
    have heq : e * (c * N * M * (2 * M / e)) = 2 * c * N * M ^ 2 := by field_simp
    linarith
  have hM2 : M ^ 2 ≤ 4 * G ^ 4 := by nlinarith
  have hSecondComparison := mul_le_mul hc hCountLeScaleG hScalarNeZero hRequiredSideCondition
  have hScalePowSixBound : 9 * G ^ 6 ≤ G ^ 7 := by
    have : 9 * G ^ 6 ≤ G * G ^ 6 := by bound
    linarith
  nlinarith

/-- Bounds the scaled degree defect quotient by the prime weight parameter. -/
theorem degree_defect_div_error_cube_le_lambda {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  set M := N * (G + 2) with hM
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hCountLeScaleG : N ≤ G := by linarith
  have hScalarNeZero : 0 ≤ N := by linarith
  have hRoutedLoadUpper : M ≤ 2 * G ^ 2 := by nlinarith
  have hNormNonzeroOrSign : 0 ≤ M := by positivity
  have hCountCubeBound := pow_le_pow_left₀ hScalarNeZero hCountLeScaleG 3
  have hProdScaleUpper := mul_le_mul hd hRoutedLoadUpper hNormNonzeroOrSign hRequiredSideCondition
  have hProdCubeLeTwoPowSix : d * M * N ^ 3 ≤ 2 * G ^ 6 := by
    have := mul_le_mul hProdScaleUpper hCountCubeBound (by positivity) (by positivity)
    nlinarith
  have hL : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) = 512 * (d * M * N ^ 3) * (e * I) := by
    grind
  have hR : 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := by
    bound
  have hScaledPowThirteenLePowTwenty : 1024 * G ^ 13 ≤ G ^ 20 := by
    have h7 :=
      calc (1024 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ G ^ 7 := by bound
    have := mul_le_mul_of_nonneg_right h7 (pow_nonneg hRequiredSideCondition 13)
    linarith
  have hRepresentationEq : e ^ 4 * (G / e) ^ 20 = G ^ 20 / e ^ 16 := by field_simp
  have hScalePowTwentyBound : G ^ 20 ≤ G ^ 20 / e ^ 16 := by
    bound
  have hErrorLeQuarter := pow_pos he 4
  nlinarith

/-- Bounds the exceptional prime weight ratio by one tenth under scale hypotheses. -/
theorem exceptional_weight_ratio_le_tenth {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hSampleBudgetLeGrowth : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set W := c * T * (2 * T / (e / 64)) with hW
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hCountLeScaleG : N ≤ G := by linarith
  have hScalarNeZero : 0 ≤ N := by linarith
  have hRoutedLoadUpper : M ≤ 2 * G ^ 2 := by nlinarith
  have hNormNonzeroOrSign : 0 ≤ M := by positivity
  have hTargetNonzero : 0 < T := by linarith
  have hProfileLeT : T ≤ 5 * G ^ 2 := by nlinarith
  have hErrorMulAuxWeightEq : e * W = 128 * c * T ^ 2 := by grind
  have hTermwiseComparison : T ^ 2 ≤ 25 * G ^ 4 := by nlinarith
  have hConstantLeThreshold := mul_le_mul hc hTermwiseComparison (sq_nonneg T) hRequiredSideCondition
  have hScaledPowFiveLePowSeven : 3200 * G ^ 5 ≤ G ^ 7 := by
    have hGroupVolumeUpper : (3200 : ℝ) ≤ G ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hGroupVolumeUpper (pow_nonneg hRequiredSideCondition 5)
    linarith
  have hErrorMulAuxWeightLe : e * W ≤ G ^ 7 := by nlinarith
  have hPowLeAvailableWidth : 0 ≤ e * W := by simp_all
  have hLambdaPosOfPowerLowerBound := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := by simp_all
  have hss := Real.sq_sqrt hLambdaPosOfPowerLowerBound.le
  have hBs : |B| ≤ s := Real.abs_le_sqrt hB
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have hErrorPowTenLeSq : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := (by field_simp)
      _ ≤ e ^ 2 * s := by gcongr
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by nlinarith
    simp_all
  have hPowTenLeErrorSqrt := hY.trans hXY
  have hQuantityNonneg := mul_nonneg he.le hs0
  have hBlockOrProdBound := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hBs) he.le
  have hBg : -(e * s) ≤ e * B := by
    have h : -s ≤ B := by linarith [neg_abs_le B]
    calc -(e * s) = e * (-s) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left h he.le
  have hErrorIntegralNonneg := mul_nonneg he.le hI0
  have hP : e * B + e * I + e * W ≤ e * s + 2 * G ^ 7 := by linarith only [hBlockOrProdBound, hI, hErrorMulAuxWeightLe]
  have hCoordinateSupportBound : d * (5120 * T) ≤ 25600 * G ^ 3 := by
    have h := mul_le_mul hd (show 5120 * T ≤ 5120 * (5 * G ^ 2) by linarith) (by linarith) hRequiredSideCondition
    exact h.trans (le_of_eq (by ring))
  have hScaledDenomNonneg : 0 ≤ d * (5120 * T) := by positivity
  have hConstLeScalePowSeven :=
    calc (102400 : ℝ) ≤ 100 ^ 7 := by norm_num
      _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
  have hGrowthOrRoundingBudget : 1 ≤ G ^ 3 := one_le_pow₀ hIntegrandFormula
  have hScaledCubeLePowTen : 102400 * G ^ 3 ≤ G ^ 10 := by
    have := mul_le_mul_of_nonneg_right hConstLeScalePowSeven (pow_nonneg hRequiredSideCondition 3)
    linarith
  have hAuxiliaryNumericEstimate : (102400 : ℝ) ≤ e * s := by linarith only [hScaledCubeLePowTen, hGrowthOrRoundingBudget, hPowTenLeErrorSqrt]
  have hfin : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) ≤ (e * s) * G ^ 10 := by
    have a1 : (e * s) * (51200 * G ^ 3) ≤ (e * s) * (G ^ 10 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hScaledCubeLePowTen]) hQuantityNonneg
    have a2 : 51200 * G ^ 10 ≤ (e * s) / 2 * G ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [hAuxiliaryNumericEstimate]) (by positivity)
    linarith
  have hNormEstimate := le_of_mul_le_mul_left (by
    calc e * (d * (B + I + W) * (5120 * T)) = (d * (5120 * T)) * (e * B + e * I + e * W) := by ring
      _ ≤ (d * (5120 * T)) * (e * s + 2 * G ^ 7) := mul_le_mul_of_nonneg_left hP hScaledDenomNonneg
      _ ≤ (25600 * G ^ 3) * (e * s + 2 * G ^ 7) :=
          mul_le_mul_of_nonneg_right hCoordinateSupportBound (by positivity)
      _ ≤ (e * s) * G ^ 10 := hfin
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY hQuantityNonneg
      _ = e * (e ^ 2 * Λ) := by rw [← hss]
                                ring) he
  rw [div_le_iff₀ (mul_pos (div_pos (pow_pos he 2) (by linarith)) hLambdaPosOfPowerLowerBound)]
  have hRealPartFormula : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by field_simp
                                                                                          ring
  rw [hRealPartFormula, le_div_iff₀ (by linarith)]
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.RationalFiltrationBounds
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Predicate characterizing cone elements realized by finitely supported partition filtrations. -/
def IsFiniteSupportFiltrationImage (h : NumberFieldLocalShuktaData L) (u : h.W.M.F) : Prop := ∃ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport ∧ h.W.F x = u

/-- Predicate asserting that place embeddings preserve distances between centered images of finitely supported partition filtrations. -/
def HasIsometricPartitionEmbedding (h : NumberFieldLocalShuktaData L) : Prop :=
  ∀ (p : LiftedFiltration L) (x x' : IndexedPartitionFiltration RichIndex), x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport →
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x)) ((h.toPlaceEmbedding p).centeredFiltrationLift (h.W.F x')) = dist (h.W.F x).centerBySlopeMoment (h.W.F x').centerBySlopeMoment

/-- Every number-field local Shukta datum embeds finitely supported partition filtrations isometrically at all lifted places. -/
theorem isometric_place_embedding_on_partitions (h : NumberFieldLocalShuktaData L) : HasIsometricPartitionEmbedding h := fun p _ _ hx hx' ↦
  h.dist_place_realizations_eq_centered p hx hx'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- Upper-triangular two-by-two unipotent matrix with off-diagonal entry -u. -/
def upperUnipotentShearMatrix {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- Infimum over levels of the local relative lattice defect along (s, 1) with tensor-power error E. -/
def infimalLocalShearDefect (𝔟 : SaturatedGradedFamily M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1)))
    (B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) ⊔ B.T.approx_tensor_pow E (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))))).toReal

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
open ShuktaAnalysis.TwoStageScaleEstimates

theorem quotient_factor_inequalities {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (hOriginOrSign : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (hCoarseFactorUpper : D * T ^ (12 * cS + 265) ≤ 2 * Q) (hPartitionBandOrCoefficientBound : Q ≤ 2 * U * T ^ 41) (hChosenEvenBasisUniform : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have hTargetNonzero : (0:ℝ) < T := by linarith
  have hSummationOrLowerBound : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hPowerOrMembershipBound : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab ↦ pow_le_pow_right₀ hSummationOrLowerBound hab
  have hTPowFortyOneLower : (0:ℝ) < T ^ 41 := pow_pos hTargetNonzero _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    nlinarith
  have hNormOrOrbitWitness : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    nlinarith
  have hDistinguishedDigitCondition : 0 ≤ U := by
    nlinarith
  have hFineFactorLeQ : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ hSummationOrLowerBound) hDistinguishedDigitCondition
    linarith
  have hHeightStepLower : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      nlinarith) hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        ring
      rw [e]
      have :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using hPowerOrMembershipBound 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTargetNonzero 85).le
      linarith
    nlinarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have hSixteenQuotientLe : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        ring
      rw [e]
      have :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using hPowerOrMembershipBound 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTargetNonzero (82 + 3 * cS)).le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hSixteenQuotientLe hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]
                                                                                 ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ hSummationOrLowerBound)) (by positivity)
    linarith
  exact ⟨ha, hb, (by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hCoarseMulHSqNonneg : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) hCoarseMulHSqNonneg (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hTargetNonzero (4 * (3 * cS + 30) + 4)).le
    have hWidthLowerBound : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using hPowerOrMembershipBound 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos hTargetNonzero (12 * cS + 209)).le
      linarith
    have h3 := mul_le_mul_of_nonneg_left hWidthLowerBound hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      ring
    linarith), hd, hFineFactorLeQ⟩

/-- Splits a large modulus q into coarse and intermediate factors satisfying two-stage scale inequalities. -/
theorem exists_modulus_splitting_factors {T β baseFactorW τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (hYPowLower : 1 ≤ baseFactorW)
    (hq : baseFactorW * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (hLogModulusLeTime : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (hUnitHeightBound : T ^ 41 ≤ h) (hScaledWindowGeHundred : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ coarseQuotientD limitMatchingWitness : ℕ, 1 ≤ coarseQuotientD ∧ 1 ≤ limitMatchingWitness ∧ (limitMatchingWitness : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * coarseQuotientD * T ^ (12 * cS + 265) ∧
      P * h * coarseQuotientD * T ^ 41 ≤ q ∧
      baseFactorW * (β * T ^ 3) ^ cS ≤ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ limitMatchingWitness ∧
      4 * P * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * limitMatchingWitness ∧
      4 * baseFactorW ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧
      baseFactorW * (β * T) ^ ch ≤ (limitMatchingWitness : ℝ) ∧ (limitMatchingWitness : ℝ) ≤ Real.exp T ∧
      baseFactorW * (β * T) ^ ch ≤ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * limitMatchingWitness ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ∧
      10 * baseFactorW ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (limitMatchingWitness : ℝ) ≤ q ∧ ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have hTargetNonzero : (0:ℝ) < T := by linarith
  have hSummationOrLowerBound : (1:ℝ) ≤ T := by linarith
  have hBaseFactorNonnegOrPos : (0:ℝ) < baseFactorW := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have hOneLeScale := le_trans (one_le_pow₀ hSummationOrLowerBound) hβ
  clear hβ
  have hScaleTLeBaseB := le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
  have hScaleLeBlockCount := le_mul_of_one_le_right (by linarith) hSummationOrLowerBound
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hHundredLeBaseB : 100 ≤ B := by linarith
  have hFactorBoundCond : 1 ≤ B ^ E := one_le_pow₀ hB1
  have hTPowKPos : 0 < T ^ k := pow_pos hTargetNonzero _
  have hTPowFortyOnePos : 0 < T ^ 41 := pow_pos hTargetNonzero _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have hProdScalesLeModulusQ : baseFactorW * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc baseFactorW * T ^ k * T ^ 41 * B ^ E ≤ baseFactorW * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = baseFactorW * B ^ (k + 41 + E) := by ring
      _ ≤ Q := hq
  clear hq
  have hLogQAddKBound : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ baseFactorW * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ baseFactorW * B ^ E := by nlinarith
      nlinarith [mul_pos hTPowKPos (pow_pos hTargetNonzero 41)]
    linarith
  have hTPowFortyOneLower : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ hSummationOrLowerBound
  have hWeightNonnegative : 0 < Q := by nlinarith
  set coarseQuotientD := ⌈Q / T ^ k⌉₊ with hCastBound
  set limitMatchingWitness := ⌊Q / T ^ 41⌋₊ with hFineModulusDef
  have hOneLeQuotTPowK : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ hTPowKPos]
                                             nlinarith
  have hD1 : Q / T ^ k ≤ coarseQuotientD := by bound
  have hDerivedEstimate : (coarseQuotientD : ℝ) < Q / T ^ k + 1 := by bound
  have hTerminalComparison : Q ≤ coarseQuotientD * T ^ k := by rw [div_le_iff₀ hTPowKPos] at hD1
                                                               linarith
  have hCoarseFactorUpper : (coarseQuotientD : ℝ) * T ^ k ≤ 2 * Q := by
    have : (coarseQuotientD : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (coarseQuotientD : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have hTPowFortyThreeLe : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hSummationOrLowerBound (by omega)
  have hTwoLeQuotFortyOne : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ hTPowFortyOnePos]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hTPowFortyOnePos.le
    linarith
  have hSecondDigitUniform : (limitMatchingWitness : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have hUniformFrame : Q / T ^ 41 < limitMatchingWitness + 1 := by bound
  have hChosenEvenBasisUniform : (limitMatchingWitness : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ hTPowFortyOnePos] at hSecondDigitUniform
                                                                               linarith
  have hPartitionBandOrCoefficientBound : Q ≤ 2 * limitMatchingWitness * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * limitMatchingWitness := by linarith
    rw [div_le_iff₀ hTPowFortyOnePos] at this
    linarith
  have hOneLeCastCoarseD : (1 : ℝ) ≤ coarseQuotientD := by linarith
  have hOneLeCastIntermU : (1 : ℝ) ≤ limitMatchingWitness := by linarith
  have hD0 : (0:ℝ) < coarseQuotientD := by linarith
  have hFiltrationNormNonneg : (0 : ℝ) ≤ h := by positivity
  have hOneLeTPowEightyTwo : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ hSummationOrLowerBound
  have hSquaredBoundIneq : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by linarith
    rw [e]
    bound
  have hCoarseLeMulHSq : (coarseQuotientD : ℝ) ≤ coarseQuotientD * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans hOneLeTPowEightyTwo hSquaredBoundIneq) hD0.le
    linarith
  have hBaseMulPowNonneg : 0 ≤ baseFactorW * B ^ E := by positivity
  have hBasePowLeCoarseD : baseFactorW * B ^ E ≤ coarseQuotientD := by
    have h0 : baseFactorW * B ^ E ≤ baseFactorW * B ^ E * T ^ 41 := by
      bound
    have h1 : baseFactorW * B ^ E * T ^ 41 * T ^ k ≤ coarseQuotientD * T ^ k := by
      linarith
    have h2 := le_of_mul_le_mul_right h1 hTPowKPos
    linarith
  have hTermwiseComparison : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ hSummationOrLowerBound (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this hTPowFortyOnePos.le
    linarith
  have hBasePowLeFineModulus : baseFactorW * B ^ E ≤ limitMatchingWitness := by
    have h1 := mul_le_mul_of_nonneg_left hTermwiseComparison hBaseMulPowNonneg
    have h2 : baseFactorW * B ^ E * (2 * T ^ 41) ≤ limitMatchingWitness * (2 * T ^ 41) := by
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hBasePowLeModulusQ : baseFactorW * B ^ E ≤ Q := by
    have h1 := le_trans (by linarith [one_le_pow₀ (n := 41) hSummationOrLowerBound] : (1:ℝ) ≤ 2 * T ^ 41) hTermwiseComparison
    have := mul_le_mul_of_nonneg_left h1 hBaseMulPowNonneg
    linarith
  have hX : ((coarseQuotientD * h ^ 2 : ℕ) : ℝ) = coarseQuotientD * (h : ℝ) ^ 2 := by push_cast
                                                                                      ring
  have hLowerComparison := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, hPairingSelfFormula⟩ := factor_mul_pow_bounds_of_large_exp hT hOneLeScale hB hτ hYPowLower hLowerComparison hBasePowLeFineModulus
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time, first_stage_work_le_setup_cost⟩ := factor_mul_pow_bounds_of_large_exp hT hOneLeScale hB hτ hYPowLower hLowerComparison (le_trans hBasePowLeCoarseD hCoarseLeMulHSq)
  obtain ⟨-, -, -, fourCycleCellLabels⟩ := factor_mul_pow_bounds_of_large_exp hT hOneLeScale hB hτ hYPowLower hLowerComparison hBasePowLeModulusQ
  rw [hk] at hCoarseFactorUpper
  obtain ⟨u1, hSecondComponentWitness, hTransformedWitnessIdentity, u4, hIntermULeModulusQ⟩ := quotient_factor_inequalities (H := (h : ℝ)) hT hP hOneLeCastCoarseD hFiltrationNormNonneg hScaledWindowGeHundred hCoarseFactorUpper hPartitionBandOrCoefficientBound hChosenEvenBasisUniform
  have hModulusQLeExpT := (Real.log_le_iff_le_exp hWeightNonnegative).1 hLogModulusLeTime
  refine ⟨coarseQuotientD, limitMatchingWitness, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast hOneLeCastCoarseD, by exact_mod_cast hOneLeCastIntermU, hChosenEvenBasisUniform, ?_, u1, val_table_size_le_pow, hSecondComponentWitness, hTransformedWitnessIdentity, first_block_card_le_two_pow_time, a2, hIntermULeModulusQ.trans hModulusQLeExpT, two_mul_denom_lt_pow,
    u4.trans (hIntermULeModulusQ.trans hModulusQLeExpT), hPairingSelfFormula, first_stage_work_le_setup_cost, fourCycleCellLabels, hIntermULeModulusQ, u4.trans hIntermULeModulusQ⟩
  linarith


theorem field_boxLift_lambda_and_error_bounds {T β Λ d fieldConstant : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ T) (hUniformConstantNonneg : 0 ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, hSecondTriangleEstimate, hFirstTriangleEstimate, hAuxiliaryPowerBound⟩ := boxLift_lambda_and_error_bounds (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have hTargetNonzero : (0:ℝ) < T := by linarith
  have hSummationOrLowerBound : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ hSummationOrLowerBound
  have hAggregateEquality : T ^ ch ≤ T ^ (ch + 2) := by bound
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by ring
    nlinarith
  have hdR :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : fieldConstant * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    by nlinarith
  have hScalarNeZero : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    bound
  have hX : N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      calc fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (fieldConstant * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          by gcongr
        _ = _ := by ring
    linarith
  have hQuantityNonneg : 0 ≤ N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) hZeroTermFiniteOrScalePos)
  refine ⟨(div_le_div_of_nonneg_right (by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + fieldConstant * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        by gcongr
      _ = _ := by ring) (by positivity)).trans t1, t2, hSecondTriangleEstimate, ?_, hX.trans hAuxiliaryPowerBound⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field ShuktaAnalysis.TwoStageScaleEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Upgrades a digit pattern lift family to an approximate projective pair sharing the same lift map. -/
theorem exists_projectivePair_of_patternLift (w : ShuktaAnalyticData L) sc {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.DigitPatternLiftFamily sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (hTorsionOrPointwiseSum : w.HasFiniteSupportBound sc.ω) (hs : IsBoundedDecreasingDigitProfile sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hCoordinateApproximation : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (log_node_abs_le_sq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.HasApproximateProjectivePair sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hTorsionOrPointwiseSum, hs, hl, hsupp, hCoordinateApproximation, log_node_abs_le_sq⟩, h⟩

theorem mul_pow_le_d_mul_pow_add_two {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := by bound
  have h2 : 0 ≤ Y * B ^ (k + 2) := by positivity
  nlinarith

/-- Refined analytic scale package with cubed temperature parameter sc.T ^ 3 for shear-invariance subproblems. -/
def cubedScaleParams (sc : DigitApproximationScales) (g : IsScaledIntegral) cS ch (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : DigitApproximationScales where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  has_bounded_filtration_support := sc.has_bounded_filtration_support
  one_le_digit_depth := sc.one_le_digit_depth
  depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans (card_mul_le_cubic_budget sc.hundred_le_scale)
  hundred_le_scale := sc.hundred_le_scale.trans (card_mul_le_cubic_budget sc.hundred_le_scale)
  scale_le_size_bound := by
    have := (two_mul_and_cube_le_beta_mul_pow sc.hundred_le_scale hβ (2 * ch + 3 * cS + 37)).2
    simp_all
  entropy_drop_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  error_le_scale_bound := inv_pow_three_cS_add_three_le sc.hundred_le_scale cS
  mismatch_tolerance_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  mismatch_le_error_ratio_pow := inv_pow_four_mul_le_div_cube_pow sc.hundred_le_scale cS
  weight_normalizer_ge_error_ratio := hΛ

/-- Refined analytic scale package with doubled temperature parameter 2 * sc.T and error (sc.T ^ 30)⁻¹. -/
def doubledScaleParams (sc : DigitApproximationScales) (g : IsScaledIntegral) cS ch (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : DigitApproximationScales where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  has_bounded_filtration_support := sc.has_bounded_filtration_support
  one_le_digit_depth := sc.one_le_digit_depth
  depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans (by linarith [sc.hundred_le_scale])
  hundred_le_scale := by linarith [sc.hundred_le_scale]
  scale_le_size_bound := by
    have := (two_mul_and_cube_le_beta_mul_pow sc.hundred_le_scale hβ (2 * ch + 3 * cS + 37)).1
    simp_all
  entropy_drop_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _)
  error_le_scale_bound := (inv_pow_thirty_and_twelve_cS_le sc.hundred_le_scale cS).1
  mismatch_tolerance_pos := lt_min sc.mismatch_tolerance_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_scale]) _))
  mismatch_le_error_ratio_pow := (min_le_right _ _).trans (inv_pow_thirty_and_twelve_cS_le sc.hundred_le_scale cS).2
  weight_normalizer_ge_error_ratio := hΛ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ModulusSplittingScales
end
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Establishes Pythagorean distance, additive cone pairing, and box-sum distributivity for families supported on independent coordinates. -/
theorem finset_box_dist_sq_and_pairing_eq_sum (h : NumberFieldLocalShuktaData L) {σ : Type} [Fintype σ] {Γ : σ → Type} {indepCoords : ∀ α, DigitSampleSpace → Γ α} (hI : IsIndependentDigitFamily indepCoords)
    {x x' : σ → h.W.M.F} (hx : ∀ α, IsFixedOverVariable (indepCoords α) (x α) ∧ IsNonpositiveOnFixedPoints (x α))
    (hx' : ∀ α, IsFixedOverVariable (indepCoords α) (x' α) ∧ IsNonpositiveOnFixedPoints (x' α)) :
    dist (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') = ∑ α, conePairing (x α) (x' α) ∧
      finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ x' = finsetBoxFold Finset.univ fun α ↦ x α ⊞₂ x' α := by
  haveI := h.extended_filtered_system_is_dense
  have hcone : ∀ α, IsBoxCone {y : h.W.M.F | IsFixedOverVariable (indepCoords α) y ∧ IsNonpositiveOnFixedPoints y} := by
    intro α
    refine ⟨⟨fun g _ ↦ digit_smul_zero g, fun p _ ↦ by simp⟩, ?_, ?_⟩
    · rintro c y ⟨hy, hm⟩
      refine ⟨fun g hg ↦ ?_, h.replication_bound_smul_box.2.2 c y hm⟩
      rw [smul_comm, hy g hg]
    · rintro y ⟨hy, hm⟩ z ⟨hz, hz'⟩
      refine ⟨fun g hg ↦ ?_, h.replication_bound_smul_box.2.1 y z hm hz'⟩
      rw [smul_box_eq, hy g hg, hz g hg]
  have h0 : IsFixedOverVariable (fun _ : DigitSampleSpace ↦ ()) (0 : h.W.M.F) := fun g _ ↦ digit_smul_zero g
  obtain ⟨-, hd, hip, hConvolutionClosed⟩ := finset_box_independent_cones (W := h.W) hI (DigitProbability.indep_const_of_local (Loc.indexedSubspaceProduct hI.1)) hcone (fun α y hy ↦ ⟨hy.2, hy.1⟩) hx hx' h0 h0
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

theorem exists_disjoint_move_of_finite_support (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {I₀ shiftedLiftPair : Finset RichIndex} (hd : Disjoint I₀ shiftedLiftPair)
    {a : IndexedPartitionFiltration RichIndex} (ha : a.HasFiniteFiltrationSupport) (hu : IsFixedOffCoordinates I₀ (h.W.F a)) {x : h.W.M.F} (hx : IsFixedOffCoordinates shiftedLiftPair x)
    (hx0 : x.slopeMoment = 0) : (h.toPlaceEmbedding p).b (h.W.F a) ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := norm_move_eq_of_disjoint_support haI (I \ I₀) (I ∪ I₀ ∪ shiftedLiftPair) (fun n hn ↦ by simp_all)
  have hExcludedSupportDisjointBase : Disjoint T' I₀ := by simp_all
  have hExcludedSupportDisjointLift : Disjoint T' shiftedLiftPair := by simp_all
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hExcludedSupportDisjointBase.symm⟩)
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.act_on_realized_test_function _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with hFirstMovedInputEq
  set I₂ := (I \ (I \ I₀)) ∪ T' with hSecondExpIntegralDef
  have hI₂ : Disjoint I₂ shiftedLiftPair := by
    refine Finset.disjoint_union_left.mpr ⟨?_, hExcludedSupportDisjointLift⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    simp
  have hFirstMovedInputFiniteSupport : p₂.HasFiniteFiltrationSupport := ⟨I₂, hp₂⟩
  have hvol := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope x x).2.1
  set β := (h.toPlaceEmbedding p).b (h.W.F a) ((h.toPlaceEmbedding p).centeredFiltrationLift x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : IndexedPartitionFiltration RichIndex) (K : Finset RichIndex), q.IsSupportedFiltration K ∧ Disjoint K shiftedLiftPair ∧
      radialNorm (h.W.F q) ^ 2 = N * radialNorm (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.toPlaceEmbedding p).b (h.W.F q) ((h.toPlaceEmbedding p).centeredFiltrationLift x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => grind
    | succ N hN ih =>
      obtain ⟨q, K, hNormalizedConeMembership, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := norm_move_eq_of_disjoint_support hp₂ I₂ (I₂ ∪ K ∪ shiftedLiftPair) (fun n hn ↦ by aesop)
      have hp₃' := hp₃.isSupported_subset_mono (by intro n hn
                                                   simp at hn ⊢
                                                   tauto)
      have hNewSupportDisjointLift : Disjoint J' shiftedLiftPair := by simp_all
      have hAccumulatedSupportDisjointNext : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by grind) hJ').symm
      have hgx :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, hNewSupportDisjointLift.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.act_on_realized_test_function _ _ hFirstMovedInputFiniteSupport]
      have hFilterOrSupportCondition : q.HasFiniteFiltrationSupport := ⟨K, hNormalizedConeMembership⟩
      have hSecondMovedInputFiniteSupport : (p₂.move g.1).HasFiniteFiltrationSupport := ⟨J', hp₃'⟩
      have hScalarSignOrAnnihilation := (h.W.realization_mean_zero_and_norm hFilterOrSupportCondition).1
      have hNonzeroOrCentered := (h.W.realization_mean_zero_and_norm hSecondMovedInputFiniteSupport).1
      have hMovedRealizationNormEq : radialNorm (h.W.F (p₂.move g.1)) = radialNorm (h.W.F a) := by
        rw [(h.W.realization_mean_zero_and_norm hSecondMovedInputFiniteSupport).2, IndexedPartitionFiltration.HasFiniteFiltrationSupport.norm_move_eq hFirstMovedInputFiniteSupport (g.2),
          ← (h.W.realization_mean_zero_and_norm hFirstMovedInputFiniteSupport).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', hNormalizedConeMembership.add hp₃' hAccumulatedSupportDisjointNext, Finset.disjoint_union_left.mpr ⟨hK, hNewSupportDisjointLift⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ hNormalizedConeMembership hp₃' hAccumulatedSupportDisjointNext, radial_norm_sq_box, h.W.realizations_orthogonal_of_disjoint hNormalizedConeMembership hp₃' hAccumulatedSupportDisjointNext, hn, hMovedRealizationNormEq]
        push_cast
        ring
      · rw [h.W.add K J' q _ hNormalizedConeMembership hp₃' hAccumulatedSupportDisjointNext]
        have hConvolutionClosed := centered_lift_pairing_of_ray_bounds (h.toPlaceEmbedding p) hScalarSignOrAnnihilation hNonzeroOrCentered (by
          intro t
          by_cases ht : t = 0
          · simp_all
          · have hTestScalarRealPos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht hFilterOrSupportCondition
            have hThirdDirectionNe := h.W.scale t (p₂.move g.1) ht hSecondMovedInputFiniteSupport
            have hqs : (q.scaleFiltration t).HasFiniteFiltrationSupport := ⟨K, hNormalizedConeMembership.scaleFiltration hTestScalarRealPos⟩
            have hus : ((p₂.move g.1).scaleFiltration t).HasFiniteFiltrationSupport := ⟨J', hp₃'.scaleFiltration hTestScalarRealPos⟩
            rw [← hsq, ← hThirdDirectionNe, hI p _ _ hqs hus, center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hqs).1,
              center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hus).1, hsq, hThirdDirectionNe, dist_scale_cone_points]) hvol
        have hb' : (h.toPlaceEmbedding p).b (h.W.F (p₂.move g.1)) ((h.toPlaceEmbedding p).centeredFiltrationLift x) = β := by
          rw [hu', FilteredSubspaceSystem.smul_eq_act_on_filtration]
          conv_lhs => rw [← hgx, FilteredSubspaceSystem.smul_eq_act_on_filtration, PlaceEmbeddingEquivariance.ultralimit_projection_equivariant h p g x,
            PlaceEmbeddingEquivariance.ultralimit_pairing_equivariant h p g (h.W.F a) ((h.toPlaceEmbedding p).centeredFiltrationLift x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := radialNorm (h.W.F a) * radialNorm x with hc
  have hc0 : 0 ≤ c := mul_nonneg (radial_norm_nonneg _) (radial_norm_nonneg _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := by simp_all
  have hSquaredRatioLtSampleCount : (c / β) ^ 2 < N := by
    rw [hN]
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, hNormalizedConeMembership, -, hn, hb⟩ := key N hN1
  have hScalarSignOrAnnihilation := (h.W.realization_mean_zero_and_norm ⟨K, hNormalizedConeMembership⟩).1
  have habs := (h.toPlaceEmbedding p).abs_busemann_le_norm_mul_dist (h.W.F q) ((h.toPlaceEmbedding p).centeredFiltrationLift x)
  rw [(h.toPlaceEmbedding p).dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hScalarSignOrAnnihilation, center_eq_self_of_slope_moment_zero hx0] at habs
  have h1 := hb.trans (le_abs_self _ |>.trans habs)
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 :=
    pow_le_pow_left₀ (mul_nonneg hPositiveNormOrScale.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    nlinarith
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at hSquaredRatioLtSampleCount
  linarith

theorem exists_disjoint_sum_of_renamed_inputs (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep Z Z') {a : IndexedPartitionFiltration RichIndex} (ha : a.HasFiniteFiltrationSupport) (hu : IsFixedOverVariable Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedOverVariable Z' x)
    (hx0 : x.slopeMoment = 0) : (h.toPlaceEmbedding p).b (h.W.F a) ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ 0 := by
  classical
  obtain ⟨B, hIndependentLiftSpecification, hSliceLiftComplement⟩ := integerNodeProjectiveConv.exists_lift_of_slice_tuple_mem_up
  have hon := DigitProbabilityLemmas.determined_on_moved_block hIndependentLiftSpecification B.g⁻¹
  have hoff := DigitProbabilityLemmas.local_off_moved_block hSliceLiftComplement B.g⁻¹
  rw [DigitProbabilityLemmas.move_block_inv_eq_base] at hon hoff
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hoff.1
  have hComplementDeterminesRenamedInput : complCoordPartition B.I ≤ Setoid.ker (renameDigits B.g⁻¹ Z') := by
    simpa [DigitBlock.IsLocalOffBlock, DigitBlock.offBlockSetoid, DigitBlock.replicatedSupport, ConstraintTerm.move_one_eq_self] using hoff.2
  have hShiftedInputSupport : DependsOn (renameDigits B.g⁻¹ Z') ((J \ B.I : Finset RichIndex) : Set RichIndex) := by
    intro ω ω' hω
    let hybridConfig : DigitSampleSpace := fun n ↦ if n ∈ B.I then ω' n else ω n
    have h1 :=
      hComplementDeterminesRenamedInput (show (fun n : {n // n ∉ B.I} ↦ hybridConfig n.1) = fun n : {n // n ∉ B.I} ↦ ω n.1 from
        funext fun n ↦ by simp [hybridConfig, n.2])
    have h2 : renameDigits B.g⁻¹ Z' hybridConfig = renameDigits B.g⁻¹ Z' ω' := shift_scale_tendsto_atTop (fun n hn ↦ by
      aesop)
    rw [← h1, h2]
  have hu₁ := (hu.smul B.g⁻¹).fixed_off_of_depends_on (by
    rw [depends_on_iff_kernel_support]
    simpa)
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.act_on_realized_test_function _ _ ha]
  rw [hF] at hu₁
  have hb := exists_disjoint_move_of_finite_support hI p Finset.disjoint_sdiff (ha.move ((B.g⁻¹).2))
    hu₁ ((hx.smul B.g⁻¹).fixed_off_of_depends_on hShiftedInputSupport) (by rw [(law_mean_invariant_under_action (W := h.W) B.g⁻¹ x).2, hx0])
  rw [← hF, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, PlaceEmbeddingEquivariance.ultralimit_projection_equivariant h p B.g⁻¹ x,
    PlaceEmbeddingEquivariance.ultralimit_pairing_equivariant h p B.g⁻¹ (h.W.F a) ((h.toPlaceEmbedding p).centeredFiltrationLift x)] at hb
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {Γ Δ : Type}

/-- Independence and the fixedness conditions give a centered lift comparison for the convolved filtrations. -/
theorem centered_lift_box_of_independent_inputs (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep Z Z')
    {a : IndexedPartitionFiltration RichIndex} (ha : a.HasFiniteFiltrationSupport) (hu : IsFixedOverVariable Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedOverVariable Z' x) (hx0 : x.slopeMoment = 0) :
    integratedDegreeDefect (h.toPlaceEmbedding p) (h.W.F a) x = 0 := by
  haveI := h.extended_filtered_system_is_dense
  have hip := pairing_eq_zero_of_indep integerNodeProjectiveConv (admissible_realization_replication_bound ha) hu hx
  have hnn := reduction_rank_gain_nonneg (h.toPlaceEmbedding p) ((h.W.realization_mean_zero_and_norm ha).1) hx0
  have hb := exists_disjoint_sum_of_renamed_inputs hI p integerNodeProjectiveConv ha hu hx hx0
  grind [integratedDegreeDefect]

/-- Independent inputs give a pairing comparison at the chosen place. -/
theorem place_pairing_of_independent_inputs (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep Z Z')
    {a : IndexedPartitionFiltration RichIndex} (ha : a.HasFiniteFiltrationSupport) (hu : IsFixedOverVariable Z (h.W.F a)) {x : h.W.M.F} (hx : IsFixedOverVariable Z' x) (hx0 : x.slopeMoment = 0)
    {y : h.W.M.F} (hy : y.slopeMoment = 0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x) + conePairing y (h.W.F a) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (x ⊞₂ h.W.F a)) := by
  have hd := centered_lift_box_of_independent_inputs hI p integerNodeProjectiveConv ha hu hx hx0
  have h' := dist_lift_geodesic_le_of_defect (h.toPlaceEmbedding p) hy hx0 (h.W.realization_mean_zero_and_norm ha).1
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

theorem IsFiniteSupportFiltrationImage.slope_moment_zero {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) : u.slopeMoment = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.realization_mean_zero_and_norm hx).1

theorem IsFiniteSupportFiltrationImage.replication_bound {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) : IsNonpositiveOnFixedPoints u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact admissible_realization_replication_bound hx

theorem IsFiniteSupportFiltrationImage.smul {u : h.W.M.F} (hu : IsFiniteSupportFiltrationImage h u) (t : ℝ≥0) : IsFiniteSupportFiltrationImage h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨IndexedPartitionFiltration.inducedConstruction, ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩, ?_⟩
    rw [zero_smul_cone_point]
    exact h.W.realization_zero_test_function
  · refine ⟨x.scaleFiltration t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, hFiniteSupportRealization⟩ := hx
    exact ⟨I, hFiniteSupportRealization.scaleFiltration (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem finite_support_image_of_local_expansion {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) : IsFiniteSupportFiltrationImage h (kernelPartitionFiltration h.W Z) := ⟨_, kernel_partition_admissible_of_local integerNodeProjectiveConv, rfl⟩

theorem finite_support_image_negate_input (B : DigitBlock) : IsFiniteSupportFiltrationImage h (B.negateInput h.W) := by
  have hg := B.g.2
  exact ⟨(IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I).move B.g.1, (digit_complement_input_admissible B.I).move hg, (h.W.act_on_realized_test_function B.g (digit_complement_input_admissible B.I)).symm⟩

theorem IsFiniteSupportFiltrationImage.normalizationIso (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {u u'} (hu : IsFiniteSupportFiltrationImage h u) (hu' : IsFiniteSupportFiltrationImage h u') :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift u) ((h.toPlaceEmbedding p).centeredFiltrationLift u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hx).1, center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hx').1]

/-- Opposite finite support images give opposite centered lifts at the selected place. -/
theorem IsFiniteSupportFiltrationImage.centered_lifts_opposite_of_finite_support (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {u u'} (hu : IsFiniteSupportFiltrationImage h u)
    (hu' : IsFiniteSupportFiltrationImage h u') (t : ℝ≥0) :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (t • u)) ((h.toPlaceEmbedding p).centeredFiltrationLift (t • u')) = t * dist u u' := by
  rw [(hu.smul t).normalizationIso hI p (hu'.smul t), dist_scale_cone_points]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Shearing and switching locally uniform inputs transfer a cone pairing lower bound to the pairing at the chosen place. -/
theorem place_pairing_lower_bound_of_shear {h : NumberFieldLocalShuktaData L} (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ baseLabelType auxiliaryLabelType baseInputType quotientLabelType blockLabelType : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype baseLabelType] [Fintype auxiliaryLabelType] [Fintype baseInputType] [Fintype quotientLabelType] [Fintype blockLabelType]
    (m : (DigitSampleSpace → Γ) → h.W.M.F) (hm : IsEquivariantReplicationFamily m) {s : ℝ≥0} (hle : Le m fun E ↦ s • kernelPartitionFiltration h.W E)
    (hmp : ∀ E, IsLocallyUniform E → IsFiniteSupportFiltrationImage h (m E)) (shearFiltrationMap : (DigitSampleSpace → Γ) → h.W.M.F) (hTermBudgetBounds : Eqv shearFiltrationMap)
    (hShearImageReplicationBound : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (shearFiltrationMap E))
    (Z : DigitSampleSpace → Γ) (G : DigitSampleSpace → baseLabelType) (Y₀ : DigitSampleSpace → auxiliaryLabelType) (U : DigitSampleSpace → baseInputType) (tripleDifferenceQuotient : DigitSampleSpace → quotientLabelType) (W : DigitSampleSpace → blockLabelType)
    (hNoiseBaseAuxJointUniform : IsLocallyUniform (commonRefinement Z (commonRefinement G Y₀))) (hZU : IsLocallyUniform (commonRefinement Z (commonRefinement U (commonRefinement tripleDifferenceQuotient W)))) (hBaseDeterminedByBaseLabel : IsDeterminedBy U G)
    (hDifferenceQuotientIdentity : IsDeterminedBy tripleDifferenceQuotient (commonRefinement G Y₀)) (hW : IsDeterminedBy W (commonRefinement G Y₀))
    {hCompShiftU e₀ quotientFiltration movedQuotientFiltration targetQuotientFiltration : h.W.M.F} (heU : IsFixedOverVariable U hCompShiftU) (he₀ : IsFixedOverVariable (commonRefinement U tripleDifferenceQuotient) e₀) (hQuotientFiltrationFixed : IsFixedOverVariable tripleDifferenceQuotient quotientFiltration)
    (hMovedQuotientFixedOverBlockPair : IsFixedOverVariable (commonRefinement tripleDifferenceQuotient W) movedQuotientFiltration) (hTargetQuotientFixedOverBaseLabel : IsFixedOverVariable G targetQuotientFiltration) (hBaseShiftCenteredOnFixedPoints : IsNonpositiveOnFixedPoints hCompShiftU) (hInitialCenteredOnFixedPoints : IsNonpositiveOnFixedPoints e₀)
    (hQuotientCenteredOnFixedPoints : IsNonpositiveOnFixedPoints quotientFiltration) (hMovedBoxCenteredOnFixedPoints : IsNonpositiveOnFixedPoints movedQuotientFiltration) (hTargetBoxCenteredOnFixedPoints : IsNonpositiveOnFixedPoints targetQuotientFiltration)
    (κ : baseInputType × quotientLabelType → Γ) (κ' : baseLabelType → Γ) (σ : DigitRenamingGroup) (hActionFixesShiftInput : renameDigits σ Z = Z) (hSwitchFixesBaseInput : renameDigits σ U = U) (hSwitchRenamesBlockInput : renameDigits σ W = W)
    (hShiftActionFormula : σ • quotientFiltration = movedQuotientFiltration) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.toPlaceEmbedding p).centeredFiltrationLift (hCompShiftU ⊞₂ quotientFiltration)) ((h.toPlaceEmbedding p).centeredFiltrationLift (e₀ ⊞₂ quotientFiltration)) ≤ η)
    (hInitialShearPairingLowerBound : γ₁ ≤ conePairing (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ((e₀ ⊞₂ quotientFiltration) ⊞₂ m Z))
    (ho : dist (shearFiltrationMap (renameDigits σ fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ⊞₂ kernelPartitionFiltration h.W W)
      (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) ⊞₂ kernelPartitionFiltration h.W W) ≤ o)
    (ho' : dist movedQuotientFiltration targetQuotientFiltration ≤ o') (hMovedQuotientNegatePairingLower : ∀ B : DigitBlock, B.Is W → -γ₂ ≤ conePairing movedQuotientFiltration (B.negateInput h.W))
    (hShiftNonneg : radialNorm ((hCompShiftU ⊞₂ movedQuotientFiltration) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - radialNorm (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) * (η + o') - o * ϱ ≤
      (h.toPlaceEmbedding p).b (shearFiltrationMap fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))
        ((h.toPlaceEmbedding p).centeredFiltrationLift (m (fun ω ↦ Z ω + κ' (G ω)) ⊞₂ ((hCompShiftU ⊞₂ targetQuotientFiltration) ⊞₂ s • kernelPartitionFiltration h.W G))) := by
  classical
  haveI : h.W.IsDense := h.extended_filtered_system_is_dense
  have hBaseShiftCenteredOnFixedPoints := hBaseShiftCenteredOnFixedPoints.slopeMoment
  have hInitialCenteredOnFixedPoints := hInitialCenteredOnFixedPoints.slopeMoment
  have hQuotientCenteredOnFixedPoints := hQuotientCenteredOnFixedPoints.slopeMoment
  have hMovedBoxCenteredOnFixedPoints := hMovedBoxCenteredOnFixedPoints.slopeMoment
  have hTargetBoxCenteredOnFixedPoints := hTargetBoxCenteredOnFixedPoints.slopeMoment
  obtain ⟨hAuxiliaryInputUniform, hBaseQuotientBlockUniform, hNoiseIndependentOfBaseQuotientBlock⟩ := locally_uniform_pair_iff.1 hZU
  obtain ⟨-, hBaseAuxPairUniform, hNoiseIndependentOfBaseAuxPair⟩ := locally_uniform_pair_iff.1 hNoiseBaseAuxJointUniform
  obtain ⟨hBaseLabelUniform, -, -⟩ := locally_uniform_pair_iff.1 hBaseAuxPairUniform
  have hBaseQuotientDeterminedByFullInput : IsDeterminedBy (commonRefinement U tripleDifferenceQuotient) (commonRefinement U (commonRefinement tripleDifferenceQuotient W)) := fun ω ω' hh ↦ by
    simp only [Prod.mk.injEq] at hh ⊢
    exact ⟨hh.1, hh.2.1⟩
  have hNoiseIndependentOfBaseQuotient := hNoiseIndependentOfBaseQuotientBlock.mono (DigitProbabilityLemmas.determined_by_refl Z) hBaseQuotientDeterminedByFullInput
  have hNoiseIndependentOfBaseLabel := hNoiseIndependentOfBaseAuxPair.mono (DigitProbabilityLemmas.determined_by_refl Z) (DigitProbabilityLemmas.determined_by_pair_left G Y₀)
  obtain ⟨-, hYW, hBaseIndependentOfQuotientBlock⟩ := locally_uniform_pair_iff.1 hBaseQuotientBlockUniform
  obtain ⟨-, -, hQuotientIndependentOfBlock⟩ := locally_uniform_pair_iff.1 hYW
  have hBaseQuotientIndependentOfBlock := (Indep.box_assoc_on_compatible_points hBaseIndependentOfQuotientBlock hQuotientIndependentOfBlock).1
  have hfr : IsDeterminedBy (commonRefinement (commonRefinement U tripleDifferenceQuotient) W) (commonRefinement U (commonRefinement tripleDifferenceQuotient W)) := by grind [IsDeterminedBy]
  have hCoordinateFactorization := hNoiseIndependentOfBaseQuotientBlock.mono (DigitProbabilityLemmas.determined_by_refl Z) hfr
  have hJointInputIndependentOfBlock := (Indep.box_assoc_on_compatible_points hCoordinateFactorization hBaseQuotientIndependentOfBlock).1
  obtain ⟨-, hAuxiliaryLiftBound, -⟩ := locally_uniform_pair_iff.1 hYW
  have hSelectedWitness := hJointInputIndependentOfBlock.symm
  have hFunctionEquality : IsDeterminedBy (commonRefinement U tripleDifferenceQuotient) (commonRefinement G Y₀) := by grind [IsDeterminedBy]
  let f : baseLabelType × auxiliaryLabelType → Γ := fun c ↦ if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, tripleDifferenceQuotient hc.choose) else 0
  have hf : ∀ ω, κ (U ω, tripleDifferenceQuotient ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (hFunctionEquality _ _ hc.choose_spec)).symm
  have hSubgradBound := Indep.shearTransform hAuxiliaryInputUniform hNoiseIndependentOfBaseAuxPair (fun c ↦ Equiv.addRight (f c))
  have hRatioFactorization : (fun ω ↦ Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) := by
    funext ω
    simp [hf ω]
  rw [hRatioFactorization] at hSubgradBound
  obtain ⟨hSeqDefectEq, hShearIndependentOfLabelPair⟩ := hSubgradBound
  have hShearedInputIndependentOfBaseLabel := hShearIndependentOfLabelPair.mono (DigitProbabilityLemmas.determined_by_refl (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) (DigitProbabilityLemmas.determined_by_pair_left G Y₀)
  have hBaseShearUniformAndIndependent := Indep.shearTransform hAuxiliaryInputUniform hNoiseIndependentOfBaseLabel (fun c ↦ Equiv.addRight (κ' c))
  obtain ⟨hLocallyUniformAfterShear, hBaseShearIndependent⟩ := hBaseShearUniformAndIndependent
  have replicationWitness := hShearImageReplicationBound (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) hSeqDefectEq
  have hy0 := replicationWitness.slopeMoment
  have hComponentConditions := hTermBudgetBounds.idempotent_fixes_image hSeqDefectEq
  have hIntegralPresentation := hmp Z hAuxiliaryInputUniform
  have hIntegralImageMomentZero := hIntegralPresentation.slope_moment_zero
  have hIntegralImageReplicationBound : IsNonpositiveOnFixedPoints (m Z) := hIntegralPresentation.replication_bound
  have hIntegralImageFixed : IsFixedOverVariable Z (m Z) := hm.eqv.idempotent_fixes_image hAuxiliaryInputUniform
  have hPartitionCompatibility : IsDeterminedBy (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) (commonRefinement Z (commonRefinement U tripleDifferenceQuotient)) := by grind [IsDeterminedBy]
  have hvol : ∀ u0 : h.W.M.F, (h.toPlaceEmbedding p).integerMatrixDegreeDefect ((h.toPlaceEmbedding p).centeredFiltrationLift u0) = 0 := fun u0 ↦ ((h.toPlaceEmbedding p).centered_lift_metric_and_slope u0 u0).2.1
  have hConePairingLePlacePairing : ∀ a u0 : h.W.M.F, a.slopeMoment = 0 → u0.slopeMoment = 0 → conePairing a u0 ≤ (h.toPlaceEmbedding p).b a ((h.toPlaceEmbedding p).centeredFiltrationLift u0) := fun a u0 ha hp ↦ by
    have := ((h.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds a u0).1
    rwa [center_eq_self_of_slope_moment_zero ha, center_eq_self_of_slope_moment_zero hp] at this
  have hComparisonInequality : ∀ a b : h.W.M.F, (a ⊞₂ b).slopeMoment = a.slopeMoment + b.slopeMoment := fun a b ↦ ValuedFiltration.slope_moment_box_add a b
  have hScalarSignOrAnnihilation : ((e₀ ⊞₂ quotientFiltration) ⊞₂ m Z).slopeMoment = 0 := by simp only [hComparisonInequality, hInitialCenteredOnFixedPoints, hQuotientCenteredOnFixedPoints, hIntegralImageMomentZero, add_zero]
  have c1 : γ₁ ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift ((e₀ ⊞₂ quotientFiltration) ⊞₂ m Z)) := hInitialShearPairingLowerBound.trans (hConePairingLePlacePairing _ _ hy0 hScalarSignOrAnnihilation)
  have hp0 : (hCompShiftU ⊞₂ quotientFiltration).slopeMoment = 0 := by simp only [hComparisonInequality, hBaseShiftCenteredOnFixedPoints, hQuotientCenteredOnFixedPoints, add_zero]
  have hInitialBoxMomentZero : (e₀ ⊞₂ quotientFiltration).slopeMoment = 0 := by simp only [hComparisonInequality, hInitialCenteredOnFixedPoints, hQuotientCenteredOnFixedPoints, add_zero]
  have hpf : IsFixedOverVariable (commonRefinement U tripleDifferenceQuotient) (hCompShiftU ⊞₂ quotientFiltration) :=
    (fixed_over_variable_is_closed_cone _).1.box _ (heU.mono (DigitProbabilityLemmas.determined_by_pair_left U tripleDifferenceQuotient)) _ (hQuotientFiltrationFixed.mono (DigitProbabilityLemmas.determined_by_pair_right U tripleDifferenceQuotient))
  obtain ⟨filtration_scale_zero_family, hpz, hIntegralFiltrationEq⟩ := hIntegralPresentation
  have hDerivedBoundOrVanishing : integratedDegreeDefect (h.toPlaceEmbedding p) (m Z) (hCompShiftU ⊞₂ quotientFiltration) = 0 := by
    rw [← hIntegralFiltrationEq]
    exact centered_lift_box_of_independent_inputs hI p hNoiseIndependentOfBaseQuotient hpz (hIntegralFiltrationEq ▸ hIntegralImageFixed) hpf hp0
  have hSecondComparisonInequality : integratedDegreeDefect (h.toPlaceEmbedding p) (m Z) (e₀ ⊞₂ quotientFiltration) = 0 := by
    rw [← hIntegralFiltrationEq]
    exact centered_lift_box_of_independent_inputs hI p hNoiseIndependentOfBaseQuotient hpz (hIntegralFiltrationEq ▸ hIntegralImageFixed) ((fixed_over_variable_is_closed_cone _).1.box _ he₀ _ (hQuotientFiltrationFixed.mono (DigitProbabilityLemmas.determined_by_pair_right U tripleDifferenceQuotient))) hInitialBoxMomentZero
  have hTransportedIdentity : γ₁ - radialNorm (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) * η ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift ((hCompShiftU ⊞₂ quotientFiltration) ⊞₂ m Z)) := by
    have hh := abs_lift_pairing_error_le (h.toPlaceEmbedding p) hy0 (hvol ((hCompShiftU ⊞₂ quotientFiltration) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ quotientFiltration) ⊞₂ m Z))
    have := mul_le_mul_of_nonneg_left ((centered_box_dist_le_of_pairing_bounds (h.toPlaceEmbedding p) hp0 hInitialBoxMomentZero hIntegralImageMomentZero hDerivedBoundOrVanishing hSecondComparisonInequality).trans hη) (radial_norm_nonneg (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B, hBlockRealizesInput, hLiftComplementCompatibility⟩ := hAuxiliaryLiftBound.exists_lift_of_slice_tuple_mem_up hSelectedWitness
  have hBlockTopEqPartition : B.top h.W = kernelPartitionFiltration h.W W := DigitBlock.Is.top (W := h.W) hBlockRealizesInput
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (B.top h.W) (B.negateInput h.W) := DigitBlock.opposite_pairs (W := h.W) B
  have hsum : B.top h.W ⊞₂ B.negateInput h.W = 0 := hPreservedCondition
  have hsum' : B.negateInput h.W ⊞₂ B.top h.W = 0 := by rw [cone_box_comm]
                                                        exact hsum
  have hBlockTopFiniteSupport : IsFiniteSupportFiltrationImage h (B.top h.W) := hBlockTopEqPartition ▸ finite_support_image_of_local_expansion hBlockRealizesInput.localExpansion
  have hBlockNegateFiniteSupport : IsFiniteSupportFiltrationImage h (B.negateInput h.W) := finite_support_image_negate_input B
  have hTopMomentZero : (B.top h.W).slopeMoment = 0 := hBlockTopFiniteSupport.slope_moment_zero
  have hNegatedTopMomentZero : (B.negateInput h.W).slopeMoment = 0 := hBlockNegateFiniteSupport.slope_moment_zero
  have hDigitFiltrationCentered := DigitBlock.replication_bound (W := h.W) B
  have hon := DigitBlock.finitely_supported_top (W := h.W) B
  have hoff : ∀ u0 : h.W.M.F, IsFixedOverVariable (commonRefinement Z (commonRefinement U tripleDifferenceQuotient)) u0 → B.IsOffDivisor h.W u0 := fun u0 hp ↦ IsFixedOverVariable.complCoordPartition (W := h.W) hp hLiftComplementCompatibility
  have hShearedFiltrationOffBlock : B.IsOffDivisor h.W (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) := hoff (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) (hComponentConditions.mono hPartitionCompatibility)
  have hyk := away_compatible_with_opposite hPreservedCondition ⟨hDigitFiltrationCentered.1, hon.1⟩ ⟨hDigitFiltrationCentered.2, hon.2⟩ hShearedFiltrationOffBlock
  set pt := (hCompShiftU ⊞₂ quotientFiltration) ⊞₂ m Z with hOriginalCombinedFiltrationEq
  have hOriginalBoxFixedOverJointInput : IsFixedOverVariable (commonRefinement Z (commonRefinement U tripleDifferenceQuotient)) pt :=
    (fixed_over_variable_is_closed_cone _).1.box _ (hpf.mono (DigitProbabilityLemmas.determined_by_pair_right Z (commonRefinement U tripleDifferenceQuotient))) _
      (hIntegralImageFixed.mono (DigitProbabilityLemmas.determined_by_pair_left Z (commonRefinement U tripleDifferenceQuotient)))
  have hOriginalPointCentered : pt.slopeMoment = 0 := by simp only [hOriginalCombinedFiltrationEq, hComparisonInequality, hBaseShiftCenteredOnFixedPoints, hQuotientCenteredOnFixedPoints, hIntegralImageMomentZero, add_zero]
  have hOriginalBoxOppositeCompatibility := away_compatible_with_opposite hPreservedCondition ⟨hDigitFiltrationCentered.1, hon.1⟩ ⟨hDigitFiltrationCentered.2, hon.2⟩ (hoff pt hOriginalBoxFixedOverJointInput)
  have d1 : (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift pt) + (h.toPlaceEmbedding p).b (B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift pt) ≤ (h.toPlaceEmbedding p).b ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift pt) :=
    centered_box_lift_comparison (h.toPlaceEmbedding p) hy0 hTopMomentZero hNegatedTopMomentZero hsum (hBlockTopFiniteSupport.centered_lifts_opposite_of_finite_support hI p hBlockNegateFiniteSupport)
      (by rw [cone_pairing_comm, hyk.2.1, cone_pairing_comm, hyk.2.2]
          ring) (hvol pt)
  have d2 : 0 ≤ (h.toPlaceEmbedding p).b (B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift pt) := by
    grind
  set movedCombinedFiltration := (hCompShiftU ⊞₂ movedQuotientFiltration) ⊞₂ m Z with hMovedCombinedFiltrationEq
  have hActionEqMovedFiltration : σ • pt = movedCombinedFiltration := by
    rw [hOriginalCombinedFiltrationEq, hMovedCombinedFiltrationEq, smul_box_eq, smul_box_eq, heU σ hSwitchFixesBaseInput, hShiftActionFormula, hIntegralImageFixed σ hActionFixesShiftInput]
  have hActionOnBoxWithTop : σ • ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) = shearFiltrationMap (renameDigits σ (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W := by
    rw [smul_box_eq, hTermBudgetBounds σ (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω)) hSeqDefectEq, hBlockTopEqPartition, smul_partitionFiltration (W := h.W) σ hBlockRealizesInput.localExpansion, hSwitchRenamesBlockInput]
  have shiftedCellLabel : γ₁ - radialNorm (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) * η ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (renameDigits σ (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) := by
    have h1 := PlaceEmbeddingEquivariance.ultralimit_projection_equivariant h p σ pt
    have h2 := PlaceEmbeddingEquivariance.ultralimit_pairing_equivariant h p σ ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift pt)
    rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration] at h1
    rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration, ← h1] at h2
    grind
  have hMovedCombinedMomentZero : movedCombinedFiltration.slopeMoment = 0 := by simp_all
  have mainSlopeLift : γ₁ - radialNorm (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) * η - o * ϱ ≤ (h.toPlaceEmbedding p).b ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) := by
    have hh := centered_lift_pairing_error_le (h.toPlaceEmbedding p) (y := shearFiltrationMap (renameDigits σ (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) (y' := (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) (by simp only [hComparisonInequality, ((hShearImageReplicationBound _ (hSeqDefectEq.renameDigits σ)).slopeMoment), hTopMomentZero, add_zero]) (by simp only [hComparisonInequality, hy0, hTopMomentZero, add_zero]) (hvol movedCombinedFiltration)
    have hd : dist ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) ShiftedLatticeFiltration.o = radialNorm movedCombinedFiltration := by rw [(h.toPlaceEmbedding p).dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hMovedCombinedMomentZero]
    have hWitnessCondition : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (shearFiltrationMap (renameDigits σ (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ≤ o := by rw [hBlockTopEqPartition]
                                                                                                                                                                                                                               exact ho
    have := mul_le_mul hdist (hd ▸ hShiftNonneg) dist_nonneg hWitnessCondition
    linarith [abs_le.1 hh]
  have embedTransportSlot : FlatLocus (B.top h.W) (B.negateInput h.W) (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) := (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hPreservedCondition).1 (DigitBlock.compatible_of_generated_away_block (W := h.W) hShearedFiltrationOffBlock)
  have hBoxWithTopInFlatLocus : FlatLocus (B.top h.W) (B.negateInput h.W) ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) := FlatLocus.box hsum embedTransportSlot (mem_flat_locus_of_box_eq_zero hsum)
  have hkx := (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hPreservedCondition ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W)).1 ((ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hPreservedCondition).2 hBoxWithTopInFlatLocus)
  have g1 : (h.toPlaceEmbedding p).b ((shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) + (h.toPlaceEmbedding p).b (B.negateInput h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) := by
    have hh := centered_box_lift_comparison (h.toPlaceEmbedding p) (x := (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ⊞₂ B.top h.W) (by simp only [hComparisonInequality, hy0, hTopMomentZero, add_zero]) hNegatedTopMomentZero hTopMomentZero hsum' (hBlockNegateFiniteSupport.centered_lifts_opposite_of_finite_support hI p hBlockTopFiniteSupport)
      (by linarith) (hvol movedCombinedFiltration)
    rwa [FlatLocus.box_cancel_opposite_translation hsum embedTransportSlot] at hh
  have hBaseFixedImpliesJointInputFixed : ∀ u0 : h.W.M.F, IsFixedOverVariable U u0 → IsFixedOverVariable (commonRefinement Z (commonRefinement U tripleDifferenceQuotient)) u0 := fun u0 hp ↦
    hp.mono (fun ω ω' hh ↦ DigitProbabilityLemmas.determined_by_pair_left U tripleDifferenceQuotient ω ω' (DigitProbabilityLemmas.determined_by_pair_right Z (commonRefinement U tripleDifferenceQuotient) ω ω' hh))
  have hMomentOrderOrCompatibility := away_compatible_with_opposite hPreservedCondition ⟨hDigitFiltrationCentered.1, hon.1⟩ ⟨hDigitFiltrationCentered.2, hon.2⟩ (hoff hCompShiftU (hBaseFixedImpliesJointInputFixed hCompShiftU heU))
  have hIndexEq := away_compatible_with_opposite hPreservedCondition ⟨hDigitFiltrationCentered.1, hon.1⟩ ⟨hDigitFiltrationCentered.2, hon.2⟩
    (hoff (m Z) (hIntegralImageFixed.mono (DigitProbabilityLemmas.determined_by_pair_left Z (commonRefinement U tripleDifferenceQuotient))))
  have g2 : -γ₂ ≤ (h.toPlaceEmbedding p).b (B.negateInput h.W) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) := by
    have h1 := hConePairingLePlacePairing _ _ hNegatedTopMomentZero hMovedCombinedMomentZero
    have h2 := pairing_sum_le_pairing_box (B.negateInput h.W) (hCompShiftU ⊞₂ movedQuotientFiltration) (m Z)
    have h3 := pairing_sum_le_pairing_box (B.negateInput h.W) hCompShiftU movedQuotientFiltration
    have h4 := hMovedQuotientNegatePairingLower B hBlockRealizesInput
    rw [cone_pairing_comm] at h4
    linarith
  have centeredApproxThreshold : γ₁ - γ₂ - radialNorm (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) * η - o * ϱ ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) := by linarith
  set targetCombinedFiltration := (hCompShiftU ⊞₂ targetQuotientFiltration) ⊞₂ m Z with hTargetCombinedFiltrationEq
  have hTargetCombinedMomentZero : targetCombinedFiltration.slopeMoment = 0 := by simp only [hTargetCombinedFiltrationEq, hComparisonInequality, hBaseShiftCenteredOnFixedPoints, hTargetBoxCenteredOnFixedPoints, hIntegralImageMomentZero, add_zero]
  have degreeLowerThreshold : γ₁ - γ₂ - radialNorm (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) * (η + o') - o * ϱ ≤ (h.toPlaceEmbedding p).b (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) ((h.toPlaceEmbedding p).centeredFiltrationLift targetCombinedFiltration) := by
    have hh := abs_lift_pairing_error_le (h.toPlaceEmbedding p) hy0 (hvol movedCombinedFiltration) (hvol targetCombinedFiltration)
    have hν : dist ((h.toPlaceEmbedding p).centeredFiltrationLift movedCombinedFiltration) ((h.toPlaceEmbedding p).centeredFiltrationLift targetCombinedFiltration) ≤ dist movedCombinedFiltration targetCombinedFiltration := by
      have := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope movedCombinedFiltration targetCombinedFiltration).1
      rwa [center_eq_self_of_slope_moment_zero hMovedCombinedMomentZero, center_eq_self_of_slope_moment_zero hTargetCombinedMomentZero] at this
    have hd : dist movedCombinedFiltration targetCombinedFiltration ≤ o' := by
      have h1 := dist_box_le_sum_dist (hCompShiftU ⊞₂ movedQuotientFiltration) (m Z) (hCompShiftU ⊞₂ targetQuotientFiltration) (m Z)
      have h2 := dist_box_le_sum_dist hCompShiftU movedQuotientFiltration hCompShiftU targetQuotientFiltration
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (radial_norm_nonneg (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B', hDegreeBudgetLeGrowth, hAuxBlockComplement⟩ := hBaseLabelUniform.exists_lift_of_slice_tuple_mem_up hNoiseIndependentOfBaseLabel.symm
  have hAuxBlockTopEqPartition : B'.top h.W = kernelPartitionFiltration h.W G := DigitBlock.Is.top (W := h.W) hDegreeBudgetLeGrowth
  have hAntipodeIdentity : ValuedFiltration.IsOppositeFiltration (B'.top h.W) (B'.negateInput h.W) := DigitBlock.opposite_pairs (W := h.W) B'
  have hScaledSumIdentity : s • B'.top h.W ⊞₂ s • B'.negateInput h.W = 0 := smul_box_eq_zero_of_box_eq_zero hAntipodeIdentity s
  have hAuxTopFiniteSupport : IsFiniteSupportFiltrationImage h (B'.top h.W) := hAuxBlockTopEqPartition ▸ finite_support_image_of_local_expansion hDegreeBudgetLeGrowth.localExpansion
  have hAuxNegateFiniteSupport : IsFiniteSupportFiltrationImage h (B'.negateInput h.W) := finite_support_image_negate_input B'
  have ha : IsFixedOverVariable G (hCompShiftU ⊞₂ targetQuotientFiltration) := (fixed_over_variable_is_closed_cone _).1.box _ (heU.mono hBaseDeterminedByBaseLabel) _ hTargetQuotientFixedOverBaseLabel
  have hpa : FlatLocus (B'.top h.W) (B'.negateInput h.W) (hCompShiftU ⊞₂ targetQuotientFiltration) :=
    (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hAntipodeIdentity).1 (DigitBlock.compatible_of_block_supported (W := h.W) (IsFixedOverVariable.on ha (le_of_eq (Eq.symm hDegreeBudgetLeGrowth))))
  have hIndexLtPrimePow : FlatLocus (B'.top h.W) (B'.negateInput h.W) (m Z) :=
    (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hAntipodeIdentity).1 (DigitBlock.compatible_of_generated_away_block (W := h.W) (IsFixedOverVariable.complCoordPartition (W := h.W) hIntegralImageFixed hAuxBlockComplement))
  have hTargetOppositePairingsCancel := (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_pairing_sum_zero hAntipodeIdentity targetCombinedFiltration).1 ((ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hAntipodeIdentity).2 (FlatLocus.box hAntipodeIdentity hpa hIndexLtPrimePow))
  have hPairingEstimate := centered_lift_pairing_bound (h.toPlaceEmbedding p) hTargetCombinedMomentZero (by rw [ValuedFiltration.slope_moment_smul, hAuxTopFiniteSupport.slope_moment_zero, mul_zero])
    (by rw [ValuedFiltration.slope_moment_smul, hAuxNegateFiniteSupport.slope_moment_zero, mul_zero]) hy0 hScaledSumIdentity
    ((hAuxTopFiniteSupport.smul s).centered_lifts_opposite_of_finite_support hI p (hAuxNegateFiniteSupport.smul s))
    (by rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add, hTargetOppositePairingsCancel, mul_zero])
  have hConePairingEstimate : conePairing (shearFiltrationMap (fun ω ↦ Z ω + κ (U ω, tripleDifferenceQuotient ω))) (s • B'.top h.W) = 0 := by
    rw [cone_pairing_smul_right, hAuxBlockTopEqPartition, pairing_eq_zero_of_indep hShearedInputIndependentOfBaseLabel replicationWitness hComponentConditions (partitionFiltration_fixed_by_stabilizer (W := h.W) hDegreeBudgetLeGrowth.localExpansion), mul_zero]
  have hc : IsFixedOverVariable G (s • kernelPartitionFiltration h.W G) := (fixed_over_variable_is_closed_cone _).1.smul s _ (partitionFiltration_fixed_by_stabilizer (W := h.W) hDegreeBudgetLeGrowth.localExpansion)
  have hShiftedNoiseUniform : IsLocallyUniform (fun ω ↦ Z ω + κ' (G ω)) := hLocallyUniformAfterShear
  have hShiftedInputIndependentOfBase : Indep (fun ω ↦ Z ω + κ' (G ω)) G := hBaseShearIndependent
  have hShiftedIntegralImageMomentZero : (m fun ω ↦ Z ω + κ' (G ω)).slopeMoment = 0 := (hmp _ hShiftedNoiseUniform).slope_moment_zero
  have e1 : targetCombinedFiltration ⊞₂ s • kernelPartitionFiltration h.W G = m (fun ω ↦ Z ω + κ' (G ω)) ⊞₂ ((hCompShiftU ⊞₂ targetQuotientFiltration) ⊞₂ s • kernelPartitionFiltration h.W G) := by
    have n1 := (box_dist_assoc_of_indep hNoiseIndependentOfBaseLabel hIntegralImageReplicationBound hIntegralImageFixed ha hc).2
    have hIntermediateEstimate := (box_dist_assoc_of_indep hNoiseIndependentOfBaseLabel hIntegralImageReplicationBound hIntegralImageFixed hc ha).2
    have standardTripleLabels := (box_dist_assoc_of_indep hShiftedInputIndependentOfBase (hmp _ hShiftedNoiseUniform).replication_bound (hm.eqv.idempotent_fixes_image hShiftedNoiseUniform) hc ha).2
    have hReplacementTransitionNorm := box_shift_eq_of_le_scaled_partition hm.eqv hle hAuxiliaryInputUniform hNoiseIndependentOfBaseLabel κ'
    rw [hTargetCombinedFiltrationEq, cone_box_comm (hCompShiftU ⊞₂ targetQuotientFiltration) (m Z), ← n1, cone_box_comm (hCompShiftU ⊞₂ targetQuotientFiltration), hIntermediateEstimate, ← hReplacementTransitionNorm, ← standardTripleLabels]
  rw [hAuxBlockTopEqPartition, e1] at hPairingEstimate
  rw [hAuxBlockTopEqPartition] at hConePairingEstimate
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

/-- A shear of the interval coordinate preserves local uniformity under the independence hypothesis. -/
theorem locally_uniform_of_interval_shear {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates D (q α)} (hX : IsLocallyUniform fun o α ↦ X α o)
    {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep (fun o α ↦ X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → DigitSampleSpace → modularBasisCoordinates D m) (Q : (α : σ) → DigitSampleSpace → (D → Fin (q α / m))),
      IsLocallyUniform (fun o α ↦ (F α o, Q α o)) ∧
        Indep (fun o ↦ ((fun α ↦ X α o), (fun α ↦ F α o), (fun α ↦ Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o ↦ liftModularBasisVector (b α) (X α o) ≠
          liftModularBasisVector (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p ↦ inferInstance
  let X' : (p : σ × D) → DigitSampleSpace → ZMod (q p.1) := fun p o ↦ X p.1 o p.2
  let e : ((α : σ) → modularBasisCoordinates D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p ↦ f p.1 p.2
      invFun := fun g α j ↦ g (α, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hX' := DigitProbabilityLemmas.locally_uniform_comp_equiv hX e
  have hLiftedCoordsIndependentOfNoise : Indep (fun o p ↦ X' p o) Z := by
    refine DigitProbability.indep_of_left_factor hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := exists_uniform_remainder_quotient_split (q := fun p : σ × D ↦ q p.1) hX' integerNodeProjectiveConv hLiftedCoordsIndependentOfNoise (m := m)
    (fun p ↦ hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → modularBasisCoordinates D m × (D → Fin (q α / m))) :=
    { toFun := fun g α ↦ (fun j ↦ (g (α, j)).1, fun j ↦ (g (α, j)).2)
      invFun := fun f p ↦ ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨fun α o j ↦ E (α, j) o, fun α o j ↦ Q (α, j) o, ?_, ?_, ?_⟩
  · exact DigitProbabilityLemmas.locally_uniform_comp_equiv hU e'
  · refine DigitProbability.indep_of_left_factor hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, liftModularBasisVector (b α) (X α o) ≠
        liftModularBasisVector (b α) (fun j ↦ E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), DigitFiltrations.liftModularBasisVector (X' (α, j)) o ≠
          DigitFiltrations.liftModularBasisVector (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o hSideCondition
      by_contra hPointwiseSquaredBound
      push_neg at hPointwiseSquaredBound
      have h : ∀ j, ((X α o j).val : ℤ) = ((E (α, j) o).val : ℤ) + (m : ℤ) * ((Q (α, j) o : ℕ) : ℤ) := fun j ↦ hPointwiseSquaredBound j (Finset.mem_univ j)
      exact hSideCondition (by simp only [liftModularBasisVector, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul])
    calc _ ≤ _ := DigitProbability.uniform_event_prob_mono hsub
      _ ≤ ∑ j : D, uniformEventProb (fun o ↦ DigitFiltrations.liftModularBasisVector (X' (α, j)) o ≠
            DigitFiltrations.liftModularBasisVector (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          ModularTranslation.fin_prob_exists_le_sum _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ ↦ hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field
end
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds

/-- The auxiliary cutoff bounds control the projective approximation budget and its comparison with the weight normalizer. -/
theorem projective_budget_le_of_cutoff_bounds {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (hTopPowFourLeG : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (hEnlargedCutoffUpper : R' ≤ 10 * T ^ 2 / e) (hScalarNeZero : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have hTargetNonzero : 0 < T := by linarith
  have hRequiredSideCondition : 0 < G := by linarith
  have hTimeErrorComparison : e * T ≤ 1 := by rwa [le_div_iff₀ hTargetNonzero] at he1
  set Q := G / e with hAuxiliaryCutoffDef
  have hGrowthLeAuxCutoff : G ≤ Q := by rw [hAuxiliaryCutoffDef, le_div_iff₀ he]
                                        nlinarith
  have hTopDigitPairComparison : T * T ≤ Q := by
    rw [hAuxiliaryCutoffDef, le_div_iff₀ he]
    nlinarith
  have hLowerBoundQ : 10 ^ 4 ≤ Q := by nlinarith
  have hQHeightPos : 1 ≤ Q := by linarith
  have hWeightNonnegative : 0 < Q := by linarith
  have hTimeLeAuxCutoff : T ≤ Q := by nlinarith
  have hCutoffErrorComparison : 1 ≤ e * Q := by rw [hAuxiliaryCutoffDef, mul_div_cancel₀ _ he.ne']
                                                linarith
  have hEnlargedCutoffLeTenCutoffSq : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]
                         linarith
  have hSupportLeThirteenCutoffSq : S ≤ 13 * Q ^ 2 := by rw [hS]
                                                         nlinarith
  have h3 : 1 / e ≤ Q := by bound
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have hExtendedConstraint : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have hSupportMulErrorRatioNonneg : 0 ≤ S * (2 * S / e) := by positivity
  have hCutoffLeFifthPower : Q ≤ Q ^ 5 := by
    bound
  have hCutoffSqLeFifthPower : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hQHeightPos (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have hSecondComparison : c * (N + 1) ≤ Q * (Q + 1) := by
      bound
    have hWitnessProperty : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]
      bound
    have hTerminalRelation : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have hIndepReducedPair : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have hCutoffSqLeSixthPower : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ hQHeightPos (by norm_num)
    have hCutoffLeSixthPower : Q ≤ Q ^ 6 := by
      bound
    linarith
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner (by positivity) hWeightNonnegative.le
    linarith
  have hK0 : 0 < K := by simp_all
  have hCutoffPowDivPos : 0 < Q ^ 16 / 104 := by positivity
  have hScaledWidthPowerLeLo :=
    div_le_div₀ (by positivity) hnum hCutoffPowDivPos (by
    have hLambdaComparison := hΛ
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul (by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ hCutoffErrorComparison
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), hSupportLeThirteenCutoffSq]) hLambdaComparison (by positivity) hK0.le)
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ hCutoffPowDivPos]
    have hArithmeticRewrite : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := by bound
    have hSixteenQuotientLe : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [hSixteenQuotientLe]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) hArithmeticRewrite
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ProjectivePairScaleBounds
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem sum_rank_error_le_of_reindexing (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree ν y = h.numberFieldFiltrationDegree y - digitBoxSum ν y := rfl

/-- The local probe estimates give a rank bound for the field filtration. -/
private theorem field_rank_bound_of_local_probes : totalValuation (h.W.M.Sub Unit) = 1 := h.W.mass

/-- The rank control bounds the local degree contribution. -/
private theorem local_degree_bound_of_rank_control (p : LiftedFiltration L) : 0 ≤ h.normalizedPrimeLogWeight p := by
  unfold Ext.normalizedPrimeLogWeight
  positivity

variable {h}

variable (h) in
theorem local_probe_sum_le_of_finite_support (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree ν y.centerBySlopeMoment = h.localPointAdjustedFiltrationDegree ν y := by
  have filtration_control_of_rank_approx : h.numberFieldFiltrationDegree y.centerBySlopeMoment = h.numberFieldFiltrationDegree y := by
    have e := h.filtration_degree_smul_shift 1 (-y.slopeMoment) y
    aesop
  have reindexed_filtration_error_le : digitBoxSum ν y.centerBySlopeMoment = digitBoxSum ν y := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have e := (h.toPlaceEmbedding p).busemann_scale_translate 1 (-y.slopeMoment) y (ν.n p)
    aesop
  rw [sum_rank_error_le_of_reindexing, sum_rank_error_le_of_reindexing, filtration_control_of_rank_approx, reindexed_filtration_error_le]

theorem filtration_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) : 0 ≤ h.weightedLocalPointDistance ν :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (local_degree_bound_of_rank_control h p) dist_nonneg

theorem rank_bound_of_equivariant_arrow (ν : h.PrimeLocalPointFamily) (y y' : h.W.M.F) :
    |digitBoxSum ν y - digitBoxSum ν y'| ≤ dist y y' * h.weightedLocalPointDistance ν := by
  unfold digitBoxSum NumberFieldLocalShuktaData.weightedLocalPointDistance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hw := local_degree_bound_of_rank_control h p
  have key := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope y y').2.2.2.2 (ν.n p) ShiftedLatticeFiltration.o (ν.integerMatrixDegreeDefect p) (h.toPlaceEmbedding p).defect_base_pow_eq_zero
  simp [(h.toPlaceEmbedding p).filtration_busemann_slope_at_origin] at key
  calc |h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) - h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y' (ν.n p)|
      = h.normalizedPrimeLogWeight p * |(h.toPlaceEmbedding p).b y (ν.n p) - (h.toPlaceEmbedding p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.normalizedPrimeLogWeight p * (dist y y' * dist (ν.n p) ShiftedLatticeFiltration.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right (ValuedFiltration.centered_dist_le_dist (field_rank_bound_of_local_probes h) y y') dist_nonneg)) hw
    _ = dist y y' * (h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) := by ring

theorem uniform_rank_bound_of_finite_probes (y : h.W.M.F) : dist y.centerBySlopeMoment y = |y.slopeMoment| := by
  rw [dist_comm]
  exact PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates.dist_centered_eq_abs_mean (field_rank_bound_of_local_probes h) y

theorem digit_filtration_sum_compat {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (finsetBoxFold s p).slopeMoment = ∑ i ∈ s, (p i).slopeMoment := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).slopeMoment = (l.map ValuedFiltration.slopeMoment).sum := by
    intro l
    induction l with
    | nil => simpa using ValuedFiltration.slope_moment_zero
    | cons x l ih => simp [List.foldr_cons, List.sum_cons, ValuedFiltration.slope_moment_box_add, ih]
  unfold finsetBoxFold
  simp_all

theorem lift_filtration_bound_of_rank_control (p : LiftedFiltration L) (n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) : (h.toPlaceEmbedding p).b 0 n = 0 := by
  have e := (h.toPlaceEmbedding p).busemann_scale_translate 0 0 (0 : h.W.M.F) n
  simp_all

variable (h) in
theorem finite_support_bound_of_reindexing (ν : h.PrimeLocalPointFamily) : h.localPointAdjustedFiltrationDegree ν 0 = 0 := by
  rw [sum_rank_error_le_of_reindexing, h.filtration_degree_zero_eq]
  simp [digitBoxSum, lift_filtration_bound_of_rank_control]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

theorem exists_supported_vector_of_rank_bound {x : w.W.M.F} {R B e δ : ℝ} (hx : w.HasNearbyRationalFiltration x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.IsFinitelyGeneratedFiltration q ∧ IsBoundedGridFiltration q δ (R + 2) ∧ w.numberFieldFiltrationDegree q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.slopeMoment| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, hIntegratedFormula⟩ := hy.discretizeLevels hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], hIntegratedFormula⟩

theorem finite_reindexing_with_uniform_bound {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.IsFinitelyGeneratedFiltration q ∧ IsBoundedGridFiltration q δ (R + 2)) →
      w.IsFinitelyGeneratedFiltration (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → IsBoundedGridFiltration (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.PrimeLocalPointFamily, w.localPointAdjustedFiltrationDegree ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.localPointAdjustedFiltrationDegree ν)).sum + l.length * (w.fieldConstant * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.inducedConstruction.fin, fun h ↦ absurd rfl h, fun ν ↦ ?_⟩
    simp [finite_support_bound_of_reindexing]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simp_all
    have hl := ih (by omega) fun q hq' ↦ hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by bound
    have hCubicGrowthBound : R + 2 ≤ S := by nlinarith
    have hK : 0 ≤ w.fieldConstant * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg (by linarith [w.uniform_field_degree_estimates.hundred]) (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · simp_all
    · have hm := hl.2.1 hnil
      refine ⟨w.pairing_add_inner_le_pairing_box hx.1 hl.1, fun _ ↦ ?_, fun ν ↦ ?_⟩
      · have h := IsBoundedGridFiltration.box hδ hx.2 hm
        simp 
        grind
      · have h := w.uniform_field_degree_estimates.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (IsBoundedGridFiltration.mono' hx.2 hCubicGrowthBound)
          (IsBoundedGridFiltration.mono' hm (by
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith)) ν ∅ (by simp)
        have h2 := hl.2.2 ν
        simp 
        grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem filtration_mean_zero_of_smul {h : NumberFieldLocalShuktaData L} {y : h.W.M.F} (hm : y.slopeMoment = 0) : y.centerBySlopeMoment = y := by
  simp_all [ValuedFiltration.centerBySlopeMoment]


end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section


noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace ModularCarryCoupling

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

/-- Combines high-block coordinates modulo h^2 and low-block coordinates modulo n into a coordinate modulo n * h^2. -/
def combineHighLowBlocks (h n : ι → ℕ) (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) (Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2) :=
  fun ω α j ↦ (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

/-- Forms the modular carry-difference block H * n + L - Y₀ modulo h * n. -/
def carryDifferenceBlock (h n : ι → ℕ) (H : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α)) (L Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α * n α) :=
  fun ω α j ↦ (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

/-- Computes the twisted modular coordinate X + π * Y - U modulo q. -/
def twistedCarryCoord (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) (π : ι → O) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α))
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (tripleDifferenceQuotient : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α) :=
  fun ω α ↦ X ω α + reduceBasisCoords b (q α) (π α * liftModularBasisVector b (tripleDifferenceQuotient ω α)) - reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α))

/-- Reconstructs a modular coordinate from Z, U, and the high-block coordinate V₀. -/
def reconstructShiftedCoord (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) (π : ι → O) (Z : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α))
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α) :=
  fun ω α ↦ Z ω α + reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α)) - reduceBasisCoords b (q α) (π α * (n α • liftModularBasisVector b (V₀ ω α)))

/-- Adds a carry-difference block W modulo n * h^2 to a combined high-low block. -/
def shiftCombinedBlock (h n : ι → ℕ) (tripleDifferenceQuotient : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2)) (W : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α * n α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α * h α ^ 2) :=
  fun ω α j ↦ tripleDifferenceQuotient ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

/-- Computes the natural-number representative of a combined high-low block coordinate. -/
theorem combineHighLowBlocks_val (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) (Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)) ω α (j : D) :
    (combineHighLowBlocks h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold combineHighLowBlocks
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  nlinarith

/-- Maps modular block tuples (U, V₀, H, L, Y₀) to their coupled triple (U, combineHighLowBlocks, carryDifferenceBlock). -/
def carryCouplingMap (h n : ι → ℕ) {intermModulus : ι → ℕ}
    (p : ((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α ^ 2)) × (∀ α, modularBasisCoordinates D (h α)) × (∀ α, modularBasisCoordinates D (n α))) ×
      (∀ α, modularBasisCoordinates D (n α))) :
    (∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (n α * h α ^ 2)) × (∀ α, modularBasisCoordinates D (h α * n α)) :=
  (p.1.1, fun α j ↦ (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j ↦ (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

/-- Proves that the modular carry-splitting coordinate map is bijective. -/
theorem carryCouplingMap_bijective (h n intermModulus : ι → ℕ) [∀ α, NeZero (intermModulus α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (carryCouplingMap (D := D) h n (intermModulus := intermModulus)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [carryCouplingMap, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have two_mul_denom_lt_pow := ZMod.val_lt (y α j)
      have hVertexTwoBound := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        nlinarith
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := by omega
      have hSecondCoordinateFormula : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt two_mul_denom_lt_pow,
          Nat.mod_eq_of_lt hVertexTwoBound] using this
      exact ⟨ZMod.val_injective _ (by
        nlinarith), ZMod.val_injective _ hSecondCoordinateFormula⟩
    have statusFlagWeight := funext fun α ↦ funext fun j ↦ (key α j).1
    have hy := funext fun α ↦ funext fun j ↦ (key α j).2
    subst statusFlagWeight hy
    have hRelativeRankComparison : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        nlinarith
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have two_mul_denom_lt_pow := ZMod.val_lt (l α j)
      have hVertexTwoBound := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt two_mul_denom_lt_pow,
          Nat.mod_eq_of_lt hVertexTwoBound] using this
      exact ⟨ZMod.val_injective _ (by
        nlinarith), ZMod.val_injective _ el⟩
    aesop
  · simp only [modularBasisCoordinates, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end ModularCarryCoupling

open ModularCarryCoupling in
/-- Constructs an auxiliary low-block variable Y₀ satisfying joint uniformity, factorizability, and carry-coupling identities. -/
theorem exists_modular_carry_coupling {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q intermModulus h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (intermModulus α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α)) (Rx : DigitSampleSpace → ∀ α, Γ α) (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α))
    (V₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α ^ 2)) (H : DigitSampleSpace → ∀ α, modularBasisCoordinates D (h α)) (L : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α))
    (hU : IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement U (commonRefinement V₀ (commonRefinement H L))))) :
    ∃ Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α),
      IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀)) ∧
      IsLocallyUniform (commonRefinement (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀)) ∧
      IsLocallyUniform (commonRefinement (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀))
        (commonRefinement U (commonRefinement (combineHighLowBlocks h n V₀ Y₀) (carryDifferenceBlock h n H L Y₀)))) ∧
      IsDeterminedBy U (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) ∧
      IsDeterminedBy (combineHighLowBlocks h n V₀ Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ∧
      IsDeterminedBy (carryDifferenceBlock h n H L Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ∧
      (∀ ω α, X ω α = twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) ω α + reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α)) -
        reduceBasisCoords b (q α) (π α * liftModularBasisVector b (combineHighLowBlocks h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = reconstructShiftedCoord b q intermModulus h n π (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) U V₀ ω α -
        reduceBasisCoords b (q α) (π α * liftModularBasisVector b (Y₀ ω α))) ∧
      IsLocallyUniform (commonRefinement (fun ω α ↦ ((reconstructShiftedCoord b q intermModulus h n π (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (commonRefinement U (commonRefinement V₀ (commonRefinement H L)))) ∧
      ∃ σ : DigitRenamingGroup, renameDigits σ (twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀)) =
          twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) ∧
        renameDigits σ U = U ∧ renameDigits σ (carryDifferenceBlock h n H L Y₀) = carryDifferenceBlock h n H L Y₀ ∧
        renameDigits σ (combineHighLowBlocks h n V₀ Y₀) = shiftCombinedBlock h n (combineHighLowBlocks h n V₀ Y₀) (carryDifferenceBlock h n H L Y₀) := by
  have liftBasisVec_combineHighLowBlocks [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] Y₀ ω (α : ι) : liftModularBasisVector b (combineHighLowBlocks h n V₀ Y₀ ω α) = n α • liftModularBasisVector b (V₀ ω α) + liftModularBasisVector b (Y₀ ω α) := by
    unfold liftModularBasisVector
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [combineHighLowBlocks_val]
    module
  classical
  obtain ⟨Y₀, hUpperScalePowerLeStart, hIndepPrevY0⟩ := exists_uniform_indep_of_local (∀ α, modularBasisCoordinates D (n α)) hU.1
  have c1 :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hU, hUpperScalePowerLeStart, hIndepPrevY0.symm⟩) (Equiv.prodAssoc _ _ _)
  have hFrobeniusScoreCardBound : IsLocallyUniform (commonRefinement X (commonRefinement Rx (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀))) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hUniformRxBlockY0, hIndepXCarryBlock⟩ := locally_uniform_pair_iff.1 hFrobeniusScoreCardBound
  obtain ⟨hUniformRx, hBaseAuxPairUniform, -⟩ := locally_uniform_pair_iff.1 hUniformRxBlockY0
  let e : ((∀ α, Γ α) × (((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α ^ 2)) × (∀ α, modularBasisCoordinates D (h α)) ×
      (∀ α, modularBasisCoordinates D (n α))) × (∀ α, modularBasisCoordinates D (n α)))) → ((∀ α, modularBasisCoordinates D (q α)) ≃ (∀ α, modularBasisCoordinates D (q α))) := fun p ↦
    Equiv.addRight (fun α ↦ reduceBasisCoords b (q α) (π α * liftModularBasisVector b (fun j ↦
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      reduceBasisCoords b (q α) (liftModularBasisVector b (p.2.1.1 α)))
  obtain ⟨hAuxiliaryInputUniform, hProfileCompatibility⟩ := Indep.shearTransform hX hIndepXCarryBlock e
  have hMapEvalEq : (fun ω ↦ e (commonRefinement Rx (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ω) (X ω)) =
      twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) := (add_sub_assoc _ _ _).symm
  rw [hMapEvalEq] at hAuxiliaryInputUniform hProfileCompatibility
  set coupledCoordZ := twistedCarryCoord b q intermModulus h n π X U (combineHighLowBlocks h n V₀ Y₀) with hCoupledCoordZDef
  have c2 :=
    locally_uniform_pair_iff.2 ⟨hAuxiliaryInputUniform, hBaseAuxPairUniform, hProfileCompatibility.mono (DigitProbabilityLemmas.determined_by_refl _) (DigitProbabilityLemmas.determined_by_pair_right _ _)⟩
  have hUniformTripleUYW :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hBaseAuxPairUniform (Equiv.ofBijective _ (carryCouplingMap_bijective (D := D) h n intermModulus))
  have hTransportedIdentity :=
    locally_uniform_pair_iff.2 ⟨hAuxiliaryInputUniform, hUniformTripleUYW, hProfileCompatibility.mono (DigitProbabilityLemmas.determined_by_refl _) (by
    grind [IsDeterminedBy])⟩
  have f1 : IsDeterminedBy U (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : IsDeterminedBy (combineHighLowBlocks h n V₀ Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, statusFlagWeight, -, -⟩, hy⟩ := hω
    show combineHighLowBlocks h n V₀ Y₀ ω = combineHighLowBlocks h n V₀ Y₀ ω'
    unfold combineHighLowBlocks
    rw [statusFlagWeight, hy]
  have hPairingAdditivityOrBound : IsDeterminedBy (carryDifferenceBlock h n H L Y₀) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show carryDifferenceBlock h n H L Y₀ ω = carryDifferenceBlock h n H L Y₀ ω'
    unfold carryDifferenceBlock
    rw [hh, hl, hy]
  have finite_alphabet_instance : ∀ ω α, X ω α = coupledCoordZ ω α + reduceBasisCoords b (q α) (liftModularBasisVector b (U ω α)) -
      reduceBasisCoords b (q α) (π α * liftModularBasisVector b (combineHighLowBlocks h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [hCoupledCoordZDef, twistedCarryCoord]
    abel
  have alphabet_auxiliary_instance : ∀ ω α, X ω α = reconstructShiftedCoord b q intermModulus h n π coupledCoordZ U V₀ ω α - reduceBasisCoords b (q α) (π α * liftModularBasisVector b (Y₀ ω α)) := by
    intro ω α
    simp only [hCoupledCoordZDef, reconstructShiftedCoord, twistedCarryCoord]
    rw [liftBasisVec_combineHighLowBlocks, mul_add, reduce_basis_coords_add]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α ^ 2)) × (∀ α, modularBasisCoordinates D (h α)) ×
      (∀ α, modularBasisCoordinates D (n α))) × (∀ α, modularBasisCoordinates D (n α)))) → ((∀ α, modularBasisCoordinates D (q α)) ≃ (∀ α, modularBasisCoordinates D (q α))) := fun p ↦
    Equiv.addRight (fun α ↦ reduceBasisCoords b (q α) (π α * liftModularBasisVector b (p.2.2 α)))
  obtain ⟨hLocallyUniformAfterShear, hIndepShear2⟩ := Indep.shearTransform hX hIndepXCarryBlock e2
  have hShearMap2Eq : (fun ω ↦ e2 (commonRefinement Rx (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H L))) Y₀) ω) (X ω)) =
      reconstructShiftedCoord b q intermModulus h n π coupledCoordZ U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [alphabet_auxiliary_instance ω α]
    exact sub_add_cancel _ _
  rw [hShearMap2Eq] at hLocallyUniformAfterShear hIndepShear2
  have hUniformReconstructJoint :=
    locally_uniform_pair_iff.2 ⟨hLocallyUniformAfterShear, hUniformRxBlockY0, hIndepShear2⟩
  let hFirstDerivedBound : ((∀ α, modularBasisCoordinates D (q α)) × (∀ α, Γ α) × (((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α ^ 2)) ×
      (∀ α, modularBasisCoordinates D (h α)) × (∀ α, modularBasisCoordinates D (n α))) × (∀ α, modularBasisCoordinates D (n α)))) ≃
      ((∀ α, (modularBasisCoordinates D (q α) × modularBasisCoordinates D (n α)) × Γ α) × ((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α ^ 2)) ×
      (∀ α, modularBasisCoordinates D (h α)) × (∀ α, modularBasisCoordinates D (n α)))) :=
    { toFun := fun p ↦ (fun α ↦ ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p ↦ (fun α ↦ (p.1 α).1.1, fun α ↦ (p.1 α).2, p.2, fun α ↦ (p.1 α).1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have arithmeticEstimateThreshold := DigitProbabilityLemmas.locally_uniform_comp_equiv hUniformReconstructJoint hFirstDerivedBound
  have hF :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hTransportedIdentity (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, modularBasisCoordinates D (q α)) × (∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α * n α)) ×
      (∀ α, modularBasisCoordinates D (n α * h α ^ 2))) ≃
      ((∀ α, modularBasisCoordinates D (q α)) × (∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ α, modularBasisCoordinates D (h α * n α)) ×
      (∀ α, modularBasisCoordinates D (n α * h α ^ 2))) :=
    { toFun := fun p ↦ (p.1, p.2.1, p.2.2.1,
        fun α j ↦ p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p ↦ (p.1, p.2.1, p.2.2.1,
        fun α j ↦ p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p ↦ by obtain ⟨a, b, c, d⟩ := p
                             simp
      right_inv := fun p ↦ by obtain ⟨a, b, c, d⟩ := p
                              simp }
  have hF' :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (DigitProbabilityLemmas.same_law_of_locally_uniform hF hF')
  refine ⟨Y₀, c1, c2, hTransportedIdentity, f1, f2, hPairingAdditivityOrBound, finite_alphabet_instance, alphabet_auxiliary_instance, arithmeticEstimateThreshold, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p ↦ p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p ↦ p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p ↦ p.2.2.2) (congrFun hg ω)

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.ModularCarryProb
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ModularCarryCoupling

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem uniformEventProb_exists_le_sum {κ : Type} [Fintype κ] (A : κ → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω ↦ ∃ j, A j ω) ≤ ∑ j, uniformEventProb (A j) := by
  unfold uniformEventProb
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    aesop
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end ShuktaAnalysis.Field.ModularCarryProb
namespace ShuktaAnalysis.Field.ModularCarryUniformity
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field ModularCarryCoupling

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q intermModulus n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (intermModulus α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem eq_of_mul_add_eq_of_lt {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by simp_all
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  simp_all

private theorem mul_add_lt_mul_of_lt {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  nlinarith

private theorem nat_cast_zmod_eq_imp_eq {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem zmod_mul_add_eq_imp_eq {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have := nat_cast_zmod_eq_imp_eq (lt_of_lt_of_le (mul_add_lt_mul_of_lt a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (mul_add_lt_mul_of_lt a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq_of_lt (by grind) l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

/-- Proves joint uniformity of X and the modular carry-difference block W. -/
theorem uniform_coord_and_carryDiffBlock (X : DigitSampleSpace → ∀ α, modularBasisCoordinates D (q α)) (Rx : DigitSampleSpace → ∀ α, Γ α)
    (U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)) (V₀ : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D (h ^ 2)) (H : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D h)
    (Lt Y₀ : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α))
    (statusFlagWeight : IsLocallyUniform (commonRefinement (commonRefinement X Rx) (commonRefinement (commonRefinement U (commonRefinement V₀ (commonRefinement H Lt))) Y₀))) :
    IsLocallyUniform (fun ω α ↦ (X ω α, carryDifferenceBlock (fun _ ↦ h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, modularBasisCoordinates D (q α)) × (∀ α, Γ α)) × (((∀ α, modularBasisCoordinates D (intermModulus α)) × ((∀ _ : ι, modularBasisCoordinates D (h ^ 2)) ×
      ((∀ _ : ι, modularBasisCoordinates D h) × (∀ α, modularBasisCoordinates D (n α))))) × (∀ α, modularBasisCoordinates D (n α))) →
      (∀ α, modularBasisCoordinates D (q α) × modularBasisCoordinates D (h * n α)) × ((∀ α, Γ α) × ((∀ α, modularBasisCoordinates D (intermModulus α)) ×
        ((∀ _ : ι, modularBasisCoordinates D (h ^ 2)) × (∀ α, modularBasisCoordinates D (n α))))) := fun p ↦
    (fun α ↦ (p.1.1 α, fun j ↦ (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  exact DigitProbabilityLemmas.locally_uniform_fst_of_pair (DigitProbabilityLemmas.locally_uniform_comp_equiv statusFlagWeight (Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, vUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', vUnitPrime, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hChannelOrSizeRelation, hy⟩ := he
      subst hr hu hChannelOrSizeRelation hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α ↦ by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have hHighLowPairEq := fun j ↦
          zmod_mul_add_eq_imp_eq le_rfl (sub_left_inj.1 (congrFun e.2 j))
        aesop
      aesop
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring)))

/-- Proves uniformity of the combined block obtained after adding H to V₀ and replacing Y₀ by Lt. -/
theorem uniform_shifted_combinedBlock {U : DigitSampleSpace → ∀ α, modularBasisCoordinates D (intermModulus α)} {V₀ : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D (h ^ 2)}
    {H : DigitSampleSpace → ∀ _ : ι, modularBasisCoordinates D h} {Lt : DigitSampleSpace → ∀ α, modularBasisCoordinates D (n α)} (hG : IsLocallyUniform (commonRefinement U (commonRefinement V₀ (commonRefinement H Lt)))) :
    IsLocallyUniform fun ω α j ↦ (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, modularBasisCoordinates D (intermModulus α)) × ((∀ _ : ι, modularBasisCoordinates D (h ^ 2)) × ((∀ _ : ι, modularBasisCoordinates D h) ×
      (∀ α, modularBasisCoordinates D (n α))))) → (∀ α, modularBasisCoordinates D (n α * h ^ 2)) × ((∀ α, modularBasisCoordinates D (intermModulus α)) × (∀ _ : ι, modularBasisCoordinates D h)) :=
    fun p ↦ (fun α j ↦ (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  exact DigitProbabilityLemmas.locally_uniform_fst_of_pair (DigitProbabilityLemmas.locally_uniform_comp_equiv hG (Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, hUpperParameterBound⟩ := he
      subst hu hUpperParameterBound
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := zmod_mul_add_eq_imp_eq (mul_comm (h ^ 2) (n α)).le e1
        simp_all
      aesop
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring)))

end ShuktaAnalysis.Field.ModularCarryUniformity
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : NumberFieldLocalShuktaData L}

theorem isBoxSubcone_replicationBound_fixed {Γ : Type} (Z : DigitSampleSpace → Γ) : IsBoxCone {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable Z y}  where
  zero := ⟨DigitCombination.replication_bound_zero, (fixed_over_variable_is_closed_cone Z).1.zero⟩
  smul a x hx := ⟨h.replication_bound_smul_box.2.2 a x hx.1, (fixed_over_variable_is_closed_cone Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.replication_bound_smul_box.2.1 x y hx.1 hy.1, (fixed_over_variable_is_closed_cone Z).1.box x hx.2 y hy.2⟩

theorem smul_partFiltration2_mem_fixed_cone {Γ Δ : Type} {T : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : Loc T) (integerNodeProjectiveConv : IsDeterminedBy Z T) (c : ℝ≥0) :
    c • kernelPartitionFiltration h.W Z ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable T y} :=
  (isBoxSubcone_replicationBound_fixed (h := h) T).smul c _ ⟨partitionFiltration_replication_bound (hT.local_of_determined_by integerNodeProjectiveConv), (partitionFiltration_fixed_by_stabilizer (hT.local_of_determined_by integerNodeProjectiveConv)).mono integerNodeProjectiveConv⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type} {G : DigitSampleSpace → Θ}

theorem finsetBox_update_box_right_assoc (hT : IsIndependentDigitFamily T) (hTopPowFourLeG : Indep (fun ω α ↦ T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y}) {r : h.W.M.F} (hr : DigitFiltrations.IsFixedOverVariable G r)
    α {v u : h.W.M.F} (statusFlagWeight : v ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y})
    (hu : u ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y}) :
    (finsetBoxFold Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      finsetBoxFold Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.extended_filtered_system_is_dense
  set x₁ := Function.update x α v
  have hK : ∀ β, IsBoxCone {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y} := fun β ↦ isBoxSubcone_replicationBound_fixed (T β)
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y} := by
    grind
  set x₂ : σ → h.W.M.F := fun β ↦ if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y} := by
    intro β
    by_cases hb : β = α
    · aesop
    · simpa [x₂, hb] using (hK β).zero
  have hs : finsetBoxFold Finset.univ x₂ = u := by
    rw [FiniteDigitModels.finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α) fun i _ hi ↦ by aesop]
    aesop
  have hFixedByCoordImpJoint : ∀ β (z : h.W.M.F), DigitFiltrations.IsFixedOverVariable (T β) z → DigitFiltrations.IsFixedOverVariable (fun ω α ↦ T α ω) z :=
    fun β z hz ↦ hz.mono fun ω ω' e ↦ congrFun e β
  have hb : finsetBoxFold Finset.univ x₁ ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (fun ω α ↦ T α ω) y} :=
    (isBoxSubcone_replicationBound_fixed _).finsetBoxFold fun β _ ↦ ⟨(hx₁ β).1, hFixedByCoordImpJoint β _ (hx₁ β).2⟩
  have e₃ := (box_product_identities_of_indep hTopPowFourLeG hb.1 hu.1 (h.replication_bound_smul_box.2.1 _ _ hb.1 hu.1) hb.2 (hFixedByCoordImpJoint α u hu.2) hr
    (fixed_over_variable_is_closed_cone G).1.zero).2.2
  rw [box_zero_right, box_zero_right] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [((finset_box_independent_cones hT hTopPowFourLeG hK (fun β z hz ↦ hz) hx₁ hx₂ hr hr).2.2.2)]
  congr 1
  aesop

end Cone

section PlacePairingUpdates
variable {h : NumberFieldLocalShuktaData L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type}
  {G : DigitSampleSpace → Θ}

theorem finsetBox_update_box_mem_fixed_cone {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y}) {r : h.W.M.F}
    (hr : DigitFiltrations.IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r) α {quotientLabelType} {V : DigitSampleSpace → quotientLabelType} {v} (hComponentIdentity : IsNonpositiveOnFixedPoints v)
    (hUpperVLe : DigitFiltrations.IsFixedOverVariable V v) :
    finsetBoxFold Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y} := by
  refine (isBoxSubcone_replicationBound_fixed _).box _ ((isBoxSubcone_replicationBound_fixed _).finsetBoxFold fun β _ ↦ ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨hComponentIdentity, hUpperVLe.mono (DigitProbabilityLemmas.determined_by_pair_left _ _)⟩
    · simp [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e ↦ ?_⟩
      simp at e
      exact congrFun e.2.1 ⟨β, hb⟩
  simp [IsDeterminedBy]

theorem dist_placeEmbed_negStep_top_smul (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {targetY} {B : DigitBlock} {Y : DigitSampleSpace → targetY} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.toPlaceEmbedding p).centeredFiltrationLift (t • c • B.negateInput h.W)) ((h.toPlaceEmbedding p).centeredFiltrationLift (t • c • B.top h.W)) =
      t * dist (c • B.negateInput h.W) (c • B.top h.W) := by
  have hL := hB.localExpansion
  have hn :=
    IndexedPartitionFiltration.HasFiniteFiltrationSupport.move (⟨B.I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩ : (IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I).HasFiniteFiltrationSupport) B.g.2
  have hNegUnitStepEq : B.negateInput h.W = h.W.F (IndexedPartitionFiltration.move (↑B.g) (IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I)) :=
    smul_realization_eq_realization_move B.g ⟨B.I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩
  have hBTopEq : B.top h.W = h.W.F (IndexedPartitionFiltration.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, dist_scale_cone_points]
  by_cases hk : t * c = 0
  · aesop
  · have hk' := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq ↦ hq.scaleFiltration hk'
    have ht' := (kernel_partition_admissible_of_local hL).imp fun _ hq ↦ hq.scaleFiltration hk'
    rw [hNegUnitStepEq, hBTopEq, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (kernel_partition_admissible_of_local hL), hI p _ _ hn' ht',
      center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm hn').1, center_eq_self_of_slope_moment_zero (h.W.realization_mean_zero_and_norm ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (kernel_partition_admissible_of_local hL), dist_scale_cone_points]
    push_cast
    ring

theorem placePairing_add_sum_part_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) (hT : IsIndependentDigitFamily T) (hTopPowFourLeG : Indep (fun ω α ↦ T α ω) G)
    {r : h.W.M.F} (hr : DigitFiltrations.IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r) {y : h.W.M.F} (hy : IsNonpositiveOnFixedPoints y) {quotientLabelType targetZ : σ → Type}
    {V : ∀ α, DigitSampleSpace → quotientLabelType α} {Z : ∀ α, DigitSampleSpace → targetZ α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y}) (hV : ∀ α, DigitFiltrations.IsFixedOverVariable (V α) (x₀ α))
    (integerNodeProjectiveConv : ∀ α, Indep (Z α) (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)))
    (hZT : ∀ α, IsDeterminedBy (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * conePairing y (kernelPartitionFiltration h.W (Z α)) ≤
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift
        (finsetBoxFold Finset.univ (fun α ↦ x₀ α ⊞₂ c α • kernelPartitionFiltration h.W (Z α)) ⊞₂ r)) := by
  have placePairing_add_part_le_update {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y}) (α : σ) {quotientLabelType targetZ : Type} {V : DigitSampleSpace → quotientLabelType} {Z : DigitSampleSpace → targetZ} {v : h.W.M.F} (statusFlagWeight : v ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y}) (hUpperVLe : DigitFiltrations.IsFixedOverVariable V v) (integerNodeProjectiveConv : Indep Z (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G))) (hZT : IsDeterminedBy Z (T α)) (c : ℝ≥0) : (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ (Function.update x α v) ⊞₂ r)) +
          c * conePairing y (kernelPartitionFiltration h.W Z) ≤
        (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift
          (finsetBoxFold Finset.univ (Function.update x α (v ⊞₂ c • kernelPartitionFiltration h.W Z)) ⊞₂ r)) := by
    rw [← finsetBox_update_box_right_assoc hT hTopPowFourLeG hx hr α statusFlagWeight (smul_partFiltration2_mem_fixed_cone (hT.1 α) hZT c)]
    have hP := finsetBox_update_box_mem_fixed_cone hx hr hr0 α statusFlagWeight.1 hUpperVLe
    by_cases hc : c = 0
    · simp_all
    · have hc' := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
      have hF :=
        h.W.scale c _ hc (kernel_partition_admissible_of_local integerNodeProjectiveConv.1)
      have hr' := place_pairing_of_independent_inputs hI p integerNodeProjectiveConv ((kernel_partition_admissible_of_local integerNodeProjectiveConv.1).imp fun _ hq ↦ hq.scaleFiltration hc') (by
        rw [hF]
        exact (fixed_over_variable_is_closed_cone Z).1.smul c _ (partitionFiltration_fixed_by_stabilizer integerNodeProjectiveConv.1)) hP.2 hP.1.slopeMoment hy.slopeMoment
      rwa [hF, cone_pairing_smul_right] at hr'
  refine sum_increment_le_of_coord_update (fun x ↦ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α hAlphaMemS
  set IsActiveFourCyclePair : σ → h.W.M.F := fun β ↦ if β ∈ S then x₀ β ⊞₂ c β • kernelPartitionFiltration h.W (Z β) else x₀ β
  have hmem : ∀ β, IsActiveFourCyclePair β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp [IsActiveFourCyclePair, hb]
      exact (isBoxSubcone_replicationBound_fixed _).box _ (hx₀ β) _ (smul_partFiltration2_mem_fixed_cone (hT.1 β) (hZT β) (c β))
    aesop
  have hs := placePairing_add_part_le_update hmem α (hx₀ α) (hV α) (integerNodeProjectiveConv α) (hZT α) (c α)
  have e : Function.update IsActiveFourCyclePair α (x₀ α) = IsActiveFourCyclePair := by
    aesop
  simp_all

theorem placePairing_finsetBox_partition_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) (hT : IsIndependentDigitFamily T) (hTopPowFourLeG : Indep (fun ω α ↦ T α ω) G)
    {r : h.W.M.F} (hr : DigitFiltrations.IsFixedOverVariable G r) (hr0 : IsNonpositiveOnFixedPoints r) {y : h.W.M.F} (hy : IsNonpositiveOnFixedPoints y) {quotientLabelType targetY : σ → Type}
    [∀ α, Fintype (targetY α)] {V : ∀ α, DigitSampleSpace → quotientLabelType α} {Y : ∀ α, DigitSampleSpace → targetY α} {v : σ → h.W.M.F}
    (statusFlagWeight : ∀ α, v α ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y}) (hV : ∀ α, DigitFiltrations.IsFixedOverVariable (V α) (v α))
    (hScaledWindowGeOne : ∀ α, IsLocallyUniform (Y α)) (hY : ∀ α, Indep (Y α) (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)))
    (hSecondCoordinateControl : ∀ α, IsDeterminedBy (Y α) (T α))
    (hyV : ∀ α, DigitFiltrations.IsFixedOverVariable (commonRefinement (V α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift
        (finsetBoxFold Finset.univ (fun α ↦ v α ⊞₂ c α • kernelPartitionFiltration h.W (Y α)) ⊞₂ r)) ≤
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ v ⊞₂ r)) := by
  have placePairing_update_box_partition_le {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y}) (α : σ) {quotientLabelType targetY : Type} [Fintype targetY] {V : DigitSampleSpace → quotientLabelType} {Y : DigitSampleSpace → targetY} {v : h.W.M.F} (statusFlagWeight : v ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T α) y}) (hUpperVLe : DigitFiltrations.IsFixedOverVariable V v) (hScaledWindowGeOne : IsLocallyUniform Y) (hY : Indep Y (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G))) (hSecondCoordinateControl : IsDeterminedBy Y (T α)) (hyV : DigitFiltrations.IsFixedOverVariable (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y) (c : ℝ≥0) : (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift
          (finsetBoxFold Finset.univ (Function.update x α (v ⊞₂ c • kernelPartitionFiltration h.W Y)) ⊞₂ r)) ≤
        (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ (Function.update x α v) ⊞₂ r)) := by
    haveI := h.extended_filtered_system_is_dense
    rw [← finsetBox_update_box_right_assoc hT hTopPowFourLeG hx hr α statusFlagWeight (smul_partFiltration2_mem_fixed_cone (hT.1 α) hSecondCoordinateControl c)]
    have hP := finsetBox_update_box_mem_fixed_cone hx hr hr0 α statusFlagWeight.1 hUpperVLe
    set P := finsetBoxFold Finset.univ (Function.update x α v) ⊞₂ r
    obtain ⟨B, hB, hLiftComplementCompatibility⟩ := hScaledWindowGeOne.exists_lift_of_slice_tuple_mem_up hY
    have hBTopEq : B.top h.W = kernelPartitionFiltration h.W Y := hB.top
    have hsum : c • B.negateInput h.W ⊞₂ c • B.top h.W = 0 := smul_box_eq_zero_of_box_eq_zero (FiniteDigitModels.block_complement_box_top_zero B) c
    have hFlatLocusOfFixed : ∀ z : h.W.M.F, DigitFiltrations.IsFixedOverVariable (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) z →
        FlatLocus (c • B.negateInput h.W) (c • B.top h.W) z := fun z hz ↦ by
      have hq := FiniteDigitModels.compatible_of_opposite_pair_member B.opposite_pairs (DigitBlock.compatible_of_generated_away_block (hz.complCoordPartition hLiftComplementCompatibility))
      unfold MetricCone.FlatLocus at hq ⊢
      rw [cone_pairing_smul_right, cone_pairing_smul_right]
      nlinarith
    have hFlatLocusP := hFlatLocusOfFixed P hP.2
    have hon : B.IsFinitelySupportedSubspace (B.top h.W) := by
      rw [hBTopEq]
      exact (partitionFiltration_fixed_by_stabilizer hScaledWindowGeOne.1).on hB.ge
    have hFlatLocusStepTop : FlatLocus (c • B.negateInput h.W) (c • B.top h.W) (c • B.top h.W) := by
      have hq := FiniteDigitModels.partition_compatible_of_disjoint hon
      unfold MetricCone.FlatLocus at hq ⊢
      rw [cone_pairing_smul_smul, cone_pairing_smul_smul]
      nlinarith
    have hAtTopTranslation : (B.top h.W).slopeMoment = 0 := by rw [hBTopEq]
                                                               exact (partitionFiltration_replication_bound hScaledWindowGeOne.1).slopeMoment
    have hWeightedTailMeasurable : (B.negateInput h.W).slopeMoment = 0 := by
      have hq := congrArg ValuedFiltration.slopeMoment (FiniteDigitModels.block_complement_box_top_zero (W := h.W) B)
      rw [ValuedFiltration.slope_moment_box_add, hAtTopTranslation, ValuedFiltration.slope_moment_zero, add_zero] at hq
      simp_all
    have tensorProductLocalFactorization := centered_lift_pairing_bound (h.toPlaceEmbedding p) (by
      rw [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, hP.1.slopeMoment, hAtTopTranslation, mul_zero, add_zero]) (by rw [ValuedFiltration.slope_moment_smul, hWeightedTailMeasurable, mul_zero])
      (by rw [ValuedFiltration.slope_moment_smul, hAtTopTranslation, mul_zero]) hy.slopeMoment hsum (dist_placeEmbed_negStep_top_smul hI p hB c) (FlatLocus.box hsum hFlatLocusP hFlatLocusStepTop)
    have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.negateInput h.W = P := by
      rw [FlatLocus.box_assoc_on_compatible_points hsum hFlatLocusP hFlatLocusStepTop, cone_box_comm (c • B.top h.W), hsum, box_zero_right]
    have hSecondFiltrationEstimate : conePairing y (c • B.negateInput h.W) = 0 := by
      have hq := FiniteDigitModels.compatible_of_opposite_pair_member B.opposite_pairs (DigitBlock.compatible_of_generated_away_block (hyV.complCoordPartition hLiftComplementCompatibility))
      unfold MetricCone.FlatLocus at hq
      rw [hBTopEq, ((pairing_joint_full_of_indep hY.symm hyV).2), zero_add] at hq
      rw [cone_pairing_smul_right, hq, mul_zero]
    simp_all
  have hs := sum_increment_le_of_coord_update (fun x ↦ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ x ⊞₂ r)))
    (fun α ↦ v α ⊞₂ c α • kernelPartitionFiltration h.W (Y α)) v (fun _ ↦ 0) ?_
  · simp_all
  intro S α hAlphaMemS
  set IsActiveFourCyclePair : σ → h.W.M.F := fun β ↦ if β ∈ S then v β else v β ⊞₂ c β • kernelPartitionFiltration h.W (Y β)
  have hmem : ∀ β, IsActiveFourCyclePair β ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ DigitFiltrations.IsFixedOverVariable (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · aesop
    · simp [IsActiveFourCyclePair, hb]
      exact (isBoxSubcone_replicationBound_fixed _).box _ (statusFlagWeight β) _ (smul_partFiltration2_mem_fixed_cone (hT.1 β) (hSecondCoordinateControl β) (c β))
  have hk := placePairing_update_box_partition_le hmem α (statusFlagWeight α) (hV α) (hScaledWindowGeOne α) (hY α) (hSecondCoordinateControl α) (hyV α) (c α)
  have e : Function.update IsActiveFourCyclePair α (v α ⊞₂ c α • kernelPartitionFiltration h.W (Y α)) = IsActiveFourCyclePair := by
    aesop
  simp_all

omit [Fintype σ] [DecidableEq σ] in
theorem remaining_digit_box_fixed {targetX : σ → Type} {X : ∀ α, DigitSampleSpace → targetX α} {y : h.W.M.F} (hy : DigitFiltrations.IsFixedOverVariable (fun ω α ↦ X α ω) y)
    (hXCoordRelation : ∀ β, IsDeterminedBy (X β) (T β)) α {quotientLabelType} {V : DigitSampleSpace → quotientLabelType} (hXAlphaBound : IsDeterminedBy (X α) V) :
    DigitFiltrations.IsFixedOverVariable (commonRefinement V (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G)) y := by
  refine hy.mono fun ω ω' e ↦ funext fun β ↦ ?_
  simp at e
  by_cases hb : β = α
  · aesop
  · exact hXCoordRelation β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end PlacePairingUpdates

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

/-- Transfers a local-place pairing lower bound from one spliced coordinate family to an approximately equivalent one. -/
theorem placePairing_splice_exchange_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ targetXCoord targetYp targetRx targetC targetProj : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (targetXCoord α)]
    [∀ α, Fintype (targetYp α)] [∀ α, Fintype (targetRx α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, DigitSampleSpace → Γ₁ α) (Y₀ : ∀ α, DigitSampleSpace → Γ₂ α) (X : ∀ α, DigitSampleSpace → targetXCoord α) (Y' : ∀ α, DigitSampleSpace → targetYp α)
    (Rx : ∀ α, DigitSampleSpace → targetRx α) (C : ∀ α, DigitSampleSpace → targetC α) (quotBlockProj : ∀ α, DigitSampleSpace → targetProj α) (G : DigitSampleSpace → Θ)
    (hU : IsLocallyUniform (commonRefinement (fun ω α ↦ ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, IsDeterminedBy (C α) (commonRefinement (X'' α) (Y₀ α))) (hFirstEventualConstraint : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, IsLocallyUniform (commonRefinement (X α) (Y' α))) (hUnifX1Y1 : ∀ α, IsDeterminedBy (commonRefinement (X α) (Y' α)) (commonRefinement (X'' α) (Y₀ α)))
    (hXppY0FactorsXYp : ∀ α, IsDeterminedBy (commonRefinement (X'' α) (Y₀ α)) (commonRefinement (X α) (Y' α))) (hJointInputFactorization : ∀ α, IsDeterminedBy (quotBlockProj α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (kernelPartitionFiltration h.W (commonRefinement (X'' α) (C α))) (kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : IsNonpositiveOnFixedPoints y) (hy : IsFixedOverVariable (fun ω α ↦ X α ω) y) {o : ℝ} (hWitnessCondition : 0 ≤ o)
    (ho : ∀ α, -o ≤ conePairing y (kernelPartitionFiltration h.W (C α))) {r : h.W.M.F} (hr0 : IsNonpositiveOnFixedPoints r) (hr : IsFixedOverVariable G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        radialNorm y * (Fintype.card σ * s₀ * φ) ≤
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig h.W (fun α ↦ commonRefinement (quotBlockProj α) (Rx α)) s ⊞₂ r)) := by
  haveI := h.toExt.extended_filtered_system_is_dense
  set T : ∀ α, DigitSampleSpace → (Γ₁ α × Γ₂ α) × targetRx α := fun α ↦ commonRefinement (commonRefinement (X'' α) (Y₀ α)) (Rx α) with hTransportTermDef
  have hU' := hU
  obtain ⟨hTimePowLeVolume, -, hTopPowFourLeG⟩ := locally_uniform_pair_iff.1 hU'
  obtain ⟨hUniformCoordT, hExistsConvWeights⟩ := locally_uniform_pi_iff.1 hTimePowLeVolume
  have hFamilyCompatibility := indep_coordinate_digits_of_ne hU'
  have hIndepXppY0Rx := fun α ↦ (locally_uniform_pair_iff.1 (hUniformCoordT α)).2.2
  have hecke_comparison_condition : ∀ α, IsDeterminedBy (commonRefinement (X'' α) (Y₀ α)) (T α) := fun α ↦ DigitProbabilityLemmas.determined_by_pair_left _ _
  have hRxFactorsT : ∀ α, IsDeterminedBy (Rx α) (T α) := fun α ↦ DigitProbabilityLemmas.determined_by_pair_right _ _
  have hXppFactorsT := fun α ↦ residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_left _ _) (hecke_comparison_condition α)
  have residueIndexFintype := fun α ↦ residue_comparison_bound (hC α) (hecke_comparison_condition α)
  have hXFactorsXppY0 :=
    fun α ↦ residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_left _ _) (hUnifX1Y1 α)
  have hTruncationFixed := fun α ↦ residue_comparison_bound (hXFactorsXppY0 α) (hecke_comparison_condition α)
  have hYpFactorsT := fun α ↦ residue_comparison_bound ((fun α ↦ residue_comparison_bound (DigitProbabilityLemmas.determined_by_pair_right _ _) (hUnifX1Y1 α)) α) (hecke_comparison_condition α)
  have hProjFactorsT := fun α ↦ residue_comparison_bound (hJointInputFactorization α) (hTruncationFixed α)
  have hProjFactorsXppY0 := fun α ↦ residue_comparison_bound (hJointInputFactorization α) (hXFactorsXppY0 α)
  have hL := fun α ↦ (hUniformCoordT α).1
  have i₁ := fun α ↦
    indep_pair_right_of_indep_pair_left (hFirstEventualConstraint α) ((hFamilyCompatibility α).mono (joint_coords_factors_through_union (residueIndexFintype α) (hXppFactorsT α)) (DigitProbabilityLemmas.determined_by_refl _))
  have hIndepXY := fun α ↦ (locally_uniform_pair_iff.1 (hXY α)).2.2
  have i₃ := fun α ↦
    indep_pair_right_of_indep_pair_left (hIndepXY α).symm ((hFamilyCompatibility α).mono (joint_coords_factors_through_union (hYpFactorsT α) (hTruncationFixed α)) (DigitProbabilityLemmas.determined_by_refl _))
  have i₄ := fun α ↦
    indep_pair_right_of_indep_pair_left (hIndepXppY0Rx α).symm ((hFamilyCompatibility α).mono (joint_coords_factors_through_union (hRxFactorsT α) (hecke_comparison_condition α)) (DigitProbabilityLemmas.determined_by_refl _))

  set a : σ → h.W.M.F := fun α ↦ s α • kernelPartitionFiltration h.W (X'' α)
  set v : σ → h.W.M.F := fun α ↦ s α • kernelPartitionFiltration h.W (quotBlockProj α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | IsNonpositiveOnFixedPoints z ∧ DigitFiltrations.IsFixedOverVariable (T α) z} :=
    fun α ↦ smul_partFiltration2_mem_fixed_cone (hL α) (hXppFactorsT α) (s α)
  have statusFlagWeight : ∀ α, v α ∈ {z : h.W.M.F | IsNonpositiveOnFixedPoints z ∧ DigitFiltrations.IsFixedOverVariable (T α) z} :=
    fun α ↦ smul_partFiltration2_mem_fixed_cone (hL α) (hProjFactorsT α) (s α)
  have hVFixedByX : ∀ α, DigitFiltrations.IsFixedOverVariable (X α) (v α) :=
    fun α ↦ ((fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer ((hL α).local_of_determined_by (hProjFactorsT α)))).mono (hJointInputFactorization α)
  have hVFixedByXppY0 : ∀ α, DigitFiltrations.IsFixedOverVariable (commonRefinement (X'' α) (Y₀ α)) (v α) :=
    fun α ↦ ((fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer ((hL α).local_of_determined_by (hProjFactorsT α)))).mono (hProjFactorsXppY0 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x ↦ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ x ⊞₂ r)) with hψ
  have s₁ := placePairing_add_sum_part_le hI p hExistsConvWeights hTopPowFourLeG hr hr0 hy0 ha (fun α ↦ (fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer ((hL α).local_of_determined_by (hXppFactorsT α)))) i₁ residueIndexFintype s
  have hNegErrLeSumPairingC : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (C α)) := by
      intro α _
      have h₁ := hs α
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp at this
    linarith
  set ac : σ → h.W.M.F := fun α ↦ a α ⊞₂ s α • kernelPartitionFiltration h.W (C α)
  set e : σ → h.W.M.F := fun α ↦ v α ⊞₂ s α • kernelPartitionFiltration h.W (Y' α)
  have hac : ∀ α, ac α = s α • kernelPartitionFiltration h.W (commonRefinement (X'' α) (C α)) := fun α ↦ by
    rw [(partition_joint_eq_box_of_indep (hFirstEventualConstraint α).symm).1, smul_box_distrib]
  have he : ∀ α, e α = s α • kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Y' α)) := fun α ↦ by
    rw [(partition_joint_eq_box_of_indep ((hIndepXY α).mono (hJointInputFactorization α) (DigitProbabilityLemmas.determined_by_refl _))).1, smul_box_distrib]
  have hK : ∀ α, IsBoxCone {z : h.W.M.F | IsNonpositiveOnFixedPoints z ∧ DigitFiltrations.IsFixedOverVariable (T α) z} := fun α ↦ isBoxSubcone_replicationBound_fixed _
  have hFinsetBoxMeanZero : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | IsNonpositiveOnFixedPoints z ∧ DigitFiltrations.IsFixedOverVariable (T α) z}) →
      (finsetBoxFold Finset.univ x ⊞₂ r).slopeMoment = 0 := fun x hx ↦ by
    rw [ValuedFiltration.slope_moment_box_add, ((isBoxSubcone_replicationBound_fixed (h := h) (fun ω α ↦ T α ω)).finsetBoxFold (fun β _ ↦
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω ↦ congrFun hω β⟩)).1.slopeMoment, hr0.slopeMoment, add_zero]
  have hdist : dist (finsetBoxFold Finset.univ ac ⊞₂ r) (finsetBoxFold Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, dist_scale_cone_points]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := centered_lift_dist_le_cone_dist (h.toPlaceEmbedding p) hy0.slopeMoment hy0.slopeMoment (hFinsetBoxMeanZero ac (fun α ↦ (hK α).box _ (ha α) _ (smul_partFiltration2_mem_fixed_cone (hL α) (residueIndexFintype α) (s α)))) (hFinsetBoxMeanZero e (fun α ↦ (hK α).box _ (statusFlagWeight α) _ (smul_partFiltration2_mem_fixed_cone (hL α) (hYpFactorsT α) (s α))))
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ radialNorm y := dist_nonneg
  have s₂' : ψ ac - radialNorm y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith
  have s₃ := placePairing_finsetBox_partition_le hI p hExistsConvWeights hTopPowFourLeG hr hr0 hy0 statusFlagWeight hVFixedByX (fun α ↦ DigitProbabilityLemmas.locally_uniform_snd_of_pair (hXY α)) i₃ hYpFactorsT
    (fun α ↦ remaining_digit_box_fixed hy hTruncationFixed α (DigitProbabilityLemmas.determined_by_refl _)) s
  have s₄ := placePairing_add_sum_part_le hI p hExistsConvWeights hTopPowFourLeG hr hr0 hy0 statusFlagWeight hVFixedByXppY0 i₄ hRxFactorsT s
  have hSumPairingRxZero : ∑ α, (s α : ℝ) * conePairing y (kernelPartitionFiltration h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hip := pairing_joint_full_of_indep (W := h.W) (i₄ α).symm (remaining_digit_box_fixed (h := h) (G := G) hy hTruncationFixed α (hXFactorsXppY0 α))
    simp_all
  have productAlphabetTransfer : (fun α ↦ v α ⊞₂ s α • kernelPartitionFiltration h.W (Rx α)) =
      fun α ↦ s α • kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Rx α)) := funext fun α ↦ by
    rw [(partition_joint_eq_box_of_indep ((hIndepXppY0Rx α).mono (hProjFactorsXppY0 α) (DigitProbabilityLemmas.determined_by_refl _))).1, smul_box_distrib]
  rw [productAlphabetTransfer, hSumPairingRxZero, add_zero] at s₄
  have hSpliceXppEqBox : spliceConfig h.W X'' s = finsetBoxFold Finset.univ a := rfl
  have hSpliceProjRxEq : spliceConfig h.W (fun α ↦ commonRefinement (quotBlockProj α) (Rx α)) s =
      finsetBoxFold Finset.univ fun α ↦ s α • kernelPartitionFiltration h.W (commonRefinement (quotBlockProj α) (Rx α)) := rfl
  grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field

/-- Encodes almost-uniform finite fibers into equal-size blocks via an explicit bijection with controlled failure fraction. -/
theorem exists_uniform_fiber_block_encoding {Y Λ : Type} [Fintype Y] [DecidableEq Λ] [Nonempty Λ] (lam : Y → Λ) (good : Λ → Prop)
    [DecidablePred good] {s : ℕ} (hs : 1 ≤ s) {fiberUpper β : ℝ} (hsa : (s : ℝ) ≤ fiberUpper)
    (hFiberCardOrComparison : ∀ l, good l → s ≤ (Finset.univ.filter fun y ↦ lam y = l).card ∧
      (((Finset.univ.filter fun y ↦ lam y = l).card : ℕ) : ℝ) ≤ fiberUpper)
    (hExceptionalPrimeEstimate : (((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℕ) : ℝ) ≤ β * Fintype.card Y) :
    ∃ (h : Y → ℕ) (i : Λ → ℕ) (j : ℕ → Λ),
      (∃ e : Y ≃ Fin (Fintype.card Y), ∀ y, h y = (e y : ℕ) / s) ∧
      (((Finset.univ.filter fun y ↦ ¬ (good (lam y) ∧ j (h y) = lam y ∧ i (lam y) = h y)).card : ℕ) : ℝ) ≤
        (β + (1 - s / fiberUpper)) * Fintype.card Y := by
  classical
  have hT : ∀ l, ∃ t : Finset Y, (∀ y ∈ t, good l ∧ lam y = l) ∧ (good l → t.card = s) := by
    intro l
    by_cases hl : good l
    · obtain ⟨t, ht⟩ := Finset.powersetCard_nonempty.mpr (hFiberCardOrComparison l hl).1
      grind
    · exact ⟨∅, by simp, fun h ↦ absurd h hl⟩
  choose T hSubfiberSpec hTcard using hT
  obtain ⟨finiteExtensions, hMajorantSummable⟩ : ∃ finiteExtensions : Finset Λ, ∀ l, l ∈ finiteExtensions ↔ good l ∧ ∃ y, lam y = l :=
    ⟨(Finset.univ.image lam).filter good, fun l ↦ by simp [and_comm]⟩
  obtain ⟨k, ⟨hResultingRelation⟩⟩ : ∃ k, Nonempty (finiteExtensions ≃ Fin k) := ⟨_, ⟨finiteExtensions.equivFin⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Y → Prop, ∀ y, p y ↔ y ∈ T (lam y) := ⟨_, fun _ ↦ Iff.rfl⟩
  have hGoodOfSelected := fun y hy ↦ (hSubfiberSpec _ y ((hp y).1 hy)).1
  have hPointwiseControl := fun y hy ↦ (hMajorantSummable _).2 ⟨hGoodOfSelected y hy, y, rfl⟩
  let f : {y // p y} → finiteExtensions := fun y ↦ ⟨lam y.1, hPointwiseControl y.1 y.2⟩
  have hfc : ∀ g : finiteExtensions, Fintype.card {a : {y // p y} // f a = g} = s := by
    intro g
    have hg := ((hMajorantSummable _).1 g.2).1
    rw [← hTcard g.1 hg, ← Fintype.card_coe (T g.1)]
    refine Fintype.card_congr
      { toFun := fun a ↦ ⟨a.1.1, ?_⟩
        invFun := fun y ↦ ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun a ↦ rfl
        right_inv := fun y ↦ rfl }
    · aesop
    · grind
    grind
  obtain ⟨hFirstGatedBranchEval, hGapErrorLeUniformScale⟩ : ∃ hFirstGatedBranchEval : {y // p y} ≃ Fin k × Fin s, ∀ y, (hFirstGatedBranchEval y).1 = hResultingRelation (f y) :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun g ↦ Fintype.equivFinOfCardEq (hfc g)).trans
        ((Equiv.sigmaEquivProd finiteExtensions (Fin s)).trans (Equiv.prodCongr hResultingRelation (Equiv.refl _)))),
      fun y ↦ rfl⟩
  have hResidueScaleCompatibility : Fintype.card {y // p y} = k * s := by
    rw [Fintype.card_congr hFirstGatedBranchEval, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : k * s + Fintype.card {y // ¬ p y} = Fintype.card Y := by
    have := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum, hResidueScaleCompatibility] at this
    exact this
  let e : Y ≃ Fin (Fintype.card Y) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr (hFirstGatedBranchEval.trans finProdFinEquiv) (Fintype.equivFin {y // ¬ p y})).trans
        (finSumFinEquiv.trans (finCongr hcard)))
  have he : ∀ y (hy : p y), (e y : ℕ) = (hFirstGatedBranchEval ⟨y, hy⟩).2 + s * (hFirstGatedBranchEval ⟨y, hy⟩).1 := by
    intro y hy
    simp [e, Equiv.sumCompl_symm_apply_of_pos hy]
  have hLocalDivisibility : ∀ y (hy : p y), (e y : ℕ) / s = hResultingRelation ⟨lam y, hPointwiseControl y hy⟩ := by
    intro y hy
    rw [he y hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hFirstGatedBranchEval ⟨y, hy⟩).2.2, zero_add,
      hGapErrorLeUniformScale]
  refine ⟨fun y ↦ (e y : ℕ) / s,
    fun l ↦ if hl : l ∈ finiteExtensions then ((hResultingRelation ⟨l, hl⟩ : Fin k) : ℕ) else 0,
    fun n ↦ if hn : n < k then ((hResultingRelation.symm ⟨n, hn⟩ : finiteExtensions) : Λ) else Classical.arbitrary Λ,
    ⟨e, fun y ↦ rfl⟩, ?_⟩
  have hsub : (Finset.univ.filter fun y ↦ ¬ (good (lam y) ∧
      (fun n ↦ if hn : n < k then ((hResultingRelation.symm ⟨n, hn⟩ : finiteExtensions) : Λ) else Classical.arbitrary Λ)
        ((fun y ↦ (e y : ℕ) / s) y) = lam y ∧
      (fun l ↦ if hl : l ∈ finiteExtensions then ((hResultingRelation ⟨l, hl⟩ : Fin k) : ℕ) else 0) (lam y) =
        (fun y ↦ (e y : ℕ) / s) y)) ⊆ Finset.univ.filter fun y ↦ ¬ p y := by
    grind
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
  rw [← Fintype.card_subtype]
  have hTermBitBound : ((Finset.univ.filter fun y ↦ good (lam y)).card : ℝ) ≤ k * fiberUpper := by
    have h1 : (Finset.univ.filter fun y ↦ good (lam y)).card =
        ∑ l ∈ finiteExtensions, ((Finset.univ.filter fun y ↦ good (lam y)).filter fun y ↦ lam y = l).card := by
      refine Finset.card_eq_sum_card_fiberwise fun y hy ↦ (hMajorantSummable _).2 ⟨(Finset.mem_filter.1 hy).2, y, rfl⟩
    rw [h1, Nat.cast_sum]
    have hk : finiteExtensions.card = k := by simpa using Fintype.card_congr hResultingRelation
    calc ∑ l ∈ finiteExtensions, (((Finset.univ.filter fun y ↦ good (lam y)).filter fun y ↦ lam y = l).card : ℝ)
        ≤ ∑ _l ∈ finiteExtensions, fiberUpper := Finset.sum_le_sum (by
      intro l hl
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hFiberCardOrComparison l ((hMajorantSummable l).1 hl).1).2
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩)
      _ = k * fiberUpper := by rw [Finset.sum_const, nsmul_eq_mul, hk]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y ↦ good (lam y))
  have hN : ((k * s : ℕ) : ℝ) + (Fintype.card {y // ¬ p y} : ℝ) = Fintype.card Y := by
    exact_mod_cast hcard
  have hGoodCardSplit : ((Finset.univ.filter fun y ↦ good (lam y)).card : ℝ) +
      ((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℝ) = Fintype.card Y := by
    exact_mod_cast hsplit
  have ha : 0 < fiberUpper := lt_of_lt_of_le (by simpa) hsa
  have hScalarSignOrAnnihilation : 0 ≤ (s : ℝ) / fiberUpper := div_nonneg (Nat.cast_nonneg _) ha.le
  have hLowerEndpoint := (div_le_one ha).2 hsa
  have hqa : (s : ℝ) / fiberUpper * fiberUpper = s := div_mul_cancel₀ _ ha.ne'
  have hB0 : (0 : ℝ) ≤ ((Finset.univ.filter fun y ↦ ¬ good (lam y)).card : ℝ) := Nat.cast_nonneg _
  push_cast at hN
  nlinarith [mul_le_mul_of_nonneg_left hTermBitBound hScalarSignOrAnnihilation, mul_le_of_le_one_left hB0 hLowerEndpoint]

end ShuktaAnalysis.Field
open scoped BigOperators NumberField
open Classical
namespace ShuktaAnalysis.Field

section Box
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Finite coordinate box of side length Ω anchored at v with respect to an integral basis b. -/
def basisBox (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) : Finset O :=
  (Fintype.piFinset fun j ↦ Finset.Ico (v j) (v j + Ω)).map
    ⟨b.equivFun.symm, b.equivFun.symm.injective⟩

end Box

namespace BasisBoxLemmas
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem mem_basisBox_iff (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ basisBox b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold basisBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    have key := congrFun (b.equivFun.apply_symm_apply x) j
    simp_all
  · intro h
    exact ⟨b.equivFun z, fun j ↦ h j, b.equivFun.symm_apply_apply z⟩

theorem card_basisBox (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) :
    (basisBox b v Ω).card = Ω ^ Fintype.card D := by
  unfold basisBox
  simp

theorem abs_repr_le_basisSupNorm {b : Module.Basis D ℤ O} {y : O} {t : ℕ} (h : basisCoeffMaxAbs b y ≤ t) (j : D) :
    |b.repr y j| ≤ (t : ℤ) := by
  have h2 :=
    Finset.le_sup (f := fun j ↦ (b.repr y j).natAbs) (Finset.mem_univ j)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h

end BasisBoxLemmas

namespace HasIntegralBasisBounds
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c} (hb : HasIntegralBasisBounds b c)
include hb

/-- Upper-bounds the number of elements of an ideal coset inside a basis box via its absolute norm. -/
theorem card_basisBox_coset_mul_absNorm_le {𝔞 : Ideal (𝓞 L)} (weighted_point_bound : 𝔞 ≠ ⊥) (a : 𝓞 L) v (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) :
    ((((basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞) ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
  haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 weighted_point_bound
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.scalar_extension_comparison weighted_point_bound
  have hPiCoordMap := fun r j ↦
    BasisBoxLemmas.abs_repr_le_basisSupNorm (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hImageSetIdentity : (((basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞))).image
      (fun p ↦ p.1 + rep p.2) ⊆ basisBox b (fun j ↦ v j - t) (Ω + 2 * t) := by
    intro x hx
    obtain ⟨⟨z, r⟩, hzr, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product, Finset.mem_filter] at hzr
    rw [BasisBoxLemmas.mem_basisBox_iff]
    intro j
    have h1 := (BasisBoxLemmas.mem_basisBox_iff b v Ω z).1 hzr.1.1 j
    have h2 := abs_le.1 (hPiCoordMap r j)
    simp 
    omega
  have hcard := Finset.card_le_card hImageSetIdentity
  rw [Finset.card_image_of_injOn (by
    rintro ⟨z, r⟩ hz ⟨z', r'⟩ hz' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hz hz'
    simp at h
    have hr : r = r' := by
      have e : Ideal.Quotient.mk 𝔞 (z + rep r) = Ideal.Quotient.mk 𝔞 (z' + rep r') := by simp_all
      have hCriticalValueCondition := Ideal.Quotient.eq.mpr hz.1.2
      have hz2 := Ideal.Quotient.eq.mpr hz'.1.2
      grind
    simp_all), Finset.card_product, Finset.card_univ,
    BasisBoxLemmas.card_basisBox] at hcard
  rw [hN]
  exact_mod_cast hcard

/-- Lower-bounds the number of elements of an ideal coset inside a basis box via its absolute norm. -/
theorem le_card_basisBox_coset_mul_absNorm {𝔞 : Ideal (𝓞 L)} (weighted_point_bound : 𝔞 ≠ ⊥) (a : 𝓞 L) (v : D → ℤ) (Ω t : ℕ)
    (ht : c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t) (hSampleInhabitation : 2 * t ≤ Ω) :
    ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      (((basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞).card : ℝ) * Ideal.absNorm 𝔞 := by
  haveI := Ideal.finiteQuotientOfFreeOfNeBot 𝔞 weighted_point_bound
  haveI := Fintype.ofFinite (𝓞 L ⧸ 𝔞)
  obtain ⟨rep, hrep, hsize⟩ := hb.scalar_extension_comparison weighted_point_bound
  have hPiCoordMap := fun r j ↦
    BasisBoxLemmas.abs_repr_le_basisSupNorm (by exact_mod_cast (hsize r).trans ht) j
  have hN : Ideal.absNorm 𝔞 = Fintype.card (𝓞 L ⧸ 𝔞) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hImageSetIdentity : (basisBox b (fun j ↦ v j + t) (Ω - 2 * t)).image (fun x : 𝓞 L ↦
      (x - rep (Ideal.Quotient.mk 𝔞 (x - a)), Ideal.Quotient.mk 𝔞 (x - a))) ⊆
      ((basisBox b v Ω).filter fun z ↦ z - a ∈ 𝔞) ×ˢ (Finset.univ : Finset (𝓞 L ⧸ 𝔞)) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
    · rw [BasisBoxLemmas.mem_basisBox_iff] at hx ⊢
      intro j
      have h1 := hx j
      have h2 := abs_le.1 (hPiCoordMap (Ideal.Quotient.mk 𝔞 (x - a)) j)
      rw [map_sub b.repr x (rep (Ideal.Quotient.mk 𝔞 (x - a))), Finsupp.sub_apply]
      omega
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp_all
  have hcard := Finset.card_le_card hImageSetIdentity
  rw [Finset.card_image_of_injOn (by
    intro x _ y _ h
    aesop), Finset.card_product, Finset.card_univ,
    BasisBoxLemmas.card_basisBox] at hcard
  have e : ((Ω : ℝ) - 2 * t) = ((Ω - 2 * t : ℕ) : ℝ) := by
    simp_all
  rw [e, hN]
  exact_mod_cast hcard

end HasIntegralBasisBounds

namespace QuotientBoxFiber

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Computes the integral shift lift(x) - π * lift(y) in the ring of integers. -/
def shiftedBasisLift (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q yMod} (x : modularBasisCoordinates D q) (y : modularBasisCoordinates D yMod) : 𝓞 L :=
  liftModularBasisVector b x - π * liftModularBasisVector b y

def copyOnSubsetTensor (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q yMod : ℕ} (x : modularBasisCoordinates D q)
    (y : modularBasisCoordinates D yMod) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j ↦ b.repr (shiftedBasisLift b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (shiftedBasisLift b π x y))

/-- Predicate asserting that a quotient-and-box label determines a π-divisible shift landing strictly inside the coordinate box. -/
def IsGoodQuotientBoxLabel (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω yMod t : ℕ) {q : ℕ} (x : modularBasisCoordinates D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → liftModularBasisVector b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      liftModularBasisVector b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < yMod

namespace QuotientBoxCounting

theorem mem_basisBox_iff_repr {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) Ω (z : O) :
    z ∈ basisBox b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold basisBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp_all
  · intro h
    refine ⟨b.equivFun z, fun j ↦ ?_, b.equivFun.symm_apply_apply z⟩
    simp_all

theorem int_ediv_eq_iff_bounds {r v Ω : ℤ} (hSampleInhabitation : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) hSampleInhabitation).mp ⟨rfl, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ hSampleInhabitation.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem abs_repr_le_basisSupNorm {O : Type} [CommRing O] (b : Module.Basis D ℤ O) u (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ basisCoeffMaxAbs b u := by
  have h :=
    Finset.le_sup (f := fun j ↦ (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem basisSupNorm_le_of_abs_repr_le {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : basisCoeffMaxAbs b u ≤ n := by
  refine Finset.sup_le fun j _ ↦ ?_
  grind

theorem lift_modBasisCoord_eq_self {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {yMod : ℕ} [NeZero yMod] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < yMod) : liftModularBasisVector b (reduceBasisCoords b yMod w) = w := by
  refine b.ext_elem fun j ↦ ?_
  rw [basis_repr_lift_modular_vector]
  simp only [reduceBasisCoords]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem card_coord_mem_mul_eq {yMod : ℕ} [NeZero yMod] (j : D) (S : Finset (ZMod yMod)) :
    (Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ y j ∈ S).card * yMod = S.card * yMod ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y ↦ y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D ↦ (Finset.univ : Finset (ZMod yMod))) j S) := by
    grind
  have h2 : ∀ k, (Function.update (fun _ : D ↦ (Finset.univ : Finset (ZMod yMod))) j S k).card =
      if k = j then S.card else yMod := by
    aesop
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ ↦ h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D ↦ k = j) = {j} := by
    aesop
  have hf2 : (Finset.univ.filter fun k : D ↦ ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem card_zmod_boundary_le (yMod : ℕ) [NeZero yMod] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod yMod)).filter fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := by simp
  have hm1 := hm ▸ Nat.ceil_lt_add_one hr
  have hComparisonInequality := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod yMod)).filter
      fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (yMod - m) yMod := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp 
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      exact_mod_cast (lt_of_lt_of_le h hComparisonInequality)
    · have h' : (yMod : ℝ) ≤ k.val + m := by linarith
      have h'' : yMod ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective yMod)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (yMod - m) yMod)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h4 : (((Finset.univ : Finset (ZMod yMod)).filter
      fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast (by omega)
  linarith

end QuotientBoxCounting

/-- Bounds the fiber cardinalities and bad-label fraction of the quotient-and-box projection map. -/
theorem quotientBoxLabel_fiber_bounds {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hLocalSupportConstraint : 𝔫 ≠ ⊥) (hIdealLeSpanPi : 𝔫 ≤ Ideal.span {π}) {rowKernel : ℝ}
    (hStructuralCompatibility : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ rowKernel) (hOneLeNormRoot : 1 ≤ rowKernel) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (hInvPiHouseLeR : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * rowKernel ≤ t) (hOmegaFormula : 2 * t < Ω) {q yMod : ℕ} [NeZero yMod] (x : modularBasisCoordinates D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let fiberUpper : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ fiberUpper ∧
      (∀ l, IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x l →
        s ≤ (Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ copyOnSubsetTensor b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ copyOnSubsetTensor b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ fiberUpper) ∧
      (((Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦
          ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / yMod * (yMod : ℝ) ^ Fintype.card D := by
  intro s fiberUpper
  have hc1 := hb.one_le
  have hdc := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have hScalarNeZero := fun h ↦ hLocalSupportConstraint (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero hScalarNeZero
  have hSampleInhabitation : 0 < Ω := by omega
  have hOmegaIntPos : (0 : ℤ) < Ω := by exact_mod_cast hSampleInhabitation
  have hTwoTLtOmegaReal : (2 : ℝ) * t < Ω := by exact_mod_cast hOmegaFormula
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hNormRootLeT : rowKernel ≤ t := by nlinarith
  have hct :=
    le_trans (mul_le_mul_of_nonneg_left hStructuralCompatibility (by linarith)) ht
  have hR1 := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h ↦ hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have hStepConstantLeTotalCapacity : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := by bound
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hPositiveOrNonneg (by linarith) k
    have hOmegaAddTwoTPowNonneg : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    nlinarith
  have hs1 : 1 ≤ s := by aesop
  have hsa : (s : ℝ) ≤ fiberUpper := by
    have hSFloorLtBound : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      by bound
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ fiberUpper := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold IsGoodQuotientBoxLabel at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ copyOnSubsetTensor b π 𝔫 Ω x y = (v, a)).card =
        ((basisBox b (fun j ↦ (Ω : ℤ) * v j) Ω).filter fun z ↦ z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y ↦ shiftedBasisLift b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [copyOnSubsetTensor, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(QuotientBoxCounting.mem_basisBox_iff_repr b _ Ω _).mpr fun j ↦ ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (QuotientBoxCounting.int_ediv_eq_iff_bounds hOmegaIntPos).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro one_le_y_param _ y2 _ h
        simp only [shiftedBasisLift] at h
        exact lift_modular_basis_vector_injective b (mul_left_cancel₀ hπ (by linear_combination -h))
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have hConvolutionClosed := (QuotientBoxCounting.mem_basisBox_iff_repr b _ Ω z).mp hz'.1
        beta_reduce at hConvolutionClosed
        have hClassOrNormalizationEq := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z hClassOrNormalizationEq)
        have hw' : liftModularBasisVector b x - z = π * w := by rw [← hw]
                                                                ring
        have hwb := hg2 z w (fun j ↦ ⟨by linarith [(hConvolutionClosed j).1], by linarith [(hConvolutionClosed j).2]⟩) hw'
        have hApproximationDistLe : shiftedBasisLift b π x (reduceBasisCoords b yMod w) = z := by
          rw [shiftedBasisLift, QuotientBoxCounting.lift_modBasisCoord_eq_self b w hwb]
          linear_combination hw'
        refine ⟨reduceBasisCoords b yMod w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), hApproximationDistLe⟩
        simp only [copyOnSubsetTensor, hApproximationDistLe]
        refine Prod.ext (funext fun j ↦ (QuotientBoxCounting.int_ediv_eq_iff_bounds hOmegaIntPos).mpr (hConvolutionClosed j)) hClassOrNormalizationEq
    rw [key]
    have hUniformUpperOrConvexity := hb.card_basisBox_coset_mul_absNorm_le hLocalSupportConstraint a' (fun j ↦ (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.le_card_basisBox_coset_mul_absNorm hLocalSupportConstraint a' (fun j ↦ (Ω : ℤ) * v j) Ω t hct hOmegaFormula.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr hUniformUpperOrConvexity⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have hOneLeCCubeMulR : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]
                           positivity
    obtain ⟨GadgetRegister, hPointwiseUpperBound⟩ : ∃ GadgetRegister : Finset (ZMod yMod), GadgetRegister = (Finset.univ : Finset (ZMod yMod)).filter
        fun k ↦ (k.val : ℝ) < r ∨ (yMod : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have hExceptionalPrimeEstimate : ∀ y : modularBasisCoordinates D yMod, ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y) → ∃ j, y j ∈ GadgetRegister := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold IsGoodQuotientBoxLabel
      refine ⟨fun z hz ↦ ?_, fun z w hz hw j ↦ ?_⟩
      · simp only [copyOnSubsetTensor] at hz
        have h2 := hIdealLeSpanPi (Ideal.Quotient.eq.mp hz)
        have e : liftModularBasisVector b x - z = π * liftModularBasisVector b y - (z - shiftedBasisLift b π x y) := by simp only [shiftedBasisLift]
                                                                                                                        ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [copyOnSubsetTensor] at hz
        have hmul : π * (w - liftModularBasisVector b y) = shiftedBasisLift b π x y - z := by
          simp only [shiftedBasisLift]
          linear_combination -hw
        have hGeodesicComparison := hb.basis_max_coeff_le_of_mul_eq hπ hInvPiHouseLeR hmul
        have hDiffSupNormLeR : (basisCoeffMaxAbs b (w - liftModularBasisVector b y) : ℝ) ≤ r := by
          rw [hr]
          calc (basisCoeffMaxAbs b (w - liftModularBasisVector b y) : ℝ) ≤ c ^ 3 * R * basisCoeffMaxAbs b (shiftedBasisLift b π x y - z) := hGeodesicComparison
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left (by exact_mod_cast (by
          refine QuotientBoxCounting.basisSupNorm_le_of_abs_repr_le b _ _ fun k ↦ ?_
          have hCastLower := (QuotientBoxCounting.int_ediv_eq_iff_bounds hOmegaIntPos (r := b.repr (shiftedBasisLift b π x y) k)).mp rfl
          have hCastUpper := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          omega)) (by positivity)
        have hj := (QuotientBoxCounting.abs_repr_le_basisSupNorm b (w - liftModularBasisVector b y) j).trans hDiffSupNormLeR
        rw [map_sub, Finsupp.sub_apply, basis_repr_lift_modular_vector] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [hPointwiseUpperBound, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (yMod : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y ↦
        ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j ↦ Finset.univ.filter fun y ↦ y j ∈ GadgetRegister := by
      intro y hy
      simp_all
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hCombinedSizeCondition : (0 : ℝ) < yMod := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne yMod)
    have hcol : ∀ j, ((Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ y j ∈ GadgetRegister).card : ℝ) =
        GadgetRegister.card * (yMod : ℝ) ^ Fintype.card D / yMod := by
      intro j
      rw [eq_div_iff hCombinedSizeCondition.ne']
      exact_mod_cast QuotientBoxCounting.card_coord_mem_mul_eq j GadgetRegister
    have hSc : (GadgetRegister.card : ℝ) ≤ 2 * r + 2 := by
      rw [hPointwiseUpperBound]
      exact QuotientBoxCounting.card_zmod_boundary_le yMod hr0
    have hsum : (((Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦
        ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (GadgetRegister.card * (yMod : ℝ) ^ Fintype.card D / yMod) := by
      calc (((Finset.univ.filter fun y ↦
            ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : modularBasisCoordinates D yMod ↦ y j ∈ GadgetRegister).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (GadgetRegister.card * (yMod : ℝ) ^ Fintype.card D / yMod) := by
            simp_all
        _ = _ := by simp
    have hX : 0 ≤ (yMod : ℝ) ^ Fintype.card D / yMod := by positivity
    have hProfileCoeffUpperBound : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left hOneLeCCubeMulR (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * GadgetRegister.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]
                                                                        ring
      nlinarith
    calc (((Finset.univ.filter fun y ↦
          ¬ IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (GadgetRegister.card * (yMod : ℝ) ^ Fintype.card D / yMod) := hsum
      _ = (Fintype.card D * GadgetRegister.card) * ((yMod : ℝ) ^ Fintype.card D / yMod) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((yMod : ℝ) ^ Fintype.card D / yMod) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / yMod * (yMod : ℝ) ^ Fintype.card D := by ring

end QuotientBoxFiber
namespace QuotientBoxFiber

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

/-- Maps a modular basis coordinate vector to its ideal-quotient residue and Ω-block quotient coordinates. -/
def quotientBoxSummary (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q} (x : modularBasisCoordinates D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b x), optionalClassCode Ω x)

/-- Returns an exact quotient of u by π in the ring of integers when divisible, and zero otherwise. -/
def exactDivByPi (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

/-- Maps Ω-block indices u to the corresponding lattice box corner in the ring of integers. -/
def scaledBasisCorner (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j ↦ ((Ω * u j : ℕ) : ℤ)

def pairedMeet (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  scaledBasisCorner b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledBasisCorner b Ω r.2))

/-- Converts an integer-coordinate quotient-box label into a natural-coordinate label. -/
def intLabelToNatLabel {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j ↦ (l.1 j).toNat)

/-- Converts a natural-coordinate quotient-box label into an integer-coordinate label. -/
def natLabelToIntLabel {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j ↦ (r.2 j : ℤ), r.1)

/-- Divides the residual between a lifted coordinate vector and its coset-box anchor by π. -/
def quotientBoxResidualDiv (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : modularBasisCoordinates D q) : 𝓞 L :=
  exactDivByPi π (liftModularBasisVector b x - pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω x))

namespace QuotientBoxRecovery

theorem repr_equivFun_symm_apply (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  simp_all

theorem repr_cosetBoxAnchor_bounds (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (hRepSupNormLe : ∀ r, basisCoeffMaxAbs b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (pairedMeet b 𝔫 rep Ω r) j ∧
      b.repr (pairedMeet b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (pairedMeet b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledBasisCorner b Ω r.2))) j := by
    unfold pairedMeet
    simp 
    unfold scaledBasisCorner
    rw [repr_equivFun_symm_apply]
    simp
  have hn :=
    (Finset.le_sup (f := fun i ↦ (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledBasisCorner b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (hRepSupNormLe _)
  omega

end QuotientBoxRecovery

/-- Establishes label compatibility and exact coordinate recovery when the modular shift does not wrap around. -/
theorem quotientBox_exact_recovery_of_no_wrap (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (hIdealLeSpanPi : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (hRepSupNormLe : ∀ r, basisCoeffMaxAbs b (rep r) ≤ t) {Ω : ℕ} (hSampleInhabitation : 1 ≤ Ω) {q yMod : ℕ} [NeZero q] [NeZero yMod]
    (x : modularBasisCoordinates D q) (y : modularBasisCoordinates D yMod) (hw : liftModularBasisVector b (x - reduceBasisCoords b q (π * liftModularBasisVector b y)) = shiftedBasisLift b π x y) :
    natLabelToIntLabel (quotientBoxSummary b 𝔫 Ω (x - reduceBasisCoords b q (π * liftModularBasisVector b y))) = copyOnSubsetTensor b π 𝔫 Ω x y ∧
      intLabelToNatLabel (copyOnSubsetTensor b π 𝔫 Ω x y) = quotientBoxSummary b 𝔫 Ω (x - reduceBasisCoords b q (π * liftModularBasisVector b y)) ∧
      y + reduceBasisCoords b yMod (quotientBoxResidualDiv b 𝔫 rep Ω π (x - reduceBasisCoords b q (π * liftModularBasisVector b y))) =
        reduceBasisCoords b yMod (exactDivByPi π (liftModularBasisVector b x - pairedMeet b 𝔫 rep Ω (intLabelToNatLabel (copyOnSubsetTensor b π 𝔫 Ω x y)))) ∧
      (IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (copyOnSubsetTensor b π 𝔫 Ω x y) →
        reduceBasisCoords b q (pairedMeet b 𝔫 rep Ω (intLabelToNatLabel (copyOnSubsetTensor b π 𝔫 Ω x y)) +
          π * liftModularBasisVector b (reduceBasisCoords b yMod (exactDivByPi π (liftModularBasisVector b x - pairedMeet b 𝔫 rep Ω (intLabelToNatLabel (copyOnSubsetTensor b π 𝔫 Ω x y)))))) = x) := by
  have liftModularBasisVector_modCoord_eq [NeZero yMod] (v : 𝓞 L) (statusFlagWeight : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < yMod) : liftModularBasisVector b (reduceBasisCoords b yMod v) = v := by
    apply b.ext_elem
    intro j
    rw [basis_repr_lift_modular_vector]
    show (((b.repr v j : ℤ) : ZMod yMod).val : ℤ) = b.repr v j
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (statusFlagWeight j).1 (statusFlagWeight j).2
  set X := x - reduceBasisCoords b q (π * liftModularBasisVector b y)
  have hLiftXEqShifted := hw
  have hShiftedLiftReprEq : ∀ j, b.repr (shiftedBasisLift b π x y) j = ((X j).val : ℤ) := fun j ↦ by rw [← hLiftXEqShifted, basis_repr_lift_modular_vector]
  have h1 : natLabelToIntLabel (quotientBoxSummary b 𝔫 Ω X) = copyOnSubsetTensor b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (shiftedBasisLift b π x y) j / Ω
      simp_all
    · show Ideal.Quotient.mk 𝔫 (liftModularBasisVector b X) = Ideal.Quotient.mk 𝔫 (shiftedBasisLift b π x y)
      simp_all
  have h2 : intLabelToNatLabel (copyOnSubsetTensor b π 𝔫 Ω x y) = quotientBoxSummary b 𝔫 Ω X := by
    rw [← h1]
    rfl
  have hCardMulLoEq : Ideal.Quotient.mk 𝔫 (pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (liftModularBasisVector b X) := by
    simp [pairedMeet, map_add, hrep]
    abel
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp (hIdealLeSpanPi (Ideal.Quotient.eq.mp hCardMulLoEq.symm))
  have hT : quotientBoxResidualDiv b 𝔫 rep Ω π X = w := by
    show exactDivByPi π (liftModularBasisVector b X - pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω X)) = w
    simp_all [exactDivByPi]
  have hx : liftModularBasisVector b x - pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω X) = π * (w + liftModularBasisVector b y) := by
    rw [mul_add, ← hw', hLiftXEqShifted]
    simp [shiftedBasisLift]
    ring
  have hx' : pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω X) + π * (w + liftModularBasisVector b y) = liftModularBasisVector b x := by
    grind
  have hD : exactDivByPi π (liftModularBasisVector b x - pairedMeet b 𝔫 rep Ω (quotientBoxSummary b 𝔫 Ω X)) = w + liftModularBasisVector b y := by
    simp_all [exactDivByPi]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, reduce_basis_coords_add, reduce_basis_coords_lift, add_comm]
  · intro hg
    have hmem := hg.2 _ _ (by
    intro j
    have hl : (copyOnSubsetTensor b π 𝔫 Ω x y).1 j = (((quotientBoxSummary b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (shiftedBasisLift b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      simp_all
    have hn := QuotientBoxRecovery.repr_cosetBoxAnchor_bounds b 𝔫 hRepSupNormLe Ω (quotientBoxSummary b 𝔫 Ω X) j
    grind) hx
    rw [h2, hD, liftModularBasisVector_modCoord_eq _ hmem, hx', reduce_basis_coords_lift]

end QuotientBoxFiber
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
namespace QuotientBoxFiber

theorem matrix_defect_le_complement {c R rowKernel N : ℝ} {d Ω t q yMod : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (hStructuralCompatibility : 1 ≤ rowKernel)
    (hN : 0 < N) (ht : c * rowKernel ≤ t) (ht' : (t : ℝ) < c * rowKernel + 1) (hOmegaFormula : 2 * t < Ω) (hq : 0 < q)
    (hCombinedSizeCondition : 0 < yMod) :
    (d : ℝ) * ⌊c ^ 3 * R * yMod⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / yMod +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * yMod / q + R * ((Ω : ℝ) + rowKernel) / yMod + rowKernel / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hZeroCondition : (0 : ℝ) < R := by linarith
  have hNormRootPos : (0 : ℝ) < rowKernel := by linarith
  have hq' : (0 : ℝ) < q := by simp_all
  have hYModRealPos : (0 : ℝ) < yMod := by exact_mod_cast hCombinedSizeCondition
  have hTwoTLtOmegaReal : (2 : ℝ) * t < Ω := by exact_mod_cast hOmegaFormula
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := by simp
  have hWeightSumNonneg : (0 : ℝ) < Ω := by linarith
  have hProfileCoeffUpperBound : c ^ 4 ≤ c ^ 5 := by bound
  have hSecondaryRatePos : c ^ 2 ≤ c ^ 5 := by bound
  have hErrorScaleNonneg := pow_pos hc0 5
  have hNodeIndexCard : 1 ≤ c * rowKernel := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * yMod⌋₊ / q ≤ 10 * c ^ 5 * (R * yMod / q) := by
    rw [show 10 * c ^ 5 * (R * yMod / q) = 10 * c ^ 5 * (R * yMod) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * yMod⌋₊ : ℝ) ≤ c ^ 3 * R * yMod := Nat.floor_le (by positivity)
    have hRMulYModPos := mul_pos hZeroCondition hYModRealPos
    nlinarith
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / yMod ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + rowKernel) / yMod) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + rowKernel) / yMod) = 10 * c ^ 5 * R * ((Ω : ℝ) + rowKernel) / yMod by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * rowKernel) := by
      nlinarith
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * rowKernel) := by positivity
    nlinarith
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (rowKernel / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := by bound
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      grind
    have hScaledWidthPowerLeLo : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have hComparisonInequality : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow hComparisonInequality d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := hScaledWidthPowerLeLo.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * rowKernel / Ω := by
      rw [le_div_iff₀ hWeightSumNonneg]
      have hc1 := mul_le_mul_of_nonneg_left hNodeIndexCard hc0.le
      have hct := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := by bound
        _ ≤ 8 * c ^ 2 * rowKernel := by nlinarith
    have hfin : 8 * c ^ 2 * rowKernel / Ω ≤ 10 * c ^ 5 * (rowKernel / Ω) := by
      rw [show 10 * c ^ 5 * (rowKernel / Ω) = 10 * c ^ 5 * rowKernel / Ω by ring]
      bound
    linarith
  linarith

/-- Shows the quotient-box error bound trivially exceeds 1 whenever the box side length Ω is at most 2 * t. -/
theorem one_le_quotientBox_error_of_small_omega {c R rowKernel : ℝ} {Ω t q yMod : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (hStructuralCompatibility : 1 ≤ rowKernel)
    (ht' : (t : ℝ) < c * rowKernel + 1) (hSampleInhabitation : 1 ≤ Ω) (hOmegaFormula : Ω ≤ 2 * t) (hq : 0 < q) (hCombinedSizeCondition : 0 < yMod) :
    1 ≤ 10 * c ^ 5 * (R * yMod / q + R * ((Ω : ℝ) + rowKernel) / yMod + rowKernel / Ω) := by
  have hNormRootPos : (0 : ℝ) < rowKernel := by linarith
  have hOmegaBound : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast hOmegaFormula
  have hNodeIndexCard : 1 ≤ c * rowKernel := by nlinarith
  have hErrorScaleNonneg : c ≤ c ^ 5 := by bound
  have hCMulRootLeCPow5 := mul_le_mul_of_nonneg_right hErrorScaleNonneg hNormRootPos.le
  have hNormEstimate : 1 ≤ 10 * c ^ 5 * (rowKernel / Ω) := by
    rw [show 10 * c ^ 5 * (rowKernel / Ω) = 10 * c ^ 5 * rowKernel / Ω by ring, le_div_iff₀ (by simpa)]
    linarith
  have hA : (0 : ℝ) ≤ R * yMod / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + rowKernel) / yMod := by positivity
  nlinarith

end QuotientBoxFiber
open scoped BigOperators NumberField
open Shukta DigitFiltrations

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

/-- Projects a modular coordinate vector to its ideal-quotient residue and Ω-block quotient coordinates. -/
def quotientBoxProjection (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q} (x : modularBasisCoordinates D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b x), optionalClassCode Ω x)

/-- Constructs an almost-invertible quotient-and-box encoding of a shifted uniform modular coordinate pair. -/
theorem exists_quotientBox_fiber_encoding {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hLocalSupportConstraint : 𝔫 ≠ ⊥) (hIdealLeSpanPi : 𝔫 ≤ Ideal.span {π}) {rowKernel : ℝ}
    (hStructuralCompatibility : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ rowKernel) (hOneLeNormRoot : 1 ≤ rowKernel) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (hInvPiHouseLeR : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (hSampleInhabitation : 1 ≤ Ω)
    {q yMod : ℕ} [NeZero q] [NeZero yMod] {X'' : DigitSampleSpace → modularBasisCoordinates D q} {Y₀ : DigitSampleSpace → modularBasisCoordinates D yMod} (hU : IsLocallyUniform (commonRefinement X'' Y₀)) :
    let X : DigitSampleSpace → modularBasisCoordinates D q := fun ω ↦ X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * yMod / q + R * ((Ω : ℝ) + rowKernel) / yMod + rowKernel / Ω)
    ∃ (C : DigitSampleSpace → ℕ) (Y' : DigitSampleSpace → modularBasisCoordinates D yMod), IsDeterminedBy C (commonRefinement X'' Y₀) ∧ Indep C X'' ∧ IsDeterminedBy Y' (commonRefinement X Y₀) ∧
      IsDeterminedBy Y₀ (commonRefinement X Y') ∧ IsLocallyUniform (commonRefinement X Y') ∧
      ∃ (f : modularBasisCoordinates D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod → modularBasisCoordinates D q × ℕ),
        uniformEventProb (fun ω ↦ f (X'' ω, C ω) ≠ (quotientBoxProjection b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        uniformEventProb (fun ω ↦ g (quotientBoxProjection b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 := hb.one_le
  have hdc := hb.card_le
  have hPiCoeNeZero := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) hPiCoeNeZero) hR
  have hScalarSignOrAnnihilation := Nat.pos_of_ne_zero (NeZero.ne q)
  have hYModNatPos := Nat.pos_of_ne_zero (NeZero.ne yMod)
  have hIndepXppY0 := (locally_uniform_pair_iff.1 hU).2.2
  have hLocallyUniformAfterShear := (locally_uniform_pair_iff.1 hU).1
  let e1 : modularBasisCoordinates D q × modularBasisCoordinates D yMod ≃ modularBasisCoordinates D q × modularBasisCoordinates D yMod :=
    { toFun := fun p ↦ (p.1 - reduceBasisCoords b q (π * liftModularBasisVector b p.2), p.2)
      invFun := fun p ↦ (p.1 + reduceBasisCoords b q (π * liftModularBasisVector b p.2), p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have hUniformPairXY0 := hU.comp (equal_fiber_sizes_of_equiv e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * rowKernel ≤ t ∧ (t : ℝ) < c * rowKernel + 1 :=
    ⟨⌈c * rowKernel⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases hOmegaFormula : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      QuotientBoxFiber.one_le_quotientBox_error_of_small_omega hc1 (by linarith) hOneLeNormRoot ht' hSampleInhabitation (by omega) hScalarSignOrAnnihilation hYModNatPos
    exact ⟨fun _ ↦ 0, Y₀, fun _ _ _ ↦ rfl,
      hIndepXppY0.symm.mono (fun _ _ _ ↦ rfl) (DigitProbabilityLemmas.determined_by_refl X''),
      DigitProbabilityLemmas.determined_by_pair_right _ _, DigitProbabilityLemmas.determined_by_pair_right _ _, hUniformPairXY0, fun _ ↦ 0, fun _ ↦ 0,
      (DigitProbabilityLemmas.finite_entropy_formula _).trans h1, (DigitProbabilityLemmas.finite_entropy_formula _).trans h1⟩
  obtain ⟨rep, hrep, hRepNormBound⟩ := hb.scalar_extension_comparison hLocalSupportConstraint
  have hRepSupNormLe : ∀ r, basisCoeffMaxAbs b (rep r) ≤ t := by
    intro r
    have h1 :=
      (hRepNormBound r).trans ((mul_le_mul_of_nonneg_left hStructuralCompatibility (by linarith)).trans ht)
    exact_mod_cast h1
  have hCardModCoordsEqPow : (Fintype.card (modularBasisCoordinates D yMod) : ℝ) = (yMod : ℝ) ^ Fintype.card D := by
    simp [modularBasisCoordinates, ZMod.card]
  have hExistsFiberMaps : ∀ x : modularBasisCoordinates D q, ∃ (H : modularBasisCoordinates D yMod → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : modularBasisCoordinates D yMod ≃ Fin (Fintype.card (modularBasisCoordinates D yMod)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y ↦ ¬ (QuotientBoxFiber.IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω x y) ∧
          J (H y) = QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω x y ∧ I (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / yMod +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (modularBasisCoordinates D yMod) := by
    intro x
    have hg := QuotientBoxFiber.quotientBoxLabel_fiber_bounds hb hπ hLocalSupportConstraint hIdealLeSpanPi hStructuralCompatibility hOneLeNormRoot hR hInvPiHouseLeR ht hOmegaFormula (yMod := yMod) x
    dsimp only at hg
    obtain ⟨hs1, hsa, hFiberCardOrComparison, hExceptionalPrimeEstimate⟩ := hg
    exact exists_uniform_fiber_block_encoding (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω x) (QuotientBoxFiber.IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t x) hs1 hsa hFiberCardOrComparison
      (by rw [hCardModCoordsEqPow]; exact hExceptionalPrimeEstimate)
  choose H I J hBlockEquivExists hFiberBadCountLe using hExistsFiberMaps
  choose E hE using hBlockEquivExists
  let hFirstDerivedBound : modularBasisCoordinates D q × modularBasisCoordinates D yMod ≃ modularBasisCoordinates D q × modularBasisCoordinates D yMod :=
    { toFun := fun p ↦ (p.1, p.2 + reduceBasisCoords b yMod (QuotientBoxFiber.quotientBoxResidualDiv b 𝔫 rep Ω π p.1))
      invFun := fun p ↦ (p.1, p.2 - reduceBasisCoords b yMod (QuotientBoxFiber.quotientBoxResidualDiv b 𝔫 rep Ω π p.1))
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  let Φ : modularBasisCoordinates D q × modularBasisCoordinates D yMod ≃ modularBasisCoordinates D q × Fin (Fintype.card (modularBasisCoordinates D yMod)) :=
    { toFun := fun p ↦ (p.1, E p.1 p.2)
      invFun := fun p ↦ (p.1, (E p.1).symm p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  let C : DigitSampleSpace → ℕ := fun ω ↦ H (X'' ω) (Y₀ ω)
  let Y' : DigitSampleSpace → modularBasisCoordinates D yMod := fun ω ↦ Y₀ ω + reduceBasisCoords b yMod (QuotientBoxFiber.quotientBoxResidualDiv b 𝔫 rep Ω π (X ω))
  have hW : uniformEventProb (fun ω ↦ liftModularBasisVector b (X ω) ≠ QuotientBoxFiber.shiftedBasisLift b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * yMod⌋₊ / q := by
    have hind :=
      hIndepXppY0.mono (DigitProbabilityLemmas.determined_by_refl X'') (fun ω ω' h ↦ by
        have h' := h
        show -(π * liftModularBasisVector b (Y₀ ω)) = -(π * liftModularBasisVector b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, basisCoeffMaxAbs b (-(π * liftModularBasisVector b (Y₀ ω))) ≤ ⌊c ^ 3 * R * yMod⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : basisCoeffMaxAbs b (-(π * liftModularBasisVector b (Y₀ ω))) = basisCoeffMaxAbs b (π * liftModularBasisVector b (Y₀ ω)) := by
        simp [basisCoeffMaxAbs]
      rw [hneg]
      have h1 := hb.basis_max_coeff_mul_le π (liftModularBasisVector b (Y₀ ω))
      have h2 : (basisCoeffMaxAbs b (liftModularBasisVector b (Y₀ ω)) : ℝ) ≤ yMod := by exact_mod_cast (basis_max_coeff_lift_lt_modulus b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (ScalarQuotientBox.uniformEventProb_mono ?_) (prob_lift_translate_ne_add_le b hLocallyUniformAfterShear hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = translateModularCoords b (X'' ω) (-(π * liftModularBasisVector b (Y₀ ω))) := by
      show X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)) = X'' ω + reduceBasisCoords b q (-(π * liftModularBasisVector b (Y₀ ω)))
      rw [← reduce_basis_coords_hom_apply, ← reduce_basis_coords_hom_apply, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [QuotientBoxFiber.shiftedBasisLift, sub_eq_add_neg]
  have hF : uniformEventProb (fun ω ↦ ¬ (QuotientBoxFiber.IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t (X'' ω) (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / yMod +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : modularBasisCoordinates D q × modularBasisCoordinates D yMod → Prop := fun p ↦
      ¬ (QuotientBoxFiber.IsGoodQuotientBoxLabel b π 𝔫 Ω yMod t p.1 (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := DigitProbabilityLemmas.event_prob_of_locally_uniform hU P
    refine (le_of_eq hpr).trans ?_
    unfold SharedLabelAssignment.uniformEventProb
    have hp1 := Fintype.card_pos (α := modularBasisCoordinates D q)
    have hp2 := Fintype.card_pos (α := modularBasisCoordinates D yMod)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : modularBasisCoordinates D q, (((Finset.univ.filter fun y ↦ P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ ↦ by congr
    calc ∑ x : modularBasisCoordinates D q, (((Finset.univ.filter fun y ↦ P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : modularBasisCoordinates D q, (2 * c ^ 4 * R * (Ω + t + 1) / yMod +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (modularBasisCoordinates D yMod) :=
          Finset.sum_le_sum fun x _ ↦ hFiberBadCountLe x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hPositiveNormOrScale : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hLocalSupportConstraint (Ideal.absNorm_eq_zero_iff.1 h))
  have hJointlyIndepShifted : uniformEventProb _ ≤ τ₀ := (ScalarQuotientBox.event_prob_or_le_add _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact QuotientBoxFiber.matrix_defect_le_complement hc1 hdc hR1 hOneLeNormRoot hPositiveNormOrScale ht ht' hOmegaFormula hScalarSignOrAnnihilation hYModNatPos))
  let f : modularBasisCoordinates D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod := fun p ↦
    (QuotientBoxFiber.intLabelToNatLabel (J p.1 p.2),
      reduceBasisCoords b yMod (QuotientBoxFiber.exactDivByPi π (liftModularBasisVector b p.1 - QuotientBoxFiber.pairedMeet b 𝔫 rep Ω (QuotientBoxFiber.intLabelToNatLabel (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod → modularBasisCoordinates D q × ℕ := fun p ↦
    (reduceBasisCoords b q (QuotientBoxFiber.pairedMeet b 𝔫 rep Ω p.1 + π * liftModularBasisVector b p.2),
      I (reduceBasisCoords b q (QuotientBoxFiber.pairedMeet b 𝔫 rep Ω p.1 + π * liftModularBasisVector b p.2)) (QuotientBoxFiber.natLabelToIntLabel p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (ScalarQuotientBox.uniformEventProb_mono ?_) hJointlyIndepShifted,
    le_trans (ScalarQuotientBox.uniformEventProb_mono ?_) hJointlyIndepShifted⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have hUniformFrame := hU.comp (equal_fiber_sizes_of_equiv Φ)
    refine (locally_uniform_pair_iff.1 hUniformFrame).2.2.symm.mono ?_ (DigitProbabilityLemmas.determined_by_refl X'')
    intro ω ω' h
    aesop
  · intro ω ω' h
    grind
  · intro ω ω' h
    grind
  · exact (hU.comp (equal_fiber_sizes_of_equiv e1)).comp (equal_fiber_sizes_of_equiv hFirstDerivedBound)
  · intro ω hSideCondition
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, shift_scale_tendsto_atTop, hI⟩ := hc
    obtain ⟨m1, hAuxiliaryIdentity, hSummationBound, hScaledAuxiliaryBound⟩ := QuotientBoxFiber.quotientBox_exact_recovery_of_no_wrap b hπ hIdealLeSpanPi hrep hRepSupNormLe hSampleInhabitation (X'' ω) (Y₀ ω) hw
    apply hSideCondition
    show (QuotientBoxFiber.intLabelToNatLabel (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      reduceBasisCoords b yMod (QuotientBoxFiber.exactDivByPi π (liftModularBasisVector b (X'' ω) -
        QuotientBoxFiber.pairedMeet b 𝔫 rep Ω (QuotientBoxFiber.intLabelToNatLabel (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (quotientBoxProjection b 𝔫 Ω (X ω), Y' ω)
    rw [shift_scale_tendsto_atTop]
    exact Prod.ext hAuxiliaryIdentity hSummationBound.symm
  · intro ω hSideCondition
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, shift_scale_tendsto_atTop, hI⟩ := hc
    obtain ⟨m1, hAuxiliaryIdentity, hSummationBound, hScaledAuxiliaryBound⟩ := QuotientBoxFiber.quotientBox_exact_recovery_of_no_wrap b hπ hIdealLeSpanPi hrep hRepSupNormLe hSampleInhabitation (X'' ω) (Y₀ ω) hw
    apply hSideCondition
    have hY' : Y' ω = reduceBasisCoords b yMod (QuotientBoxFiber.exactDivByPi π (liftModularBasisVector b (X'' ω) -
        QuotientBoxFiber.pairedMeet b 𝔫 rep Ω (QuotientBoxFiber.intLabelToNatLabel (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := hSummationBound
    have hr : quotientBoxProjection b 𝔫 Ω (X ω) = QuotientBoxFiber.intLabelToNatLabel (QuotientBoxFiber.copyOnSubsetTensor b π 𝔫 Ω (X'' ω) (Y₀ ω)) := hAuxiliaryIdentity.symm
    aesop

end ShuktaAnalysis.Field
end
end
end
