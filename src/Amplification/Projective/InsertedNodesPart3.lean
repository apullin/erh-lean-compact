module

public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Fourier.ExactShiftedPairings
public import DigitFiltration.Assembly.TruncationAndStability
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.ProfileOrder
public import Amplification.Projective.InsertedNodesPart2
public import Amplification.Projective.DerivativeLowerBounds
public import DigitFiltration.Fourier.ShearedFamilyEstimates
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.FlatDigitBoxes
public import Amplification.Lifts.CenteredComparisons
public import Shukta.AnalyticPrerequisites
public import ShuktaDegree.LatticeDegrees
public import Filtration.Valued.ConvolutionMetric
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Probability.SampleSpaces
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Shears.CarrylessComparison
public import PolynomialFiltration.DivisorGeneration
public import ShuktaDegree.DivisorObjectives
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.FiniteJetProfilesPart2
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import ShuktaDegree.Nodes.FiniteJetProfilesPart3
public import RankedSubspace.Tensor.IntervalMaps
public import PolynomialFiltration.GradedSaturation
public import RankedSubspace.ConstraintRealization
public import DigitFiltration.Projective.SectionSplitting
public import PolynomialFiltration.CompletedActions
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.OppositePairings
public import Amplification.Lifts.ResidueTowerPairings
public import TensorValuation.Graph.IntegralRestrictions
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Assembly.WeightedProfileSums
public import DigitFiltration.Profiles.CombinationCores
public import PrimeEstimate.TiledWindowSums
public import DigitFiltration.Shears.PrimeLocalCoordinates
public import Mathlib
public import Amplification.Windows.QuarticTiles
public import ShuktaDegree.Nodes.GridMidpointEstimates

/-! Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

namespace ShuktaAnalysis.FourierKernelPairing
open Cone MeasureTheory Finset ProjectiveNodeScores

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
theorem const_excess_gap_eq_max (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp [scaledDiagonalScore, nsmul_eq_mul, Real.coe_toNNReal', ← mul_sub]

open Cone.ScaledDiagonalScores Cone.FourierProfileStability Real in
/-- Upper-bounds the log-digit integral of the excess gap for constant profile families. -/
theorem const_excess_gap_integral_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi exclSet : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (profile_le_max_bound : ∀ μ, (a m μ : ℝ) ≤ exclSet) :
    digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤ N.card * exclSet * log p := by
  rw [digitWeightMass, ← log_digit_measure_real_univ]
  refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
  filter_upwards [] with μ
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Cone.Order.restrict_digit_interval_apply]
  split_ifs with hμ
  · refine (scaled_diagonal_score_le_weight_sum _ m (digit_parameter_pos_of_mem hμ).le).trans
      ((sum_profile_tsub_le_sum_upper m μ).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (profile_le_max_bound μ) (Nat.cast_nonneg N.card)
  · have := (NNReal.coe_nonneg (a m 0)).trans (profile_le_max_bound 0)
    positivity

/-- Shows that the total valuation of the aggregated lower profile dominates the cardinality times the base valuation. -/
theorem card_mul_totalValuation_le_lower (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) := by
  have hC := (uniform_fourier_profiles_eq_transfers (N := N) hW ha hc hac hk hd).2
  simp only [Cone.totalValuation, digitWeightMass, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono ((integrable_digit_weight (is_small_bias_of_profile_slice hc i).1).const_mul _)
    (integrable_digit_weight (is_small_bias_of_profile_slice
      (lower_fourier_profile_bounded_decreasing hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)) i).1) fun μ ↦ ?_
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, hC]
  bound

end ShuktaAnalysis.FourierKernelPairing

namespace ShuktaAnalysis

namespace PrimeNodeReduction

theorem radialNorm_fourier_kernel_le_sum {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z s) ≤ ∑ v ∈ N, radialNorm (z v) := by
  simpa [radialNorm, ProjectiveDigit.fiber_zero_family] using
    ProjectiveDigit.dist_fiber_le_sum_dist N (z := z) (z' := fun _ ↦ 0) s

theorem sq_sub_two_mul_le_sq_of_sub_le {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (hCombinedProfileOrPowerBound : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  cases le_or_gt δ A' <;> nlinarith

theorem sq_le_sq_add_two_mul_of_le_add {B B' δ M : ℝ} (hB : 0 ≤ B) (hBudgetSlack : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

end PrimeNodeReduction

attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

namespace ScaleParamBounds

/-- Bounds the combined exceptional prime weight by one half under polynomial scale separation. -/
theorem exceptional_weight_sum_le_half {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith [one_le_pow₀ ht1 (n := 61)]
  have ht2 : 10000 ≤ t ^ 2 := by nlinarith
  have hΛ0 : 0 < Λ := (by positivity : 0 < t ^ 187).trans_le hΛ
  grw [hK1, hK1, show t ^ 2 + 1 ≤ 2 * t ^ 2 by linarith, ← hΛ]
  suffices 1 / 10 + (2 / t ^ 129 + 64 / t ^ 2) ≤ 1 / 2 by
    convert this using 1
    field_simp
    ring
  grw [← show (10000 : ℝ) ≤ t ^ 129 from ht2.trans (by bound), ← ht2]
  norm_num

/-- Collects nine elementary numerical bounds relating the scale parameter T, step size beta, and node count k. -/
theorem scale_param_budget_bounds {T β MatchesOrbitActivity e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hScaleLeBetaTSq : MatchesOrbitActivity ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ MatchesOrbitActivity * e ∧ MatchesOrbitActivity * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * MatchesOrbitActivity * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have hpos : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hp {m : ℕ} (hm : m ≤ c) : T ^ m ≤ β := (pow_le_pow_right₀ h1 hm).trans hβ
  have hb : 1 ≤ β := (one_le_pow₀ h1).trans hβ
  have hb0 : 0 ≤ β := by linarith
  refine ⟨by positivity, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, hp hc⟩
  · grw [hScaleLeBetaTSq, he, ← pow_le_pow_right₀ h1 (show 12 ≤ c by omega)]
    field_simp
    rfl
  · rw [div_eq_mul_inv]
    gcongr
    norm_num
  · push_cast
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * MatchesOrbitActivity * T ^ 4 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hScaleLeBetaTSq (show 0 ≤ T ^ 4 by positivity)
    have hT6 : 100 ≤ T ^ 6 := hT.trans (by bound)
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ T ^ 6 by positivity)]
  · rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hk) (by positivity)]
    have hT56 : 2 ≤ T ^ 56 := (show (2 : ℝ) ≤ T by linarith).trans (by bound)
    nlinarith [mul_le_mul_of_nonneg_left hT56 (show 0 ≤ β * T ^ 4 by positivity)]
  · exact (one_le_div (by positivity)).2 (hp (by omega))

end ScaleParamBounds

open Real in
theorem scaled_grid_endpoint_mono (g : IsScaledIntegral) {i i' : ℕ} (h : i ≤ i') :
    g.β * exp (i * g.η) ≤ g.β * exp (i' * g.η) := by
  have := g.base_scale_pos
  have := g.log_step_pos
  gcongr

theorem prefix_aggregate_of_mem_grid_interval {g} (s : StepBoxUnion g) {i} (hi : i < g.K) {μ} (hμ : μ ∈ g.encodedInput i) m :
    s.prefixAggregate m μ = if m < s.f i then s.φ i else 0 := by
  unfold StepBoxUnion.prefixAggregate
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hji
    have hd : Disjoint (g.encodedInput j) (g.encodedInput i) := by
      simpa [IsScaledIntegral.encodedInput, Nat.succ_eq_succ, Nat.cast_succ] using
        (show Monotone _ from fun _ _ ↦ scaled_grid_endpoint_mono g).pairwise_disjoint_on_Ioc_succ hji
    have hn : μ ∉ g.encodedInput j := fun hj ↦ Set.disjoint_left.1 hd hj hμ
    simp [Set.indicator_of_notMem hn]

theorem prefix_aggregate_eq_zero_off_grid {g} (s : StepBoxUnion g) {μ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) m :
    s.prefixAggregate m μ = 0 := by
  unfold StepBoxUnion.prefixAggregate
  simp_all

theorem step_box_prefix_aggregate_le_one {g} (s : StepBoxUnion g) m (μ : ℝ) : s.prefixAggregate m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [prefix_aggregate_of_mem_grid_interval s hi hμ]
    split_ifs <;> simp [s.step_weight_le_one]
  · push Not at h
    simp [prefix_aggregate_eq_zero_off_grid s h]

open Finset in
/-- A depth bound on the step box makes its prefix aggregate a bounded decreasing digit profile. -/
theorem step_box_prefix_aggregate_bounded_decreasing {g} (s : StepBoxUnion g) {n} (hf : ∀ i, s.f i ≤ n) : IsBoundedDecreasingDigitProfile n s.prefixAggregate := by
  refine ⟨fun m ↦ ?_, ⟨1, step_box_prefix_aggregate_le_one s⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · refine measurable_sum _ fun i _ ↦ ?_
    split_ifs <;> fun_prop (disch := exact measurableSet_Ioc)
  · unfold StepBoxUnion.prefixAggregate
    bound
  · funext μ
    simp [StepBoxUnion.prefixAggregate, fun i ↦ not_lt_of_ge ((hf i).trans hm)]

theorem prefix_aggregate_on_scaled_grid {g : IsScaledIntegral} (s : StepBoxUnion g) : g.IsLogGridStepProfile s.prefixAggregate := by
  refine ⟨fun m i hi μ hμ μ' hμ' ↦ ?_, fun m μ hμ ↦ prefix_aggregate_eq_zero_off_grid s hμ m⟩
  rw [prefix_aggregate_of_mem_grid_interval s hi hμ, prefix_aggregate_of_mem_grid_interval s hi hμ']

theorem prefix_indicator_mono_depth {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

theorem prefix_indicator_succ_le {m a b} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

end ShuktaAnalysis
end
end
end
