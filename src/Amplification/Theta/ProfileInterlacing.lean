module

public import Amplification.Windows.InterpolationScales
public import PrimeEstimate.QuarticSmoothing
public import Mathlib
public import Shukta.AnalyticPrerequisites
import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Projective.SectionSplitting
public import DigitFiltration.Probability.PartitionComplements
public import Ultraproduct.EquivariantExtensions
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Replication.RescaledBlocks
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Equivariance.PrimePowerActions
import DigitFiltration.Windows.SmallBiasCones
import DigitFiltration.Profiles.CombinationCores
import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Windows.AnalyticSetup
public import Mathlib.Analysis.Complex.ExponentialBounds
import Filtration.Valued.StepComparisons
import Filtration.Valued.ConvolutionMetric
public import ShuktaDegree.AdelicConstruction
public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.LatticeDegrees
import DigitFiltration.Projective.IndexedConvolution
public import Filtration.Valued.OppositePairings
public import PrimeEstimate.TiledWindowSums

/-! Constructs bounded interlaced digit profiles and estimates projective node scores using fixed points and Frobenius factorization. -/

@[expose] public section
noncomputable section
namespace ShuktaAnalysis

namespace ShiftDigitProfiles
open MeasureTheory ShiftedProfileRecurrence ShuktaAnalysis.PointwiseShiftProfile
open scoped NNReal

/-- Caps the nonnegative ratio to the short scale at one. -/
def shortScaleRatio (t μ : ℝ) : ℝ := cappedScaleRatio t μ

/-- Takes the positive part of the input and divides it by the long scale. -/
def longScaleRatio (lam μ : ℝ) : ℝ := positiveScaleRatio lam μ

/-- Evaluates a nonnegative digit profile at a fixed scale and regards the resulting sequence as real-valued. -/
def realProfileSlice (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def integerStep (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.p e al longScaleRatio ω n) t lam e om

/-- Lifts the lower pointwise shift to a nonnegative digit profile. -/
def lowerShiftDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.q e al longScaleRatio ω n) t lam e om

/-- Lifts the upper pointwise shift envelope to a nonnegative digit profile. -/
def upperEnvelopeDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.upperShiftEnvelope e al longScaleRatio ω n) t lam e om

/-- Lifts the lower pointwise shift envelope to a nonnegative digit profile. -/
def lowerEnvelopeDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω => ShiftedProfileRecurrence.lowerShiftEnvelope e al longScaleRatio ω n) t lam e om

/-- Takes the positive part of the upper interlaced value minus one half below the digit depth. -/
def upperInterlacedDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.upperInterlacedProfile e al longScaleRatio ω n i - 1 / 2 else 0) t lam e om

/-- Takes the positive part of the lower interlaced value minus one half below the digit depth. -/
def lowerInterlacedDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.lowerInterlacedProfile e al longScaleRatio ω n i - 1 / 2 else 0) t lam e om

/-- Lifts the upper raw shifted profile and truncates it after the digit depth. -/
def upperRawDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i ≤ n then ShiftedProfileRecurrence.a' e al longScaleRatio ω n i else 0) t lam e om

/-- Extends the lower raw shifted profile by zero at and beyond the digit depth. -/
def lowerRawDigitProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  integerStep (fun e al longScaleRatio ω i => if i < n then ShiftedProfileRecurrence.c' e al longScaleRatio ω n i else 0) t lam e om

/-- Bundles positive scales, error bounds, a sufficient digit depth, and the bounds on the profile and its consecutive differences. -/
structure HasShiftProfileConditions (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  interval_scale_pos : 0 < t
  k_pos : 1 ≤ k
  long_scale_eq_count_mul_short : lam = k * t
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / 4
  depth_ge_cutoff_add_error_margin : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  prefixAggregate : IsBoundedDecreasingDigitProfile i₀ om
  profile_height_le_scale : ∀ i μ, (om i μ : ℝ) ≤ S
  profile_le_succ_add_increment : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (adjacentProfileIncrement t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_shift_profile_parameters (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (Measurable fun μ => shortScaleRatio t μ) ∧ (Measurable fun μ => longScaleRatio lam μ) ∧
      ∀ i, Measurable fun μ => realProfileSlice om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.prefixAggregate.1 i).coe_nnreal_real⟩

private lemma long_scale_pos (h : HasShiftProfileConditions t lam e S k i₀ n om) : 0 < lam := by
  rw [h.long_scale_eq_count_mul_short]; exact mul_pos (Nat.cast_pos.2 h.k_pos) h.interval_scale_pos

private lemma adjacent_profile_increment_le_one (h : HasShiftProfileConditions t lam e S k i₀ n om) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  have := div_nonneg (le_max_right μ 0) (long_scale_pos h).le
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  linarith [min_le_left 1 (max μ 0 / t)]

/-- At each positive scale, the digit profile conditions give the recurrence's pointwise hypotheses. -/
theorem pointwise_shift_conditions_of_profile (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    ShiftedProfileRecurrence.NumberFieldLFunctionSuite e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ :=
  ⟨h.entropy_drop_pos, h.error_le_scale_bound, le_min zero_le_one (div_nonneg (le_max_right _ _) h.interval_scale_pos.le),
    min_le_left _ _, div_pos (lt_max_of_lt_left hμ) (long_scale_pos h), fun i => (om i μ).2,
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ),
    fun i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi],
    fun i => h.profile_le_succ_add_increment i μ, h.depth_ge_cutoff_add_error_margin⟩

private lemma bounded_decreasing_integer_step {g : ℝ → ℕ → ℝ} (N : ℕ) (h : HasShiftProfileConditions t lam e S k i₀ n om)
    (hm : (Measurable fun μ => shortScaleRatio t μ) → (Measurable fun μ => longScaleRatio lam μ) →
      (∀ i, Measurable fun μ => realProfileSlice om μ i) → ∀ i, Measurable fun μ => g μ i)
    (hB : ∀ {μ}, NumberFieldLFunctionSuite e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, g μ i ≤ S + 1 + n)
    (hmono : ∀ {μ}, NumberFieldLFunctionSuite e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ i, g μ (i + 1) ≤ max (g μ i) 0)
    (hz : ∀ {μ}, NumberFieldLFunctionSuite e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ {i}, N ≤ i → g μ i = 0) :
    IsBoundedDecreasingDigitProfile N fun i μ => if 0 < μ then (g μ i).toNNReal else 0 := by
  obtain ⟨hA, hP, hW⟩ := measurable_shift_profile_parameters h
  refine ⟨fun i => Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm hA hP hW i).real_toNNReal
    measurable_const, ⟨(S + 1 + n).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => funext fun μ => ?_⟩ <;>
    dsimp only <;> split_ifs with hμ
  · exact Real.toNNReal_le_toNNReal (hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i)
  · exact bot_le
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
    exact max_le (hmono (pointwise_shift_conditions_of_profile h hμ) i) (le_max_right _ _)
  · exact le_rfl
  · simp [hz (pointwise_shift_conditions_of_profile h hμ) hi]
  · rfl

private lemma coe_integer_step_le_of_bound {f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ} (h : HasShiftProfileConditions t lam e S k i₀ n om) {i : ℕ} {μ : ℝ}
    (hB : NumberFieldLFunctionSuite e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, f e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i ≤ S + 1 + n) :
    (integerStep f t lam e om i μ : ℝ) ≤ S + n + 2 := by
  have : 0 ≤ S := (om 0 μ).2.trans (h.profile_height_le_scale 0 μ)
  unfold integerStep
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (by linarith [hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i]) (by positivity)
  · exact NNReal.coe_zero.trans_le (by positivity)

/-- At positive scales the lifted digit profiles agree with their pointwise recurrence values over the corresponding index ranges. -/
theorem coe_shift_digit_profiles_eq_pointwise (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.p e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
    (lowerShiftDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.q e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
    (i < n → (upperEnvelopeDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.upperShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
      (lowerEnvelopeDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.lowerShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i ∧
      (upperInterlacedDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.upperInterlacedProfile e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i - 1 / 2 ∧
      (lowerInterlacedDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.lowerInterlacedProfile e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i - 1 / 2 ∧
      (lowerRawDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.c' e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i) ∧
    (i ≤ n → (upperRawDigitProfile t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.a' e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i) := by
  have H := pointwise_shift_conditions_of_profile h hμ
  obtain ⟨h1, h4, -, -⟩ := shift_bounds_interlace H i
  have := H.weight_profile_nonneg i
  simp only [pS, lowerShiftDigitProfile, upperEnvelopeDigitProfile, lowerEnvelopeDigitProfile, upperInterlacedDigitProfile,
    lowerInterlacedDigitProfile, lowerRawDigitProfile, upperRawDigitProfile, integerStep, if_pos hμ, Real.coe_toNNReal']
  refine ⟨max_eq_left (by linarith), max_eq_left h1, fun hi => ?_, fun hi => ?_⟩ <;> simp only [if_pos hi]
  · obtain ⟨hX, hY, -, -⟩ := interlaced_profiles_order H i hi
    obtain ⟨h2, h3⟩ := interlaced_sub_error_eq_envelopes H i hi
    refine ⟨max_eq_left (h2 ▸ le_max_right _ _), max_eq_left (h3 ▸ le_max_right _ _), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by unfold c'; linarith)⟩
  · exact max_eq_left (by unfold a'; linarith)

/-- The upper and lower shifts and their envelopes are bounded decreasing profiles at the given digit depth. -/
theorem shift_envelopes_bounded_decreasing (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (pS t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerShiftDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (upperEnvelopeDigitProfile t lam e om n) ∧
      IsBoundedDecreasingDigitProfile n (lowerEnvelopeDigitProfile t lam e om n) :=
  ⟨bounded_decreasing_integer_step n h measurable_upper_shift
      (fun H hS i => (shift_bounds_interlace H i).2.2.1.trans (depth_le_weight_budget_sum H hS))
      (fun H i => le_max_of_le_left (upper_shift_succ_le H i)) upper_shift_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_lower_shift
      (fun H hS i => ((shift_bounds_interlace H i).2.1.trans (shift_bounds_interlace H i).2.2.1).trans (depth_le_weight_budget_sum H hS))
      (fun H i => le_max_of_le_left (lower_shift_succ_comparison H i)) lower_shift_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_upper_shift_envelope upper_envelope_le_budget upper_envelope_succ_comparison
      upper_envelope_zero_at_depth,
    bounded_decreasing_integer_step n h measurable_lower_shift_envelope lower_envelope_le_budget lower_envelope_succ_le_max_zero
      lower_envelope_zero_at_depth⟩

/-- The raw and interlaced digit profiles are bounded and decreasing with the specified tail cutoffs. -/
theorem interlaced_digit_profiles_bounded (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (upperInterlacedDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerInterlacedDigitProfile t lam e om n) ∧ IsBoundedDecreasingDigitProfile n (lowerRawDigitProfile t lam e om n) ∧
      IsBoundedDecreasingDigitProfile (n + 1) (upperRawDigitProfile t lam e om n) :=
  ⟨bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) ((measurable_upper_interlaced_profile hA hP hW i).sub_const _)
      measurable_const) truncated_upper_interlaced_le_budget truncated_upper_interlaced_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) ((measurable_lower_interlaced_profile hA hP hW i).sub_const _)
      measurable_const) truncated_lower_interlaced_le_budget truncated_lower_interlaced_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step n h (fun hA hP hW i => Measurable.ite (.const _) (measurable_lower_raw_profile hA hP hW i) measurable_const)
      truncated_lower_raw_le_budget truncated_lower_raw_succ_le fun _ _ hi => if_neg (by omega),
    bounded_decreasing_integer_step (n + 1) h (fun hA hP hW i => Measurable.ite (.const _) (measurable_upper_raw_profile hA hP hW i) measurable_const)
      truncated_upper_raw_le_budget truncated_upper_raw_succ_le fun _ _ hi => if_neg (by omega)⟩

theorem shift_averages_bounded_decreasing (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om) ∧ IsBoundedDecreasingDigitProfile n (ShuktaAnalysis.forwardAverageProfile e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_shift_profile_parameters h
  have he := h.entropy_drop_pos
  have hn : i₀ + 3 ≤ n := cutoff_le_total_depth (pointwise_shift_conditions_of_profile h one_pos)
  have hanti : ∀ μ, Antitone (realProfileSlice om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → realProfileSlice om μ i = 0 := fun μ i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi]
  have hS : ∀ μ i, realProfileSlice om μ i ≤ S := fun μ i => h.profile_height_le_scale i μ
  refine ⟨⟨fun i => (measurable_backward_shift_average hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (backward_average_le_weight_bound_add_one _ (adjacent_profile_increment_le_one h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (backward_average_succ_le _ (hanti μ) i)
  · funext μ
    simp only [ShuktaAnalysis.backwardAverageProfile, Pi.zero_apply]
    rw [backward_average_zero_at_depth (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold ShuktaAnalysis.forwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (forward_average_le_weight_bound_add_one he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (forward_average_succ_le (hanti μ) i)
  · funext μ
    simp only [ShuktaAnalysis.forwardAverageProfile, Pi.zero_apply]
    rw [forward_average_zero_at_depth (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem coe_shift_averages_eq_pointwise (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ : ℝ) = ShiftedProfileRecurrence.backwardShiftAverage e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i ∧
      (ShuktaAnalysis.forwardAverageProfile e om i μ : ℝ) = ShiftedProfileRecurrence.forwardShiftAverage e (realProfileSlice om μ) i :=
  ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

/-- The upper and lower shifts, clipped averages, and interlaced profiles all satisfy the common height budget. -/
theorem shift_digit_profiles_le_budget (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerShiftDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerEnvelopeDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperInterlacedDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerInterlacedDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (upperRawDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (lowerRawDigitProfile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (ShuktaAnalysis.forwardAverageProfile e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, realProfileSlice om μ i ≤ S := (h.profile_height_le_scale · μ)
  have hw0 : 0 ≤ realProfileSlice om μ 0 := (om 0 μ).2
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨coe_integer_step_le_of_bound h fun H hS i => (shift_bounds_interlace H i).2.2.1.trans (depth_le_weight_budget_sum H hS),
    coe_integer_step_le_of_bound h fun H hS i => ((shift_bounds_interlace H i).2.1.trans (shift_bounds_interlace H i).2.2.1).trans
      (depth_le_weight_budget_sum H hS),
    coe_integer_step_le_of_bound h upper_envelope_le_budget, coe_integer_step_le_of_bound h lower_envelope_le_budget,
    coe_integer_step_le_of_bound h truncated_upper_interlaced_le_budget, coe_integer_step_le_of_bound h truncated_lower_interlaced_le_budget,
    coe_integer_step_le_of_bound h truncated_upper_raw_le_budget, coe_integer_step_le_of_bound h truncated_lower_raw_le_budget,
    (coe_shift_averages_eq_pointwise t lam e om i μ).1.trans_le
      ((backward_average_le_weight_bound_add_one _ (adjacent_profile_increment_le_one h μ) h.entropy_drop_pos hS hw0 i).trans (by linarith)),
    (coe_shift_averages_eq_pointwise t lam e om i μ).2.trans_le
      ((forward_average_le_weight_bound_add_one h.entropy_drop_pos hS hw0 i).trans (by linarith))⟩

end ShiftDigitProfiles

namespace ShiftProfilePairing
open MeasureTheory Shukta Shukta.DigitFiltrations
open scoped NNReal

/-- Requires a real function to be measurable and uniformly bounded in absolute value. -/
def IsBoundedMeasurableReal (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem IsBoundedMeasurableReal.add (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem IsBoundedMeasurableReal.subtractProfiles (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem IsBoundedMeasurableReal.mul (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) : IsBoundedMeasurableReal (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.mul hg, C * D, fun μ => (abs_mul _ _).trans_le (mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ)))⟩

theorem IsBoundedMeasurableReal.const_mul_of_profile_bound (hf : IsBoundedMeasurableReal f) (c : ℝ) : IsBoundedMeasurableReal (fun μ => c * f μ) :=
  IsBoundedMeasurableReal.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem IsBoundedMeasurableReal.joinVal {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurableReal (F i)) :
    IsBoundedMeasurableReal (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsBoundedMeasurableReal.integrable_of_moment_or_weight {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) : Integrable f (logDigitMeasure p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem bounded_measurable_restrict_digit {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, γ μ ≤ B) :
    IsBoundedMeasurableReal (fun μ => (ShuktaAnalysis.restrictToDigitInterval p γ μ : ℝ)) := by
  refine ⟨measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo), B, fun μ => ?_⟩
  by_cases h : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, h, hB]

theorem integral_add_eq_integral_digit_add {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) :
    (∫ μ, f μ ∂logDigitMeasure p) + ∫ μ, g μ ∂logDigitMeasure p = ∫ μ, f μ + g μ ∂logDigitMeasure p :=
  (integral_add hf.integrable_of_moment_or_weight hg.integrable_of_moment_or_weight).symm

theorem integral_sub_eq_integral_digit_sub {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurableReal f) (hg : IsBoundedMeasurableReal g) :
    (∫ μ, f μ ∂logDigitMeasure p) - ∫ μ, g μ ∂logDigitMeasure p = ∫ μ, f μ - g μ ∂logDigitMeasure p :=
  (integral_sub hf.integrable_of_moment_or_weight hg.integrable_of_moment_or_weight).symm

theorem integrable_mul_of_flat_rep (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂logDigitMeasure p = ∫ μ, c * f μ ∂logDigitMeasure p :=
  (integral_const_mul c f).symm

theorem sum_integral_eq_digit_integral_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurableReal (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂logDigitMeasure p = ∫ μ, ∑ i ∈ s, F i μ ∂logDigitMeasure p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable_of_moment_or_weight).symm

end ShiftProfilePairing

namespace ProjectiveNodeScores
open Polynomial Shukta Shukta.DigitFiltrations

section Field
variable {k : Type} [Field k]

/-- A coprime polynomial pair fixes a point when its fiber polynomial vanishes identically or has nonzero projective order there. -/
theorem projective_fixed_of_fiber_order {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (statusFlagWeight : fiberEquationPolynomial v f g = 0 ∨ projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) ≠ 0) : evalProjectivePolynomialPair f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (polynomialPairNatDegree f g) = 0 := by
      rcases statusFlagWeight with statusFlagWeight | statusFlagWeight
      · simp only [UniformWeightBounds.line_form_infty] at statusFlagWeight
        simp [statusFlagWeight]
      · simp only [UniformWeightBounds.line_form_infty, UniformWeightBounds.projective_order_infty] at statusFlagWeight
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [evalProjectivePolynomialPair, projectiveRatio, hf]
  | coe v =>
    have hScaleIdentity : g.eval v - v * f.eval v = 0 := by
      rcases statusFlagWeight with statusFlagWeight | statusFlagWeight
      · simp only [UniformWeightBounds.line_form_coe] at statusFlagWeight
        simpa using congrArg (Polynomial.eval v) statusFlagWeight
      · simp only [UniformWeightBounds.line_form_coe, UniformWeightBounds.projective_order_coe] at statusFlagWeight
        simpa [IsRoot] using (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero statusFlagWeight)).2
    have hf : f.eval v ≠ 0 := by
      intro hNonnegOrNonzero
      obtain ⟨u, w, huw⟩ := h
      simpa [hNonnegOrNonzero, show g.eval v = 0 by simpa [hNonnegOrNonzero] using hScaleIdentity] using congrArg (Polynomial.eval v) huw
    show projectiveRatio _ _ = _
    rw [projectiveRatio, if_neg hf, sub_eq_zero.mp hScaleIdentity, mul_div_assoc, div_self hf, mul_one]

theorem node_pairing_eq_neg_of_moved_point {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (statusFlagWeight : evalProjectivePolynomialPair f g v ≠ v) : valuation_node_pairing_bound a v v f g = -(a : ℤ) := by
  rw [UniformWeightBounds.node_score_eq_min_of_ne_zero a v v fun h0 => statusFlagWeight (projective_fixed_of_fiber_order h (.inl h0)),
    not_not.1 fun h1 => statusFlagWeight (projective_fixed_of_fiber_order h (.inr h1))]
  omega

open Classical in
/-- The diagonal node score is bounded by fixed-point weights minus moving-point weights and twice the polynomial pair degree. -/
theorem diagonal_score_le_signed_fixed_weights (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    projectiveDiagonalNodeScore a N f g ≤ ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, (a v : ℤ) - ∑ v ∈ N with evalProjectivePolynomialPair f g v ≠ v, (a v : ℤ) -
      2 * polynomialPairNatDegree f g := by
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => evalProjectivePolynomialPair f g v = v)]
  have h1 : ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, valuation_node_pairing_bound (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with evalProjectivePolynomialPair f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => UniformWeightBounds.node_score_le_weight _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ evalProjectivePolynomialPair f g v = v, valuation_node_pairing_bound (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ evalProjectivePolynomialPair f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v statusFlagWeight => node_pairing_eq_neg_of_moved_point h (a v) (Finset.mem_filter.mp statusFlagWeight).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
/-- A coprime projective polynomial pair other than the identity has at most its degree plus one fixed points. -/
theorem card_fixed_points_le_pair_degree_add_one (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => evalProjectivePolynomialPair f g v = v).card ≤ polynomialPairNatDegree f g + 1 := by
  set D := polynomialPairNatDegree f g
  set q := g - f * X with hq
  have hq0 : q ≠ 0 := sub_ne_zero.mpr hX
  have := UniformWeightBounds.natDegree_left_le_pair_degree f g
  have := UniformWeightBounds.natDegree_right_le_pair_degree f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := fun M hM => by
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have hle : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  refine (Finset.card_eq_sum_ones _).trans_le ((Finset.sum_le_sum fun v hv => ?_).trans (UniformWeightBounds.sum_projective_order_le hq0 hle _))
  have hfix := (Finset.mem_filter.mp hv).2
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff D = 0 := by
      by_contra hf
      have hl : evalProjectivePolynomialPair f g OnePoint.infty = projectiveRatio (f.coeff D) (g.coeff D) := rfl
      rw [hl, projectiveRatio, if_neg hf] at hfix
      exact OnePoint.coe_ne_infty _ hfix
    have : q.natDegree ≤ D := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro M hM
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with hc | hc
      · rw [hcoeff M (by omega), ← hc, hf, neg_zero]
      · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
    rw [UniformWeightBounds.projective_order_infty]
    omega
  | coe v =>
    have hl : evalProjectivePolynomialPair f g (v : OnePoint k) = projectiveRatio (f.eval v) (g.eval v) := rfl
    have hf : f.eval v ≠ 0 := fun h0 => by
      rw [hl, projectiveRatio, if_pos h0] at hfix
      exact OnePoint.coe_ne_infty _ hfix.symm
    rw [hl, projectiveRatio, if_neg hf, OnePoint.coe_eq_coe] at hfix
    have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
    rw [UniformWeightBounds.projective_order_coe]
    exact (rootMultiplicity_pos hq0).2 (by simp [hq, IsRoot, hg, mul_comm])

theorem fiber_identity_ne_of_pair_degree_zero {f g : k[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g = 0) : g ≠ f * X := by
  rintro rfl
  have := UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (n := 1) (by rwa [pow_one])
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_frobenius_pow_eq_expand (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

/-- A positive-degree coprime pair factors as common Frobenius powers of a coprime pair with nonzero Wronskian, preserving evaluation and scaling vanishing orders. -/
theorem exists_frobenius_root_pair {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ polynomialPairNatDegree f₀ g₀ ∧ polynomialPairNatDegree f g = p ^ r * polynomialPairNatDegree f₀ g₀ ∧ evalProjectivePolynomialPair f g = evalProjectivePolynomialPair f₀ g₀ ∧
      ∀ v, projectiveVanishingOrder v (polynomialPairNatDegree f g) (fiberEquationPolynomial v f g) = p ^ r * projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := UniformWeightBounds.exists_separable_frobenius_root h hD
  have := UniformWeightBounds.wronskian_natDegree_add_two_le hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, by omega, UniformWeightBounds.pair_degree_pow _ _ _, ?_, UniformWeightBounds.line_order_frobenius_pow h₀ (by omega) r⟩
  rw [polynomial_frobenius_pow_eq_expand, polynomial_frobenius_pow_eq_expand, ScoreAsymptotics.pair_map_expand_prime_pow]

/-- For a coprime pair with nonzero Wronskian, the score of its Frobenius powers is bounded by the node count minus two times the power. -/
theorem score_frobenius_pow_le_card_sub_two (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have := UniformWeightBounds.wronskian_natDegree_add_two_le hW
  have hD : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [UniformWeightBounds.pair_degree_pow]; exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos r) (by omega)).ne'
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ N) => show valuation_node_pairing_bound (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      (p : ℤ) ^ r * (projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) : ℤ) by
    simp only [id]
    rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl),
      UniformWeightBounds.line_order_frobenius_pow h (by omega) r v, min_le_iff]
    push_cast
    omega
  have := Nat.cast_le (α := ℤ) |>.2 (UniformWeightBounds.sum_line_orders_le_of_wronskian_ne hW N)
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [← Finset.mul_sum] at hsum
  rw [UniformWeightBounds.pair_degree_pow]
  push_cast at hsum this ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

/-- The score of a Frobenius-powered polynomial pair is bounded by the total node weight less twice the scaled pair degree. -/
theorem score_frobenius_pow_le_weight_sum (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * polynomialPairNatDegree f₀ g₀ := by
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [UniformWeightBounds.pair_degree_pow]
  push_cast
  linarith [Finset.sum_le_sum fun v (_ : v ∈ N) => UniformWeightBounds.node_score_le_weight (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)]

/-- For a degree-one coprime pair, the score of its Frobenius powers is bounded by a sum of reflected weights with a degree penalty. -/
theorem score_frobenius_pow_le_of_degree_one (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : polynomialPairNatDegree f₀ g₀ = 1) :
    projectiveDiagonalNodeScore a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hW : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [UniformWeightBounds.pair_degree_pow, h1, mul_one]
  have hD : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [hW]; exact (pow_pos (Fact.out : p.Prime).pos r).ne'
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [hW]
  push_cast
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => ?_) _
  have ho := UniformWeightBounds.line_order_le_pair_degree h.pow hD v
  rw [hW] at ho
  zify at ho
  simp only [id]
  rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl), hW]
  exact min_le_min le_rfl (by linarith)

end Frobenius

end ProjectiveNodeScores
namespace ProjectiveNodeScores
open Polynomial Filter Topology Shukta Shukta.DigitFiltrations
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

/-- Sums the reflected node weights and subtracts the degree penalty of two. -/
def diagonalLimitScore (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem one_X_pair_degree_eq_one : polynomialPairNatDegree (1 : (ZMod p)[X]) X = 1 := by
  simp [polynomialPairNatDegree]

theorem identity_fiber_vanishing_order_eq_one (v : OnePoint (ZMod p)) : projectiveVanishingOrder v 1 (fiberEquationPolynomial v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

/-- The score of the Frobenius power of the identity pair is the sum of reflected weights less twice the Frobenius scale. -/
theorem identity_frobenius_score_eq_sum_min (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    projectiveDiagonalNodeScore a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hW : polynomialPairNatDegree ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [UniformWeightBounds.pair_degree_pow, one_X_pair_degree_eq_one, mul_one]
  have hl : ∀ v, fiberEquationPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := fun v h0 =>
    pow_ne_zero e (Fact.out : p.Prime).ne_zero (hW ▸ UniformWeightBounds.pair_degree_zero_of_line_form_zero hc.pow h0)
  have hO : ∀ v : OnePoint (ZMod p),
      projectiveVanishingOrder v (p ^ e) (fiberEquationPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := UniformWeightBounds.line_order_frobenius_pow hc (by simp [one_X_pair_degree_eq_one]) e v
    rwa [hW, one_X_pair_degree_eq_one, identity_fiber_vanishing_order_eq_one, mul_one] at h
  simp only [projectiveDiagonalNodeScore, nodePairingScore, id]
  rw [Finset.sum_congr rfl fun v _ => UniformWeightBounds.node_score_eq_min_of_ne_zero (a v) v v (hl v), hW]
  simp only [hO]
  push_cast
  ring

theorem min_reflected_eq_twice_min_sub (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

/-- Normalized diagonal scores of the expanded identity pair converge to the diagonal limit score. -/
theorem tendsto_normalized_identity_score :
    Tendsto (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (diagonalLimitScore N ω)) := by
  have hFunctionEquality : (fun e => (projectiveDiagonalNodeScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := ScoreAsymptotics.prime_pow_real_pos e
    rw [map_one, expand_X, ← one_pow (p ^ e), identity_frobenius_score_eq_sum_min]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [hFunctionEquality]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (ScoreAsymptotics.tendsto_normalized_wt ω v).min (tendsto_const_nhds.sub (ScoreAsymptotics.tendsto_normalized_wt ω v))).sub_const 2
  simpa only [diagonalLimitScore, min_reflected_eq_twice_min_sub] using h

theorem positive_diagonal_score_le_limit_score : max (diagonalLimitScore N ω) 0 ≤ limitScore N ω := by
  refine max_le ?_ (NNReal.coe_nonneg _)
  by_cases h : 0 < diagonalLimitScore N ω
  · exact (limit_of_positive_expanded_score N ω isCoprime_one_left h (tendsto_normalized_identity_score N ω)).1.ge
  · exact (not_lt.1 h).trans (NNReal.coe_nonneg _)

open Classical in
/-- A positive limit score forces at least half of the total weight onto fixed points of the limit point map. -/
theorem total_weight_le_twice_limit_fixed (h : 0 < limitScore N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with limitPointMap N ω v = v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hlim, hE⟩ := maximizer_limit_spec N ω F G hFG
  have := Finset.sum_filter_add_sum_filter_not N (fun v => limitPointMap N ω v = v) fun v => (ω v : ℝ)
  have : (limitScore N ω : ℝ) ≤ ∑ v ∈ N with limitPointMap N ω v = v, (ω v : ℝ) - ∑ v ∈ N with limitPointMap N ω v ≠ v, (ω v : ℝ) := by
    refine le_of_tendsto_of_tendsto hlim ((tendsto_finsetSum _ fun v _ => ScoreAsymptotics.tendsto_normalized_wt ω v).sub
      (tendsto_finsetSum _ fun v _ => ScoreAsymptotics.tendsto_normalized_wt ω v)) ?_
    filter_upwards [hE h] with e he
    have := diagonal_score_le_signed_fixed_weights (wt p ω e) N (hFG e).1
    rw [he] at this
    have := (Int.cast_le (R := ℝ)).2 this
    push_cast at this
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
    gcongr
    linarith [(by positivity : (0 : ℝ) ≤ 2 * polynomialPairNatDegree (F e) (G e))]
  have : (0 : ℝ) < limitScore N ω := h
  linarith

open Classical in
/-- Extending weights by zero preserves the limit score and, when the score is positive, the limit point map. -/
theorem limit_score_and_map_extend_by_zero :
    limitScore Finset.univ (fun v => if v ∈ N then ω v else 0) = limitScore N ω ∧
      (0 < limitScore N ω → limitPointMap Finset.univ (fun v => if v ∈ N then ω v else 0) = limitPointMap N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with hω'
  have hS : ∀ e (f g : (ZMod p)[X]), projectiveDiagonalNodeScore (wt p ω' e) Finset.univ f g = projectiveDiagonalNodeScore (wt p ω e) N f g := by
    intro e f g
    simp only [projectiveDiagonalNodeScore, nodePairingScore, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · exact Finset.sum_congr rfl fun v hv => by simp [hω', wt, hv]
    · intro v _ hv
      rw [show wt p ω' e v = 0 by simp [hω', wt, hv], valuation_node_pairing_bound]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hl, hv⟩ := maximizer_limit_spec N ω F G hFG
  obtain ⟨hl', hv'⟩ := maximizer_limit_spec Finset.univ ω' F G fun e => by
    simpa only [IsOptimalProjectivePolynomialPair, hS] using hFG e
  simp only [hS] at hl'
  have heq : limitScore Finset.univ ω' = limitScore N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, he'⟩ := ((hv h).and (hv' (by rwa [heq]))).exists
  exact he'.symm.trans he

open Classical in
/-- When the limit score exceeds the diagonal and cardinality thresholds, the total weight and score gap bound the number of fixed points. -/
theorem card_limit_fixed_le_of_score_gap (hSampleInhabitation : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (diagonalLimitScore N ω)) < limitScore N ω) :
    ((Finset.univ.filter fun v => limitPointMap N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hlim, hE⟩ := maximizer_limit_spec N ω F G hFG
  simp only [max_lt_iff] at hδ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨e, h1, h2, h3, h4⟩ := ((hlim.eventually (lt_mem_nhds hδ.1)).and ((hlim.eventually (lt_mem_nhds hδ.2.1)).and
    (((hlim.sub ((tendsto_const_nhds (x := diagonalLimitScore N ω)).add (ScoreAsymptotics.tendsto_const_div_prime_pow (p := p) (2 * N.card)))).eventually
      (lt_mem_nhds (sub_pos.2 (by simpa using hδ.2.2)))).and (hE (NNReal.coe_pos.1 (hx.trans hδ.1)))))).exists
  rw [← h4]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := ScoreAsymptotics.prime_pow_real_pos e
  rw [lt_div_iff₀ hq] at h1
  rw [div_lt_div_iff₀ hp0 hq] at h2
  rw [sub_pos, lt_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne'] at h3
  have hc := (hFG e).1
  have hW0 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := by positivity
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (div_le_iff₀' hq).1 (ScoreAsymptotics.normalized_weight_le ω e v)
  by_cases hD : polynomialPairNatDegree (F e) (G e) = 0
  · have := card_fixed_points_le_pair_degree_add_one Finset.univ hc (fiber_identity_ne_of_pair_degree_zero hc hD)
    rw [hD] at this
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast this)
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, -, -, hev, -⟩ := exists_frobenius_root_pair hc hD
  have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (wt p ω e) N (r := r) hc₀ hW)
  have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (wt p ω e) N r f₀ g₀)
  push_cast [← hf, ← hg] at c1 c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [hev]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    subst hX
    have hD1 : polynomialPairNatDegree f₀ (f₀ * X) = 1 := by
      simpa using UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (f := f₀) (n := 1) (by simpa using hc₀)
    push_cast [hD1] at c2
    have h1p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hre : r = e := by
      have a : (p : ℝ) ^ r < p ^ (e + 1) := by
        rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left hSampleInhabitation hq.le, mul_pos hx hq]
      have b : (p : ℝ) ^ e < p ^ (r + 1) := by
        rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right c1 hp0.le, mul_pos hpr hp0, Nat.cast_nonneg (α := ℝ) N.card]
      rw [pow_lt_pow_iff_right₀ h1p] at a b
      omega
    have h5 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_of_degree_one (wt p ω e) N r hc₀ hD1)
    push_cast [← hf, ← hg] at h5
    rw [hre] at h5
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤ (p : ℝ) ^ e * (2 * min (ω v : ℝ) 1 - ω v) + 2 := by
      intro v _
      have hu := (div_le_iff₀ hq).1 (ScoreAsymptotics.normalized_weight_le ω e v)
      have hl := ScoreAsymptotics.weight_sub_error_le_normalized_wt ω e v
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rcases le_total (ω v : ℝ) 1 with h | h
      · rw [min_eq_left h]; linarith [min_le_left (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v)]
      · rw [min_eq_right h]; linarith [min_le_right (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v)]
    have := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
    unfold diagonalLimitScore at h3
    linarith
  · refine (Nat.cast_le.2 (card_fixed_points_le_pair_degree_add_one Finset.univ hc₀ hX)).trans ?_
    push_cast
    gcongr
    rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hpr
    have hB : x * (p : ℝ) ^ e ≤ N.card * (p : ℝ) ^ r := by linarith
    linarith [mul_le_mul_of_nonneg_right hB hW0, mul_le_mul_of_nonneg_left (add_le_add c2 hsum) hx.le,
      mul_pos hx (mul_pos hx hq), mul_lt_mul_of_pos_left h1 hx]

/-- With at least three nodes and total uniform weight at most two, the uniform limit score is bounded by node count divided by the prime. -/
theorem uniform_limit_score_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (uniformLimitScore N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1p : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine UniformWeightBounds.uniform_limit_le_of_score_bound N w (c := 0) fun e f g hc => ?_
  have hq : (0 : ℝ) < (p : ℝ) ^ e := ScoreAsymptotics.prime_pow_real_pos e
  have hl := UniformWeightBounds.uniform_weight_le_prime_pow_mul p w e
  have hm : 0 ≤ (N.card : ℝ) / p * (p : ℝ) ^ e := by positivity
  rw [add_zero]
  by_cases hD : polynomialPairNatDegree f g = 0
  · have h0 := (Int.cast_le (R := ℝ)).2 (UniformWeightBounds.uniform_score_le_of_degree_zero (UniformWeightBounds.realizeFiltration p w e) N hc hD)
    push_cast at h0
    exact h0.trans ((mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans hm)
  obtain ⟨r, f₀, g₀, rfl, rfl, hc₀, hW, hD0, -, -, -⟩ := exists_frobenius_root_pair hc hD
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with h | h
  · have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (fun _ => UniformWeightBounds.realizeFiltration p w e) N r f₀ g₀)
    push_cast [Finset.sum_const, nsmul_eq_mul] at c2
    have : (1 : ℝ) ≤ polynomialPairNatDegree f₀ g₀ := by exact_mod_cast hD0
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N.card), mul_le_mul_of_nonneg_left hw hq.le,
      mul_le_mul_of_nonneg_left this hpr.le, pow_le_pow_right₀ h1p h]
  · have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (fun _ => UniformWeightBounds.realizeFiltration p w e) N (r := r) hc₀ hW)
    push_cast at c1
    have : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by rw [← pow_succ]; exact pow_le_pow_right₀ h1p h
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
    linarith [mul_le_mul_of_nonneg_right c1 hp0.le, mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) N.card), mul_pos hpr hp0]

open MeasureTheory

theorem log_digit_measure_univ_eq_ofReal_log : logDigitMeasure p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (Shukta.DigitFiltrations.DigitReplication.map_logDigitMeasure_log (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem is_finite_measure_log_digit_measure : IsFiniteMeasure (logDigitMeasure p) :=
  ⟨by rw [log_digit_measure_univ_eq_ofReal_log]; exact ENNReal.ofReal_lt_top⟩

theorem log_digit_measure_real_univ : (logDigitMeasure p).real Set.univ = Real.log p := by
  rw [Measure.real, log_digit_measure_univ_eq_ofReal_log, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end ProjectiveNodeScores

open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped NNReal
section
open CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] (I₀ : Finset RichIndex)

/-- A filtration approximates digit support to tolerance η when its distance to the corresponding stabilizer projection is at most η. -/
def IsDigitSupportApproximation (η : ℝ) (u : W.M.F) : Prop := dist u (projFixedOverVariable (restrictDigitCoordinates I₀) u) ≤ η

variable {I₀}

private theorem support_fixed_set_closed_convex : IsNonemptyClosedGeodesicConvex {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates I₀) y} :=
  IsBoxCone.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1 (fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).2

theorem is_support_approx_zero_of_fixed {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) : IsDigitSupportApproximation I₀ 0 u := by
  unfold IsDigitSupportApproximation projFixedOverVariable
  rw [proj_eq_self_of_mem_closed_convex support_fixed_set_closed_convex hu, dist_self]

theorem IsDigitSupportApproximation.box {η η' : ℝ} {u u' : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (hu' : IsDigitSupportApproximation I₀ η' u') :
    IsDigitSupportApproximation I₀ (η + η') (u ⊞₂ u') :=
  (dist_proj_le_dist_of_mem support_fixed_set_closed_convex _ ((fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1.box _
    (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u) _ (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u'))).trans
    ((MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add hu hu'))

theorem IsDigitSupportApproximation.mono {η η' : ℝ} {u : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (h : η ≤ η') : IsDigitSupportApproximation I₀ η' u :=
  le_trans hu h

variable {g : DigitRenamingGroup}

theorem partition_opposite_translated_support (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) := by
  have h := partition_and_support_complement_opposite (W := W) I₀
  have e : g • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = kernelPartitionFiltration W (restrictDigitCoordinates I₀) := by rw [smul_partitionFiltration g (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀), hg]
  unfold ValuedFiltration.IsOppositeFiltration at *
  rw [← e, ← smul_box_eq, h, digit_smul_zero]

theorem fixed_mem_translated_support_flat (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) :
    FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) u := by
  have h2 := pairing_smul_eq g u (digitSupportComplement W I₀)
  rw [hu g hg] at h2
  unfold MetricCone.FlatLocus
  rw [h2]
  exact (is_split_along_iff_flat_locus (partition_and_support_complement_opposite I₀)).1
    (hu.fixed_off_of_depends_on (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I₀)).pairwise_split

/-- For a fixed filtration, adjoing a scaled translated support complement gives the group translate of the corresponding unshifted box sum. -/
theorem box_support_complement_action_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • digitSupportComplement W I₀) = g • (u ⊞₂ θ • digitSupportComplement W I₀) := by
  rw [smul_box_eq, hu g hg, smul_comm g θ (digitSupportComplement W I₀)]

/-- Half of the partition filtration cancels the matching half of the translated support complement when the input filtration is fixed by the support stabilizer. -/
theorem half_partition_box_cancel_support (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ⊞₂ (1 / 2 + e) • (g • digitSupportComplement W I₀) = u ⊞₂ e • (g • digitSupportComplement W I₀) := by
  have h : kernelPartitionFiltration W (restrictDigitCoordinates I₀) ⊞₂ g • digitSupportComplement W I₀ = 0 := partition_opposite_translated_support hg
  have hpu := fixed_mem_translated_support_flat hg hu
  have hF : MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) := fixed_mem_translated_support_flat hg (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀))
  have hx : MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) :=
    FlatLocus.box h hpu (hF.smul _)
  have h1 := (FlatLocus.box_smul_opposite_cancel h hpu 0 (1 / 2)).2
  rw [zero_add, MetricCone.zero_smul_cone_point, MetricCone.box_zero_right] at h1
  have h' : g • digitSupportComplement W I₀ ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates I₀) = 0 := by rw [MetricCone.cone_box_comm]; exact h
  have h2 := (FlatLocus.box_smul_opposite_cancel h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

private theorem scaled_translated_support_box_cancel (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) (θ : ℝ≥0) :
    θ • (g • digitSupportComplement W I₀) ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = 0 := by
  rw [← smul_box_distrib, cone_box_comm, partition_opposite_translated_support hg, MetricCone.smul_cone_origin]

private theorem fixed_mem_scaled_support_flat (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    FlatLocus (θ • (g • digitSupportComplement W I₀)) (θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) u := by
  show conePairing u _ + conePairing u _ = 0
  rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add]
  exact mul_eq_zero_of_right _ (fixed_mem_translated_support_flat hg hu).symm

/-- Adding the same scaled translated support complement preserves distances between filtrations fixed by the support stabilizer. -/
theorem dist_box_translated_support_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u u' : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u)
    (hu' : IsFixedOverVariable (restrictDigitCoordinates I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • digitSupportComplement W I₀)) (u' ⊞₂ θ • (g • digitSupportComplement W I₀)) = dist u u' :=
  FlatLocus.dist_box_le_sum_dist (scaled_translated_support_box_cancel hg θ) (fixed_mem_scaled_support_flat hg hu θ) (fixed_mem_scaled_support_flat hg hu' θ)

/-- Adding a scaled translated support complement commutes with midpoints of filtrations fixed by the support stabilizer. -/
theorem mid_box_translated_support_eq (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u u' : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u)
    (hu' : IsFixedOverVariable (restrictDigitCoordinates I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • digitSupportComplement W I₀) = mid (u ⊞₂ θ • (g • digitSupportComplement W I₀)) (u' ⊞₂ θ • (g • digitSupportComplement W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : IsFixedOverVariable (restrictDigitCoordinates I₀) (geodesicInterpolate u u' (1 / 2)) := support_fixed_set_closed_convex.convex u hu u' hu' _ ht
  unfold CompleteCAT0Space.mid
  apply eq_geodesic_interpolate_of_dist_le ht
  · rw [dist_box_translated_support_eq hg hu hm, dist_box_translated_support_eq hg hu hu', dist_left_geodesic_interpolate u u' ht]
  · rw [dist_box_translated_support_eq hg hm hu', dist_box_translated_support_eq hg hu hu', dist_geodesic_interpolate_right u u' ht]

/-- Translating an approximately supported filtration gives a pairing bound with an error twice the projection tolerance times the test norm. -/
theorem approx_support_shift_pairing_le (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {z y : W.M.F} (hz : IsDigitSupportApproximation I₀ η z)
    (θ : ℝ≥0) :
    conePairing (z ⊞₂ θ • (g • digitSupportComplement W I₀)) y ≤ conePairing z y - θ * conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) y + 2 * η * radialNorm y := by
  have hp : IsFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) z) := proj_mem_closed_geodesic_convex support_fixed_set_closed_convex z
  have h3 := pairing_sum_le_pairing_box y (projFixedOverVariable (restrictDigitCoordinates I₀) z ⊞₂ θ • (g • digitSupportComplement W I₀)) (θ • kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  rw [FlatLocus.box_cancel_opposite_translation (scaled_translated_support_box_cancel hg θ) (fixed_mem_scaled_support_flat hg hp θ), cone_pairing_smul_right] at h3
  have h4 := cone_pairing_sub_le_norm_mul_dist y (projFixedOverVariable (restrictDigitCoordinates I₀) z) z
  rw [dist_comm] at h4
  have h2 := (dist_box_le_sum_dist z (θ • (g • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) z) (θ • (g • digitSupportComplement W I₀))).trans_eq (by rw [dist_self, add_zero])
  rw [cone_pairing_comm (z ⊞₂ θ • (g • digitSupportComplement W I₀)) y, cone_pairing_comm z y, cone_pairing_comm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) y]
  linarith [cone_pairing_sub_le_norm_mul_dist y (z ⊞₂ θ • (g • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) z ⊞₂ θ • (g • digitSupportComplement W I₀)),
    mul_le_mul_of_nonneg_left (h2.trans hz) (radial_norm_nonneg y), mul_le_mul_of_nonneg_left (show _ ≤ η from hz) (radial_norm_nonneg y)]

/-- A translated support complement splits into a supported filtration and a complementary filtration associated to a compatible support lift. -/
theorem exists_translated_support_decomposition {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    ∃ (B : DigitBlock) (u : W.M.F), B.IsDeterminedOnBlock Z ∧ IsFixedOverFiniteDigits u ∧ g • digitSupportComplement W I₀ = u ⊞₂ B.negateInput W := by
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.renameDigits g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : IsDeterminedBy (renameDigits g⁻¹ Z) (restrictDigitCoordinates (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).Is (restrictDigitCoordinates (I₀ ∪ (I \ I₀))) := DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 rfl
  have hB : (DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).IsDeterminedOnBlock (renameDigits g⁻¹ Z) := by
    show (DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).quadraticEnergyBound ≤ Setoid.ker (renameDigits g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := DigitProbabilityLemmas.determined_on_moved_block hB g
  rw [DigitProbabilityLemmas.rename_digits_mul_inv_cancel] at hB'
  obtain ⟨I', hI'⟩ := (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀)).renameDigits g
  refine ⟨(DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).move g, g • kernelPartitionFiltration W (restrictDigitCoordinates (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [complement_eq_partition_box_union hd, smul_box_eq]
    simp only [DigitBlock.negateInput, DigitBlock.move, DigitBlock.replicatedSupport, mul_one]

end
section
open CompleteCAT0Space PolynomialFiltrations
open scoped BigOperators

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {SecondLabelType : Type} [Fintype SecondLabelType]

/-- A tuple is valid when its classes are distinct and all belong to the specified set. -/
def IsValidClassTuple (cls : SecondLabelType → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → SecondLabelType) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
/-- Constructs a Fourier kernel from the classes and filtration steps of a finite tuple. -/
def tupleClassFourierKernel (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) {k : ℕ} (x : Fin k → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then indexedStep (x h.choose) else 0

open Classical in
/-- Selects a representative's filtration step at a represented class and returns zero outside the represented classes. -/
def stepAtIndexedClass {ι : Type} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) (v : OnePoint K) : DigitFiltration M :=
  if h : ∃ i, cls (y i) = v then indexedStep (y h.choose) else 0

open Classical in
/-- Constructs the Fourier kernel of a finite family of filtration steps indexed by their projective classes. -/
def indexedClassFourierKernel {ι : Type} [Fintype ι] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (y : ι → SecondLabelType) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y)

variable {p}

theorem step_at_indexed_class_eq {ι : Type} {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : stepAtIndexedClass cls indexedStep y (cls (y i)) = indexedStep (y i) := by
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  rw [stepAtIndexedClass, dif_pos h, hy h.choose_spec]

open Classical in
/-- An injective class map allows the sum over the image to be written as a sum over the original indices. -/
theorem sum_indexed_steps_over_image {ι : Type} [Fintype ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → DigitFiltration M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (stepAtIndexedClass cls indexedStep y v) = ∑ i, f (cls (y i)) (indexedStep (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, step_at_indexed_class_eq indexedStep hy i]

open Classical in
theorem dist_indexed_kernel_erase_le {ι : Type} [Fintype ι] [DecidableEq ι] {cls : SecondLabelType → OnePoint K} (indexedStep : SecondLabelType → DigitFiltration M) {y : ι → SecondLabelType}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (indexedClassFourierKernel p cls indexedStep y) (indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ i₀} => y i) ≤ radialNorm (indexedStep (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → SecondLabelType := fun i => y i
  have hy' : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N' := Finset.univ.image (cls ∘ y')
  have hnot : cls (y i₀) ∉ N' := fun h => by obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact i.2 (hy hi)
  have hN : Finset.univ.image (cls ∘ y) = insert (cls (y i₀)) N' := by
    ext v; simp only [N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, h⟩ => if hi : i = i₀ then .inl (hi ▸ h.symm) else .inr ⟨⟨i, hi⟩, h⟩, by rintro (rfl | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩⟩
  have h0 : stepAtIndexedClass cls indexedStep y' (cls (y i₀)) = 0 := dif_neg fun ⟨i, h⟩ => i.2 (hy h)
  have e : ∀ ξ : FrobeniusFamilyFiltration p M, CompletedFamilyFiltration.divisorDegree (Finset.univ.image (cls ∘ y)) (stepAtIndexedClass cls indexedStep y') ξ = CompletedFamilyFiltration.divisorDegree N' (stepAtIndexedClass cls indexedStep y') ξ := fun ξ => by
    simp only [CompletedFamilyFiltration.divisorDegree, hN, Finset.sum_insert hnot, h0, CompletedFamilyFiltration.completed_filtration_pairing_zero, zero_add]
  have H' := projective_limit_is_objective_support p N' (stepAtIndexedClass cls indexedStep y')
  refine ((projective_limit_is_objective_support p _ _).dist_le_of_near_minimizers ⟨H'.fin, fun ξ hξ => (e ξ).trans_le (H'.le ξ hξ), (e _).trans H'.eq⟩).trans_eq ?_
  rw [hN, Finset.sum_insert hnot, h0, Finset.sum_eq_zero fun v hv => ?_, add_zero, step_at_indexed_class_eq indexedStep hy]
  · rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (congrArg₂ dist (step_at_indexed_class_eq indexedStep hy i) (step_at_indexed_class_eq indexedStep hy' i)).trans (dist_self _)

theorem expect_update_uniform_eq {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

theorem r3_tuple_eq {k : ℕ} (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (x : Fin k → SecondLabelType) :
    tupleClassFourierKernel p cls indexedStep x = indexedClassFourierKernel p cls indexedStep x := by
  unfold tupleClassFourierKernel indexedClassFourierKernel
  congr
  funext v
  unfold stepAtIndexedClass
  congr

open Classical in
/-- The expected squared kernel norm on valid tuples is controlled by the expected score, the kernel correction, and a per-coordinate error. -/
theorem expect_kernel_norm_sq_le_score [Nonempty SecondLabelType] (cls : SecondLabelType → OnePoint K) (indexedStep : SecondLabelType → DigitFiltration M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → FrobeniusFamilyFiltration p M → ℝ) {ℓ localPrime ε : ℝ} (node_prime_approx : ∀ θ, radialNorm (indexedStep θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ localPrime * dist w w') (hAuxiliaryConstraint : 0 ≤ localPrime) (hε : 0 ≤ ε)
    (hyp : ∀ w : FrobeniusFamilyFiltration p M, radialNorm w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then CompletedFamilyFiltration.asymptoticJetPairing (cls θ) (indexedStep θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then radialNorm (tupleClassFourierKernel p cls indexedStep x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then
          (∑ j, Ψ (cls (x j)) (tupleClassFourierKernel p cls indexedStep x)) - (tupleClassFourierKernel p cls indexedStep x).degreeDefect else 0) +
        k * (ε + ℓ ^ 2 + ℓ * localPrime) := by
  classical
  simp only [r3_tuple_eq]
  have hℓ : 0 ≤ ℓ := (radial_norm_nonneg _).trans (node_prime_approx (Classical.arbitrary _))
  set T : Fin k → (Fin k → SecondLabelType) → ℝ := fun j x =>
    CompletedFamilyFiltration.asymptoticJetPairing (cls (x j)) (indexedStep (x j)) (indexedClassFourierKernel p cls indexedStep x) - Ψ (cls (x j)) (indexedClassFourierKernel p cls indexedStep x) with hT
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0) ≤ ε + (ℓ ^ 2 + ℓ * localPrime) := fun j => by
    rw [← expect_update_uniform_eq j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Finset.expect_const Finset.univ_nonempty _)
    set w := indexedClassFourierKernel p cls indexedStep fun i : {i // i ≠ j} => x i
    set A' := cls '' {θ | IsValidClassTuple cls A (Function.update x j θ)}
    have hv : ∀ θ, IsValidClassTuple cls A (Function.update x j θ) ↔ cls θ ∈ A' := fun θ => ⟨fun h => ⟨θ, h, rfl⟩, fun ⟨θ', h, e⟩ => by
      have c : ∀ i, cls (Function.update x j θ' i) = cls (Function.update x j θ i) := fun i => by by_cases hi : i = j <;> simp [hi, e]
      exact ⟨fun a b hab => h.1 ((c a).trans (hab.trans (c b).symm)), fun i => c i ▸ h.2 i⟩⟩
    have hwn : radialNorm w ≤ k * ℓ := (norm_projective_support_eq_section_norm p _ _ OnePoint.infty).trans_le <| (norm_projective_conv_le_sum p _ _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ ℓ fun v _ => by unfold stepAtIndexedClass; split_ifs <;> simp [node_prime_approx, hℓ]).trans <| by
        rw [nsmul_eq_mul]; gcongr; exact_mod_cast Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k))
    refine (Finset.expect_le_expect fun θ _ => ?_).trans ((Finset.expect_add_distrib _ _ _).trans_le (add_le_add (hyp w hwn A' fun _ ⟨θ, h, e⟩ => e ▸ by simpa using h.2 j) (Finset.expect_const Finset.univ_nonempty _).le))
    by_cases h : IsValidClassTuple cls A (Function.update x j θ)
    · rw [if_pos h, if_pos ((hv θ).1 h)]
      have hd : dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w ≤ ℓ := by
        have := (dist_indexed_kernel_erase_le (p := p) indexedStep h.1 j).trans (node_prime_approx _)
        rwa [show (fun i : {i // i ≠ j} => Function.update x j θ i) = fun i : {i // i ≠ j} => x i from funext fun i : {i // i ≠ j} => Function.update_of_ne i.2 _ _] at this
      simp only [hT, Function.update_self]
      linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)) w (cls θ) (indexedStep θ), hΨ (cls θ) w (indexedClassFourierKernel p cls indexedStep (Function.update x j θ)), mul_le_mul (node_prime_approx θ) hd dist_nonneg hℓ, mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hd) hAuxiliaryConstraint]
    · rw [if_neg h, if_neg (mt (hv θ).2 h), zero_add]; positivity
  rw [← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
  calc _ = ∑ j, 𝔼 x : Fin k → SecondLabelType, if IsValidClassTuple cls A x then T j x else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases hg : IsValidClassTuple cls A x
        · have H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x) (indexedClassFourierKernel p cls indexedStep x) :=
            projective_limit_is_objective_support p (Finset.univ.image (cls ∘ x)) (stepAtIndexedClass cls indexedStep x)
          rw [if_pos hg, if_pos hg, ← H.eq, CompletedFamilyFiltration.divisorDegree, sum_indexed_steps_over_image indexedStep hg.1 fun v z => CompletedFamilyFiltration.asymptoticJetPairing v z (indexedClassFourierKernel p cls indexedStep x)]
          simp only [if_pos hg, hT, Finset.sum_sub_distrib]
          ring
        · simp [hg]
    _ ≤ ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * localPrime)) := Finset.sum_le_sum fun j _ => hj j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end

section

open DigitProbabilityLemmas PrimeLocalFiltrationGeometry.PartitionEntropy in
/-- The coordinate, node, and complementary partition filtrations all satisfy the same logarithmic norm bound. -/
theorem interval_partitions_and_compl_norm_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates (tripleTensorSupport Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, radialNorm (kernelPartitionFiltration W (tripleAffineVariable Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      radialNorm (digitSupportComplement W (tripleTensorSupport Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : DigitSampleSpace → ZMod Y × ZMod N' × ZMod N' := fun o => (tensorFunctional Y 0 o, tensorFunctional N' 1 o, tensorFunctional N' 2 o) with hV
  have hEncodingLocal : Loc V := by
    have h0 := (DigitProbability.coordinate_digit_uniform (q := Y) (by omega) 0).1
    have h1 := (DigitProbability.coordinate_digit_uniform (q := N') (by omega) 1).1
    have h2 := (DigitProbability.coordinate_digit_uniform (q := N') (by omega) 2).1
    exact h0.commonRefinement (h1.commonRefinement h2)
  have hLocalComponentIdentity : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have hEncodingEntropyLe : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_le_log_card_of_local hEncodingLocal
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg hLocalComponentIdentity, Real.log_nonneg hN1]
  have hCoordinateCompatibility : IsDeterminedBy (restrictDigitCoordinates (tripleTensorSupport Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [tripleTensorSupport, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h0
      exact (DigitProbability.localPrimeTriple _ _).injective h0
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h1
      exact (DigitProbability.localPrimeTriple _ _).injective h1
    · rw [DigitProbability.digit_variable_eq_coordinate_equiv (by omega), DigitProbability.digit_variable_eq_coordinate_equiv (by omega)] at h2
      exact (DigitProbability.localPrimeTriple _ _).injective h2
  have hL : ∀ v : ℤ, IsDeterminedBy (tripleAffineVariable Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [tripleAffineVariable, tripleBaseVariable, tripleDifferenceVariable, liftModularBasisVector, h0, h1, h2]
  have hT : H (restrictDigitCoordinates (tripleTensorSupport Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (entropy_le_of_fiber_imp hEncodingLocal hCoordinateCompatibility).trans hEncodingEntropyLe
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := norm_sq_partitionFiltration (W := W) (local_restrict_digit_coordinates (tripleTensorSupport Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := norm_sq_partitionFiltration (W := W) (hEncodingLocal.local_of_determined_by (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_le_of_fiber_imp hEncodingLocal (hL v)).trans hEncodingEntropyLe))
  · have e := (digit_complement_moments_norm_sq (W := W) (tripleTensorSupport Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)

theorem level_slice_iterated_box_sum (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.levelSliceRel (DigitFiltrations.iteratedBoxSum u N) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) N := by
  induction N with
  | zero => exact c.core_map_zero
  | succ n ih =>
    show c.levelSliceRel (DigitFiltrations.iteratedBoxSum u n ⊞₂ u n) = DigitFiltrations.iteratedBoxSum (fun i => c.levelSliceRel (u i)) n ⊞₂ c.levelSliceRel (u n)
    rw [c.core_map_box, ih]

theorem level_slice_list_box_fold {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.levelSliceRel (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.core_map_zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.core_map_box, ih]

theorem level_slice_iterated_box_average (u : ℕ → c.W'.M.F) (N : ℕ) : c.levelSliceRel (DigitFiltrations.averageBoxPrefix u N) = averageBoxPrefix (fun i => c.levelSliceRel (u i)) N := by
  unfold DigitFiltrations.averageBoxPrefix
  rw [c.core_map_smul, level_slice_iterated_box_sum]

theorem level_slice_finset_box_sum {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i => c.levelSliceRel (u i) := level_slice_list_box_fold c s.toList u

theorem level_slice_partial_orbit_average {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.levelSliceRel (Lift.extendSampledOrbit θ u i) = Lift.extendSampledOrbit θ (c.levelSliceRel u) i := by
  unfold Lift.extendSampledOrbit
  by_cases h : i < N <;> simp [h, c.core_map_action]

theorem level_slice_group_average (S : Subgroup DigitRenamingGroup) [Finite S] (u : c.W'.M.F) : c.levelSliceRel (Lift.projectSubgroupFixedPoints S u) = Lift.projectSubgroupFixedPoints S (c.levelSliceRel u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * radialNorm u ^ 2 / ε ^ 2)
  have hScalarNeZero : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.expected_sq_dist_orbit_mean_le S (u := u) (R := radialNorm u) le_rfl hScalarNeZero
  have h2 := Lift.expected_sq_dist_orbit_mean_le S (u := c.levelSliceRel u) (R := radialNorm u) (le_of_eq (c.core_map_preserves_pairing_norm u u).2) hScalarNeZero
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) = DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N := by
    rw [level_slice_iterated_box_average]
    congr 1
    funext i
    exact level_slice_partial_orbit_average c θ u i
  have hd : dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) ≤
      dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u) +
        dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := by
    calc _ ≤ dist (c.levelSliceRel (Lift.projectSubgroupFixedPoints S u)) (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) +
          dist (c.levelSliceRel (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N)) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u)) := dist_triangle _ _ _
      _ = _ := by rw [c.isometry_core_filtration_map.dist_eq, dist_comm, hm]
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hScalarNeZero
  have hb : 4 * radialNorm u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ hPositiveNormOrScale]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * radialNorm u ^ 2 / N = 2 * (radialNorm u ^ 2 / N + radialNorm u ^ 2 / N) := by ring
  set a := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ u) N) (Lift.projectSubgroupFixedPoints S u)
  set b := dist (DigitFiltrations.averageBoxPrefix (Lift.extendSampledOrbit θ (c.levelSliceRel u)) N) (Lift.projectSubgroupFixedPoints S (c.levelSliceRel u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ radialNorm u ^ 2 / N + radialNorm u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem level_slice_partition_projection {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : c.W'.M.F) : c.levelSliceRel (projFixedOverVariable Z u) = projFixedOverVariable Z (c.levelSliceRel u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv u (half_pos hε)).and (Lift.finite_stabilizer_project_eventually_le integerNodeProjectiveConv (c.levelSliceRel u) (half_pos hε))).exists
  haveI := Lift.projection_comparison_bound Z I
  have hd := dist_triangle_left (c.levelSliceRel (projFixedOverVariable Z u)) (projFixedOverVariable Z (c.levelSliceRel u)) (c.levelSliceRel (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary Z I) u))
  rw [c.isometry_core_filtration_map.dist_eq, level_slice_group_average] at hd
  linarith

theorem level_slice_centering_comm (u : c.W'.M.F) : c.levelSliceRel (projGloballyFixed u) = projGloballyFixed (c.levelSliceRel u) := by
  have integerNodeProjectiveConv : Loc (fun _ : DigitSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← proj_over_constant_eq_global_proj () u, ← proj_over_constant_eq_global_proj () (c.levelSliceRel u)]
  exact level_slice_partition_projection c integerNodeProjectiveConv u

theorem level_slice_support_complement (I : Finset RichIndex) : c.levelSliceRel (digitSupportComplement c.W' I) = digitSupportComplement W I := c.F _ (digit_complement_input_admissible I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)

theorem level_slice_integer_node_conv {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.levelSliceRel (integerNodeProjectiveConv p e z s) = integerNodeProjectiveConv p e (fun v => c.levelSliceRel (z v)) s := (map_integer_node_projective_conv p he c.φ (c.subspaceRank Unit) z s).symm

end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas

theorem uniform_event_prob_mono2 {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun ω hω => h ω hω

theorem uniform_event_prob_union_le (A B : DigitSampleSpace → Prop) : uniformEventProb (fun ω => A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem uniform_event_prob_disjoint_union {A B : DigitSampleSpace → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    uniformEventProb (fun ω => A ω ∨ B ω) = uniformEventProb A + uniformEventProb B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_set_of_local_event hB)

theorem card_filter_zmod_val_eq_range {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := Finset.card_bij (fun x _ => x.val) (fun x hx => by simp_all [ZMod.val_lt]) (fun x _ y _ h => ZMod.val_injective r h) fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt hv.1, hv.2], ZMod.val_cast_of_lt hv.1⟩

theorem modular_approximation_bound {r : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (P : ℕ → Prop) [DecidablePred P] :
    uniformEventProb (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [event_prob_of_locally_uniform hX (fun x => P x.val), SharedLabelAssignment.uniformEventProb, ZMod.card]
  congr 2
  convert card_filter_zmod_val_eq_range (r := r) P using 2
  ext x
  simp

theorem uniform_prob_zmod_val_lt {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => (X ω).val < t) = t / r := by
  rw [modular_approximation_bound hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem uniform_prob_zmod_val_ge {r t : ℕ} [NeZero r] {X : DigitSampleSpace → ZMod r} (hX : IsLocallyUniform X) (ht : t ≤ r) :
    uniformEventProb (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [modular_approximation_bound hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem card_range_mod_eq_of_mul {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v statusFlagWeight
      simp only [Finset.mem_filter, Finset.mem_range] at statusFlagWeight
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul statusFlagWeight.1), ?_⟩
      rw [← statusFlagWeight.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem cast_div_le_div_of_nat_cross_mul {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end FiniteResidueProbabilities
namespace ProjectiveNodeScores
open Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

/-- Returns the finite set of classes represented by the sample. -/
def sampleClassImage (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def squaredNormExcess (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (limitScore (sampleClassImage x) (push w x) : ℝ) ^ 2 - (max (diagonalLimitScore (sampleClassImage x) (push w x)) 0) ^ 2

/-- Computes the limiting point map using class weights with a specified index omitted. -/
def deletedNodePointMap (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitPointMap Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def boundaryErrorSpace (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => deletedNodePointMap w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    deletedNodePointMap w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem squared_norm_excess_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ squaredNormExcess w x := by grw [squaredNormExcess, ← positive_diagonal_score_le_limit_score]; simp

theorem deleted_node_map_update_self (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    deletedNodePointMap w (Function.update x i v) i = deletedNodePointMap w x i := by unfold deletedNodePointMap; congr! 3; grind

theorem sum_filtered_push_eq_index_sum (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ sampleClassImage x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by simp +contextual [push, Finset.sum_comm, sampleClassImage, apply_ite]

theorem sum_pushed_weights_eq (x : ι → OnePoint (ZMod p)) : ∑ v ∈ sampleClassImage x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by simpa using sum_filtered_push_eq_index_sum w x fun _ => True

theorem indicator_class_image_push_eq (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ sampleClassImage x then push w x v else 0) = push w x := by simp +contextual [funext_iff, sampleClassImage, push]

/-- The total absolute change in the pushed weights after deleting an index equals the weight of that index. -/
theorem sum_abs_push_sub_delete_eq (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := open Finset in by
  simp_rw [push, ite_and, ← sum_filter (· ≠ i), filter_ne',
    ← add_sum_erase _ _ (mem_univ i), NNReal.coe_add, add_sub_cancel_right, apply_ite]
  simp

/-- The squared score gap is bounded by the maximum weight, the cardinality term, and contributions from deleted-node fixed-point events. -/
theorem score_gap_le_fixed_point_errors {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hSampleInhabitation : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    squaredNormExcess w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if boundaryErrorSpace w x i then 1 else 0) := open Finset Fintype NNReal in by
  unfold squaredNormExcess
  set N := sampleClassImage x
  set ω := push w x
  set k := (card ι : ℝ)
  set S := ∑ i, (w i : ℝ)
  set E := ∑ i, (w i : ℝ) * (if boundaryErrorSpace w x i then 1 else 0)
  set L := (limitScore N ω : ℝ)
  set D := max (diagonalLimitScore N ω) 0
  have hsq {b} (h : L ≤ b) := pow_le_pow_left₀ (by positivity : 0 ≤ L) h 2
  by_cases h : L ≤ a ∨ L ≤ k / p ∨ L ≤ D
  · have he : 0 ≤ 2 * S * E := by positivity
    rcases h with h | h | h <;>
      nlinarith only [hsq h, he]
  push Not at h
  have hs : ∑ v ∈ N, (ω v : ℝ) = S := sum_pushed_weights_eq w x
  have hw : L ≤ S := by
    rw [← hs]
    exact_mod_cast limit_score_le_sum_weights N ω
  have hcap : S ≤ k * a := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ _ fun i _ => ha i
  obtain ⟨hd, hl⟩ := max_lt_iff.1 h.2.2
  have hp := coe_pos.1 hl
  have ha0 := pos_of_mul_pos_right (hl.trans_le (hw.trans hcap)) (by positivity)
  have hc : (N.card : ℝ) ≤ k := Nat.cast_le.2 (card_image_le.trans_eq card_univ)
  have hfix := card_limit_fixed_le_of_score_gap N ω (hs.trans_le hSampleInhabitation) ha0
    (max_lt h.1 (max_lt (by grw [hc]; exact h.2.1) hd))
  rw [hs] at hfix
  have hf := hfix.trans <| add_le_add_left (show _ ≤ k ^ 2 / 2 by
    rw [div_le_iff₀ (by positivity)]
    grw [hcap, hc]
    ring_nf
    rfl) 1
  dsimp only [k] at hf
  obtain ⟨he, hm⟩ := limit_score_and_map_extend_by_zero N ω
  rw [indicator_class_image_push_eq] at he hm
  set M := limitPointMap N ω
  have hoff (i) : deletedNodePointMap w x i = M := by
    by_contra hn
    have hv := limit_scores_sum_le_of_maps_ne _ _ _
      (fun g => hn (g.symm.trans (hm hp)))
    have hj := (abs_le.1 ((abs_limit_score_sub_le _ _ _).trans_eq (sum_abs_push_sub_delete_eq w x i))).2
    rw [he] at hj
    rw [he, sum_abs_push_sub_delete_eq] at hv
    have hi := (ha i).trans_lt h.1
    rcases hv with hv | hv
    · exact (lt_min hp (coe_pos.1 (by linarith only [hi, hj]))).ne' hv
    · linarith only [hv, hi, hj]
  have hx := total_weight_le_twice_limit_fixed N ω hp
  rw [hs, sum_filtered_push_eq_index_sum] at hx
  have : S ≤ 2 * E := by simpa [E, boundaryErrorSpace, hoff, hf, mul_ite] using hx
  nlinarith only [hsq hw, this, show 0 ≤ S by positivity]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem prod_update_eq_mul_erase (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := open Finset Function in by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl (by simp +contextual)

omit [Fact p.Prime] in
/-- Replacing one coordinate by an independently drawn value from its own weight distribution preserves the weighted sum. -/
theorem weighted_sum_resample_coord_eq (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := open Finset Function in by
  let f (q : (∀ j, T j) × T i) := (update q.1 i q.2, q.1 i)
  let e := Involutive.toPerm f (by intro q; simp [f])
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨t, s⟩
  simp [e, Involutive.toPerm, Equiv.coe_fn_mk, f]
  left
  rw [prod_update_eq_mul_erase, ← mul_prod_erase _ _ (mem_univ i)]
  ring

omit [Fact p.Prime] in
theorem sum_product_prob_eq_one (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  norm_cast
  simp [← Fintype.prod_sum π, hπ]

/-- The probability of a deleted-node fixed-point event is bounded by the atom bound times the permitted fixed-point count. -/
theorem weighted_fixed_point_event_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if boundaryErrorSpace w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := open Finset Function Fintype NNReal in by
  set C := (card ι : ℝ) ^ 2 / 2 + 1 with hC
  let G (t : ∀ j, T j) : ℝ := if boundaryErrorSpace w (fun j => cls j (t j)) i then 1 else 0
  have h0 := le_trans (by positivity) (hρ i OnePoint.infty)
  have hb (t : ∀ j, T j) : ∑ s, (π i s : ℝ) * G (update t i s) ≤ ρ * C := by
    let x := fun j => cls j (t j)
    have hu (s) : (fun j => cls j (update t i s j)) = update x i (cls i s) := by
      simp +contextual [eq_update_iff, x]
    simp_rw [G, hu, boundaryErrorSpace, deleted_node_map_update_self, update_self, ← hC]
    set F := univ.filter fun v => deletedNodePointMap w x i v = v
    by_cases hc : (F.card : ℝ) ≤ C
    · have h := F.sum_le_card_nsmul _ ρ fun v _ => hρ i v
      simp_rw [← sum_filter] at h
      rw [sum_fiberwise_eq_sum_filter _ _ (cls i), nsmul_eq_mul] at h
      simpa [hc, F, sum_filter, mul_ite, mul_comm ρ] using h.trans (mul_le_mul_of_nonneg_right hc h0)
    · simp [hc]
      positivity
  have hr := weighted_sum_resample_coord_eq π i G
  simp [mul_assoc, ← mul_sum, ← sum_mul, ← coe_sum, hπ] at hr
  erw [← hr]
  grw [hb]
  simp [← sum_mul, sum_product_prob_eq_one π hπ]

/-- The weighted expected score gap is bounded by the maximum individual weight, the sample size, and the class atom bound. -/
theorem expected_score_gap_le_atom_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hSampleInhabitation : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * squaredNormExcess w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := open Finset in by
  grw [score_gap_le_fixed_point_errors w ha hSampleInhabitation]
  set Ω := ∑ i, (w i : ℝ)
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_product_prob_eq_one π hπ, one_mul, mul_left_comm _ (2 * Ω), mul_sum, ← mul_sum _ _ (2 * Ω)]
  rw [sum_comm]
  simp_rw [mul_left_comm _ (w _ : ℝ), ← mul_sum _ _ (w _ : ℝ)]
  grw [weighted_fixed_point_event_le w cls π hπ hρ]
  rw [← sum_mul]
  dsimp only [Ω]
  ring_nf
  rfl

end ProjectiveNodeScores

section
open CompleteCAT0Space PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- A pairing lower bound and a comparison kernel norm bound control squared evaluation distance under perturbations of the steps. -/
theorem projective_conv_dist_sq_le_pairing_gap (N : Finset (OnePoint K)) (z z' : OnePoint K → DigitFiltration M) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree)
    (s : OnePoint K) (x : DigitFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ CompletedFamilyFiltration.divisorDegree N z' ξ) (hn : radialNorm ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.evaluationFiber s) x ≤ ε') :
    dist (projectiveConv p N z s) x ^ 2 ≤
      2 * (radialNorm (complexPlaceFourierKernel p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * radialNorm ξ + 2 * ε' ^ 2 := by
  have hs := (projective_limit_is_objective_support p N z).two_objective_sub_norm_sq_le hξ
  have hW := Finset.sum_le_sum fun v hv => (CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := v) (z := z' v) (z' := z v)).trans (mul_le_mul_of_nonneg_right ((dist_comm _ _).trans_le (hz v hv)) (radial_norm_nonneg ξ))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hW
  have hF : dist (projectiveConv p N z s) x ≤ dist ξ (complexPlaceFourierKernel p N z) + ε' := by
    rw [← eval_projective_support_eq_section p N z s, dist_comm ξ]
    exact (dist_triangle _ (ξ.evaluationFiber s) _).trans (add_le_add (CompletedFamilyFiltration.dist_triple_fiber_scaled_le _ _ _) hx)
  unfold CompletedFamilyFiltration.divisorDegree at hs hD
  nlinarith [sq_nonneg (dist ξ (complexPlaceFourierKernel p N z) - ε'), pow_le_pow_left₀ dist_nonneg hF 2]

end

section

/-- Computes the triangular slope expression with breakpoint at the scale divided by the node count. -/
def triangularSlopeExpression (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

theorem hundred_mul_pow_four_le_of_log_le {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
    have : (1 : ℝ) ≤ k := by linarith [Real.log_nonneg hy]
    norm_cast at this; omega⟩
  have : y ^ 4 ≤ 100 ^ m := by
    calc y ^ 4 ≤ (Real.exp 1 ^ m) ^ 4 := by
          gcongr; rw [← Real.exp_nat_mul, mul_one, ← Real.log_le_iff_le_exp (by linarith)]; push_cast at hk; linarith
      _ = (Real.exp 1 ^ 4) ^ m := by ring
      _ ≤ 100 ^ m := by gcongr; exact (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 4).trans (by norm_num)
  linarith [pow_succ (100 : ℝ) m]

/-- The Gaussian clipping threshold fits within the cubic scale budget after reserving twice the squared scale. -/
theorem gaussian_clip_threshold_le_budget {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  have hs : 10 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have h3 := Real.log_le_log (by positivity) (show ν * S ≤ S ^ 3 by nlinarith)
  have h4 := Real.pow_div_factorial_le_exp (3 / 4 * Real.sqrt S) (by positivity) 4
  rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)] at h4
  have h5 : Real.log S ≤ 3 / 4 * Real.sqrt S := (Real.log_le_iff_le_exp (by linarith)).2 (by norm_num [Nat.factorial] at h4; nlinarith)
  rw [Real.log_pow] at h3
  push_cast at h3
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := (Real.sqrt_le_left (by nlinarith)).2 (by
    nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu, mul_nonneg (mul_nonneg hu hu) (mul_nonneg hu hu)])
  rw [Real.sq_sqrt (by linarith)] at ht
  nlinarith [mul_le_mul_of_nonneg_right hNormCapLeScaleSq (Real.sqrt_nonneg (1 + Real.log (ν * S))), mul_le_mul_of_nonneg_left ht (sq_nonneg S)]

/-- Gaussian even moment bounds control the distance to a slope clipping at the stated logarithmic cutoff. -/
theorem dist_slope_clip_le_of_gaussian_moments {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (hx : HasGaussianEvenMomentBounds x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (hNormCapLeScaleSq : ν ≤ S ^ 2) (hn : radialNorm x ≤ ν) :
    dist x (x.truncateRange (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  have hy : 100 ≤ ν * S := by nlinarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) < 1 + Real.log (ν * S) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith [Real.log_nonneg (by linarith : 1 ≤ ν * S)])⟩
  have hyk := hundred_mul_pow_four_le_of_log_le (by linarith) hk1
  have h1 : 1 ≤ 1 + Real.log (ν * S) := by linarith [Real.log_nonneg (by linarith : 1 ≤ ν * S)]
  have h2 : 1 + Real.log (ν * S) ≤ ν * S := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ν * S)]
  generalize 1 + Real.log (ν * S) = Λ at h1 h2 hk1 hk2 ⊢
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have h := hx.opposite_truncation_dist_eq hn (Real.toNNReal_pos.2 ha0) (k := k) (by exact_mod_cast h1.trans hk1)
  rw [Real.coe_toNNReal _ ha0.le, mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h
  have hq := pow_le_pow_left₀ (by positivity) (show 2 * k * ν ^ 2 / (20 ^ 2 * ν ^ 2 * Λ) ≤ 1 / 100 by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) ≤ 2 * Λ) (sq_nonneg ν)]) k
  have hP : (1 / 100 : ℝ) ^ k * 100 ^ k = 1 := by rw [← mul_pow]; norm_num
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h.trans ?_)
  rw [show (1 / (3 * S)) ^ 2 = 1 / (3 * S) ^ 2 by ring, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 20 ^ 2 * ν ^ 2 * Λ * (3 * S) ^ 2),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3600 * ν ^ 2 * S ^ 2 * (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left hyk (by positivity : (0 : ℝ) ≤ (1 / 100) ^ k),
    mul_le_mul_of_nonneg_left (by linarith : 36 ≤ ν * S) (by positivity : (0 : ℝ) ≤ 100 * (ν * S) ^ 3 * (1 / 100) ^ k)]

/-- Two filtrations are related when every step of one lies between oppositely shifted steps of the other. -/
def IsWithinSlopeShift {L : Type*} [NormalizedCompleteValuedLattice L] (r : ℝ) (x y : ValuedFiltration L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem IsWithinSlopeShift.trans {r r' : ℝ} {x y z : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (h' : IsWithinSlopeShift r' y z) : IsWithinSlopeShift (r + r') x z := fun a =>
  ⟨by simpa [add_assoc] using (h' (a + r)).1.trans (h a).1, by simpa [sub_add_eq_sub_sub] using (h a).2.trans (h' (a - r)).2⟩

theorem IsWithinSlopeShift.mono {r r' : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) (hr : r ≤ r') : IsWithinSlopeShift r' x y := fun a =>
  ⟨(y.anti (by linarith)).trans (h a).1, (h a).2.trans (y.anti (by linarith))⟩

theorem IsWithinSlopeShift.smul_filtration_step {r : ℝ} {x y : ValuedFiltration L} (h : IsWithinSlopeShift r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [ValuedFiltration.smul_filtration_step ht]
  exact h (a / t)

end Lat

instance neZeroSumElimModulus {σ σ' : Type} (q : σ → ℕ) (q' : σ' → ℕ) [∀ α, NeZero (q α)] [∀ β, NeZero (q' β)]
    (x : σ ⊕ σ') : NeZero (Sum.elim q q' x) := by
  cases x with
  | inl α => exact inferInstanceAs (NeZero (q α))
  | inr β => exact inferInstanceAs (NeZero (q' β))

theorem exists_smul_eq_of_cross_mul_eq {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at *
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by tauto
    exact ⟨a / c, by simp_all, by field_simp, by simp_all⟩
  · exact ⟨b / d, by rintro hb; simp_all [div_eq_zero_iff], by field_simp; linear_combination h, by field_simp⟩

theorem projective_point_rep_ne_zero {K : Type} [Field K] (s : OnePoint K) : PolynomialFiltrations.toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [PolynomialFiltrations.toRealCoordinates]

theorem slope_translate_zero {L : Type*} [NormalizedCompleteValuedLattice L] (x : ValuedFiltration L) : x.translateLevels 0 = x :=
  ValuedFiltration.ext (funext fun a => by simp)

theorem bounded_slope_range_of_integral_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R) :
    HasBoundedSlopeRange z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a, ← le_bot_iff, ← h.2.2]
  exact z.anti (by exact_mod_cast Int.lt_ceil.2 (by exact_mod_cast ha : (R : ℝ) < a))

/-- Projectively proportional representatives give the same frame evaluation when the representative used for the frame is admissible. -/
theorem frame_eval_eq_of_cross_mul_eq {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.IsOffDivisor y) (h : x.1 * y.2 = x.2 * y.1) : D.divisorFiltration.evaluationFiber x = D.evaluationFiber y := by
  obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_cross_mul_eq hx hy.1 h
  rw [PolynomialFiltrations.generated_fiber_shift_of_embedding D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [slope_translate_zero]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, slope_translate_zero]
  exact PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes D hy

open Classical in
def specializedLineFiltration {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  roundedConv (Finset.univ.image nd) z R s

namespace IsSplitCodimOne

theorem modulus_ratio_le_defect_log_sum {m q S : ℝ} (hS : 0 < S) (hm : 0 ≤ m) (h : 4 * m * S ^ 20 ≤ q) : m / q ≤ matrixDefectLogSum S / 4 := by
  rcases hm.eq_or_lt with rfl | hm
  · rw [zero_div, matrixDefectLogSum]; positivity
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem ratio_le_matrix_defect_of_pow_gap {q' q S : ℝ} (hS : 0 < S) (hq' : 0 < q') (h : q' * S ^ 20 ≤ q) : q' / q ≤ matrixDefectLogSum S := by
  rw [matrixDefectLogSum, inv_pow, ← one_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h) (by positivity)]
  linarith

theorem nat_le_modulus_of_scale_gap {m q : ℕ} {S : ℝ} (hS : 100 ≤ S) (h : 4 * (m : ℝ) * S ^ 20 ≤ q) : m ≤ q := by
  have := one_le_pow₀ (n := 20) (by linarith : 1 ≤ S)
  exact_mod_cast (by nlinarith [m.cast_nonneg (α := ℝ)] : (m : ℝ) ≤ q)

theorem twice_entropy_error_le_inv_pow_six {S t h : ℝ} (hS : 100 ≤ S) (ht₀ : 0 ≤ t) (ht : t ≤ S⁻¹ ^ 19) (hh₀ : 0 ≤ h) (hh : h ≤ S ^ 2) :
    2 * entropyMismatchRadius t h ≤ S⁻¹ ^ 6 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hS
  have hr : t ^ ((3 : ℝ) / 4) ≤ S⁻¹ ^ 14 := (Real.rpow_le_rpow ht₀ ht (by norm_num)).trans (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num))
  have : t * h ≤ S⁻¹ ^ 17 := by
    calc t * h ≤ S⁻¹ ^ 19 * S ^ 2 := by gcongr
      _ = S⁻¹ ^ 17 := by field_simp
  unfold entropyMismatchRadius
  rw [← le_div_iff₀' two_pos, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 12).le,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hu0.le (by linarith)) (pow_pos hu0 14).le, pow_pos hu0 12]

theorem card_mul_inv_T_pow_five_le {S θ f : ℝ} (hS : 100 ≤ S) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ S) :
    S⁻¹ ^ 8 + (f + S⁻¹ ^ 4) + ((2 * θ + 2 * S) * S⁻¹ ^ 6 + 4 * S⁻¹ ^ 4) ≤ f + S⁻¹ ^ 2 := by
  have hu0 : 0 < S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hS
  have : (2 * θ + 2 * S) * S⁻¹ ^ 6 ≤ 4 * S⁻¹ ^ 5 := by
    calc _ ≤ 4 * S * S⁻¹ ^ 6 := by gcongr; linarith
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 2) (pow_pos hu0 2).le,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 1) hu0.le (by linarith)) (pow_pos hu0 4).le,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 4) hu0.le (by linarith)) (pow_pos hu0 4).le]

theorem mul_quarter_defect_le_inv_pow_nineteen {S c : ℝ} (hS : 100 ≤ S) (hc₀ : 0 ≤ c) (hc : c ≤ S) : c * (matrixDefectLogSum S / 4) ≤ S⁻¹ ^ 19 := by
  unfold matrixDefectLogSum
  calc c * (S⁻¹ ^ 20 / 4) ≤ S * (S⁻¹ ^ 20 / 4) := by gcongr
    _ = S⁻¹ ^ 19 / 4 := by field_simp
    _ ≤ _ := by linarith [pow_pos (inv_pos.2 (by linarith : (0 : ℝ) < S)) 19]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Splitting each profile into its minimum with a threshold and its truncated remainder preserves admissibility under the doubled cardinality bound. -/
theorem admissible_profiles_split_at {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · rintro (α | α) <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := (h1 P hP).1 α
    exacts [⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => funext fun μ => by simp [hz i hi]⟩,
      ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => funext fun μ => by simp [hz i hi]⟩]
  · rintro (α | α) i μ <;> refine le_trans ?_ ((h1 P hP).2 α i μ) <;> simp
  · rw [Fintype.card_sum, Nat.cast_add]
    linarith

end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds

theorem integral_slope_bound_of_unit_grid {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (h : HasSlopeGrid z 1 R) :
    PolynomialFiltrations.IsBoundedIntegralFiltration z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem bounded_slope_radius_nonneg_of_mass_one {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) :
    0 ≤ R := by
  by_contra hR
  have e : (⊥ : L) = ⊤ := (h.2 (-R) (by linarith)).symm.trans h.1
  rw [totalValuation, ← e, NormalizedCompleteValuedLattice.val_bot] at hm
  norm_num at hm

theorem defect_div_prime_weight_le_third {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have h12 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  calc X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
    _ ≤ 1 / S / 3 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h12 (pow_pos (by linarith : (0 : ℝ) < S) 8).le]
    _ ≤ δ / 3 := by gcongr

end RoundedConvolutionBounds

end
section

theorem initial_indicator_profile_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : initialIndicatorProfile j I m μ ≤ 1 := by
  unfold initialIndicatorProfile
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem bounded_decreasing_step_profile {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : IsBoundedDecreasingDigitProfile n (initialIndicatorProfile j I) := by
  refine ⟨fun m => ?_, ⟨1, initial_indicator_profile_le_one j I⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> unfold initialIndicatorProfile <;> split_ifs <;>
    first | omega | exact measurable_one.indicator hI | exact measurable_const | simp

theorem initial_indicator_zero_length (I : Set ℝ) : initialIndicatorProfile 0 I = 0 := by
  funext m
  simp [initialIndicatorProfile]

namespace IndicatorLiftBounds

def exponentFinsupp (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_lift_exponent (c : ℕ) : 1 ≤ exponentFinsupp c := by
  unfold exponentFinsupp; nlinarith [Nat.zero_le c]

theorem pow_le_pow_of_mul_exponents_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem two_mul_pow_le_of_lt_exponent {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k :=
  (mul_le_mul_of_nonneg_right hx (by positivity)).trans (by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) h)

structure DivisorFiltrationData (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ exponentFinsupp c ≤ lam
  scaled_lambda_lt_lower : 0.96 * lam < lo
  lower_endpoint_lt_upper : lo < hi
  hi_lt : hi < 1.09 * lam
  lambda_le_exp_time : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace DivisorFiltrationData

variable {c : ℕ} {T lam lo hi S : ℝ} (h : DivisorFiltrationData c T lam lo hi S)
include h

theorem one_le_lift_time : 1 ≤ T := by linarith [h.two_le]

theorem time_le_window_lambda : T ≤ lam :=
  (le_self_pow₀ h.one_le_lift_time (by unfold exponentFinsupp; positivity)).trans h.pow_le

theorem two_le_window_lambda : 2 ≤ lam := h.two_le.trans h.time_le_window_lambda

theorem lower_endpoint_pos_and_le_upper : 0 < lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_lower_endpoint : 1 ≤ lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_window_lambda]

theorem one_le_upper_endpoint : 1 ≤ hi := by linarith [h.one_le_lower_endpoint, h.lower_endpoint_lt_upper]

theorem star_norm_le_prime_sub_one_mul : S ≤ T ^ (9 * (c + 1)) := by
  have := pow_le_pow_left₀ (by norm_num) h.two_le 7
  rw [h.scale, pow_mul]
  gcongr
  nlinarith

theorem hundred_mul_time_sq_le_lift_scale : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem one_le_lift_scale : 1 ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem time_le_lift_scale : T ≤ S := by nlinarith [h.hundred_mul_time_sq_le_lift_scale, h.two_le]

theorem upper_mul_scale_le_lambda_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul (h.star_norm_le_prime_sub_one_mul.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_window_lambda _))
    (by nlinarith [h.hi_lt, h.two_le_window_lambda]) (by linarith [h.one_le_upper_endpoint]) (pow_nonneg (by linarith [h.two_le_window_lambda]) _)

theorem one_le_upper_mul_scale : 1 ≤ hi * S := by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]

theorem growth_pow_thousand_le_lambda_pow : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ exponentFinsupp c := by
  rw [← pow_mul]
  exact pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale]) h.upper_mul_scale_le_lambda_pow
    (by unfold exponentFinsupp; nlinarith)

theorem scale_pow_fifty_le_upper_scale_pow : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.one_le_lift_scale]) (by nlinarith [h.one_le_upper_endpoint, h.one_le_lift_scale]) 50

theorem slope_range_control : (S * hi / lo) ^ c ≤ lo := by
  have h4 := two_mul_pow_le_of_lt_exponent h.two_le (show (9 * (c + 1) + 1) * c + 1 ≤ exponentFinsupp c by unfold exponentFinsupp; nlinarith)
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lower_endpoint_pos_and_le_upper]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [h.hi_lt, h.scaled_lambda_lt_lower, h.two_le_window_lambda] : hi ≤ 2 * lo) (by linarith [h.one_le_lift_scale] : (0 : ℝ) ≤ S)]
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.star_norm_le_prime_sub_one_mul, h.two_le, pow_nonneg (by linarith [h.two_le] : (0 : ℝ) ≤ T) (9 * (c + 1))]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.one_le_lift_scale]) (by linarith [h.one_le_upper_endpoint])) h.lower_endpoint_pos_and_le_upper.le
  linarith [h.scaled_lambda_lt_lower, h.pow_le, h.two_le_window_lambda, pow_le_pow_of_mul_exponents_le (k := c) h.one_le_lift_time h0 (h1.trans h2) le_rfl]

theorem twice_upper_scale_pow_le_lambda_pow : 2 * (hi * S) ^ c ≤ lam ^ exponentFinsupp c :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_mul_exponents_le (by linarith [h.two_le_window_lambda]) (by linarith [h.one_le_upper_mul_scale])
    h.upper_mul_scale_le_lambda_pow le_rfl) zero_le_two).trans (two_mul_pow_le_of_lt_exponent h.two_le_window_lambda (by unfold exponentFinsupp; nlinarith))

theorem upper_scale_pow_le_lambda_pow : (hi * S) ^ c ≤ lam ^ exponentFinsupp c := by
  linarith [h.twice_upper_scale_pow_le_lambda_pow, pow_nonneg (by linarith [h.one_le_upper_mul_scale] : (0 : ℝ) ≤ hi * S) c]

theorem four_scale_pow_le_lambda_pow : 4 * S ^ 20 ≤ lam ^ exponentFinsupp c := by
  have h3 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 20 + 1 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp; nlinarith)
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 20))
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (le_refl (9 * (c + 1) * 20 + 1))
  linarith [h.pow_le, le_self_pow₀ (by linarith [h.two_le_window_lambda] : 1 ≤ lam) (by unfold exponentFinsupp; positivity : exponentFinsupp c ≠ 0)]

theorem scale_cube_add_one_le_time_pow : S ^ 3 + 1 ≤ T ^ exponentFinsupp c := by
  linarith [pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 3)),
    one_le_pow₀ (n := 3) h.one_le_lift_scale, two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 3 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp; nlinarith)]

theorem base_pow_le_lift_scale : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem total_degree_cost_le : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ exponentFinsupp c := by
  have h2 := two_mul_pow_le_of_lt_exponent h.two_le (show 9 * (c + 1) * 30 + 1 ≤ exponentFinsupp c by unfold exponentFinsupp; nlinarith)
  have h1 := pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale]) h.star_norm_le_prime_sub_one_mul (le_refl (9 * (c + 1) * 30))
  have hS0 : 0 ≤ S ^ 30 := pow_nonneg (by linarith [h.one_le_lift_scale]) 30
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.base_pow_le_lift_scale.trans (le_self_pow₀ h.one_le_lift_scale (by norm_num))) (by linarith [h.one_le_upper_endpoint])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ exponentFinsupp c := mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.two_le_window_lambda])
  nlinarith [h.two_le_window_lambda]

theorem indicator_cost_le_growth : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.base_pow_le_lift_scale (by linarith [h.one_le_upper_endpoint])).trans
    (le_self_pow₀ h.one_le_upper_mul_scale (by norm_num))

theorem log_lambda_le_time : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_window_lambda])).2 h.lambda_le_exp_time

theorem ten_pow_five_le_time : 10 ^ 5 ≤ T := by
  have h3 : (exponentFinsupp c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) ((pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le)
  have h4 : (10 : ℝ) ^ 6 ≤ exponentFinsupp c := by exact_mod_cast Nat.le_mul_of_pos_right (10 ^ 6) (by positivity : 0 < (c + 1) ^ 2)
  nlinarith [h.log_lambda_le_time, Real.log_two_gt_d9]

theorem log_growth_le_lift_scale : Real.log ((hi * S) ^ 50) ≤ S := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hS := h.hundred_mul_time_sq_le_lift_scale
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_upper_endpoint]) (by linarith [h.one_le_lift_scale])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_upper_endpoint]) (by linarith [h.hi_lt, h.two_le_window_lambda])
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_window_lambda])] at e
    linarith [h.log_lambda_le_time, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.one_le_lift_scale]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 hLargeTComparison) (by linarith : (0 : ℝ) ≤ T)]

theorem four_entropy_error_le_half_inv : 4 * entropyMismatchRadius (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have hLargeTComparison := h.ten_pow_five_le_time
  have hTargetNonzero : 0 < T := by linarith
  unfold entropyMismatchRadius
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hTargetNonzero.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hFirstDerivedBound : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have hSecondDerivedBound : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [hFirstDerivedBound, hSecondDerivedBound]
    have hTerminalRelation : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem matrix_defect_le_complement : matrixDefectLogSum S ≤ (T ^ 4)⁻¹ := by
  unfold matrixDefectLogSum
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (by linarith [h.two_le]) 4) ((pow_le_pow_left₀ (by linarith [h.two_le]) h.time_le_lift_scale 4).trans (pow_le_pow_right₀ h.one_le_lift_scale (by norm_num)))

theorem inv_fourth_pow_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_time_pow_le_inv_scale_pow : (T ^ exponentFinsupp c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.one_le_lift_scale]) c) (pow_le_pow_of_mul_exponents_le h.one_le_lift_time (by linarith [h.one_le_lift_scale])
    h.star_norm_le_prime_sub_one_mul (by unfold exponentFinsupp; nlinarith))

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone

theorem r5_coe {γ e N i μ} : (geometricIteration γ e N i μ : ℝ) = AdjacentProfileAveraging.geometricIteration (γ μ) e N i :=
  Real.coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)

namespace IntervalProfileBounds

theorem admissible_const_unit_profile {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem theta_iterate_le_count_div_four {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (geometricIteration γ e N i μ : ℝ) ≤ N / 4 :=
  (r5_coe ..).trans_le (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)

/-- A measurable theta profile with the given input bound and vanishing tail is a bounded decreasing digit profile. -/
theorem bounded_theta_profile_of_vanish {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, geometricIteration γ e N i μ = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  ⟨fun i => (AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e N i).real_toNNReal,
    ⟨((N : ℝ) / 4).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (AdjacentProfileAveraging.theta_iterate_antitone he N i.le_succ), fun i hi => funext (hz i hi)⟩

theorem order_mul_log_prime_le_of_shift_data {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : ShiftData ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => by
  have h0 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by exact_mod_cast P.2.pos) n
  rw [← Real.log_pow]
  exact (Real.log_le_log h0 (by nlinarith [(hq ()).2 P hP, one_le_pow₀ (n := 20) hS])).trans (hq ()).1

/-- Composition with a measurable monotone function fixing zero preserves bounded decreasing digit profiles. -/
theorem bounded_profile_comp_monotone {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (hThresholdSetsMeasurable : Measurable F) : IsBoundedDecreasingDigitProfile n (fun i μ => F (a i μ)) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  ⟨fun i => hThresholdSetsMeasurable.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => funext fun μ => by simp [hz i hi, hF0]⟩

theorem bounded_decreasing_digit_profile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) :
    IsBoundedDecreasingDigitProfile n (fun i μ => a i μ + b i μ) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  let ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => funext fun μ => by simp [hz i hi, hz' i hi]⟩

theorem bounded_initial_indicator_ioc (j : ℕ) (lo hi : ℝ) : IsBoundedDecreasingDigitProfile j (initialIndicatorProfile j (Set.Ioc lo hi)) :=
  bounded_decreasing_step_profile le_rfl measurableSet_Ioc

end IntervalProfileBounds

namespace ThetaIterationBounds

theorem step_weight_le_one2 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  linarith [min_le_left (1 : ℝ) (max μ 0 / t), div_nonneg (le_max_right μ 0) hl.le]

theorem measurable_step_weight (t lam : ℝ) : Measurable (adjacentProfileIncrement t lam) := by
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  fun_prop

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : IsBoundedDecreasingDigitProfile m (geometricIteration γ (1 / (2 * (B : ℝ))) r) :=
  IntervalProfileBounds.bounded_theta_profile_of_vanish hDigitWeightMeasurable hγ (by positivity) fun i hi μ => by
    simp only [geometricIteration, AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (hγ μ) hB r (hm.trans hi), Real.toNNReal_zero]

theorem theta_profile_le_quarter_iterations {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ r / 4 :=
  IntervalProfileBounds.theta_iterate_le_count_div_four hγ he r i μ

theorem theta_profile_le_succ_add_pos_part (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (geometricIteration γ e r i μ : ℝ) ≤ geometricIteration γ e r (i + 1) μ + max (γ μ) 0 :=by
  simp only [r5_coe]; exact AdjacentProfileAveraging.theta_iterate_le_succ_add_shift he r i

/-- The iterated profile is Lipschitz in the logarithmic coordinate with constant half the iteration count. -/
theorem theta_profile_log_lipschitz {t lam : ℝ} (ht : 0 < t) (hRepresentativeConstraint : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(geometricIteration (adjacentProfileIncrement t lam) e r i μ : ℝ) - geometricIteration (adjacentProfileIncrement t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| :=by
  have hg : ∀ x, 0 < x → adjacentProfileIncrement t lam x = coordinateRenaming.valuationFiltrationPairingSum t lam x := fun x hx => by
    unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio coordinateRenaming.valuationFiltrationPairingSum
    rw [max_eq_left hx.le]; ring
  simp only [r5_coe]
  refine (AdjacentProfileAveraging.abs_theta_iterate_sub_le_shift he r i).trans ?_
  rw [hg μ hμ, hg μ' hμ']
  nlinarith [coordinateRenaming.pairing_pos_part_log_lipschitz ht hRepresentativeConstraint hμ hμ', (by positivity : (0 : ℝ) ≤ r)]

/-- The indexed weight and its equivalent step parameterization give the same iterated theta profile. -/
theorem theta_profile_eq_of_step_div {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    geometricIteration (triangularSlopeExpression k lam) e N = geometricIteration (adjacentProfileIncrement (lam / k) ((k : ℝ) * (lam / k))) e N :=by
  funext i μ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [geometricIteration, triangularSlopeExpression, adjacentProfileIncrement, cappedScaleRatio, positiveScaleRatio]
  rcases le_or_gt 0 μ with hμ | hμ
  · rw [max_eq_left hμ, mul_div_cancel₀ lam (by positivity), div_div_eq_mul_div]; ring_nf
  · have : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
    rw [max_eq_right hμ.le, AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by linarith [min_le_right 1 (μ * k / lam), mul_div_assoc 2 μ lam]) he,
      AdjacentProfileAveraging.theta_iterate_eq_zero_of_shift_nonpos (by simp) he]

theorem theta_iterate_zero (γ : ℝ → ℝ) (e : ℝ) : geometricIteration γ e 0 = 0 := by
  funext i μ
  simp [geometricIteration, AdjacentProfileAveraging.geometricIteration]

theorem log_enlarged_window_le {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (hDigitCountMulLogYLe : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (hTwentyLogScaleLeZ : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z :=by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 := Real.log_two_lt_d9
  have P := mul_nonneg (sub_nonneg.2 h6) (Real.log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast hY))
  have hC := Real.log_le_log (by positivity) (show ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 by
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity), one_le_pow₀ (n := 20) hS])
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at hC
  push_cast at hC ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rcases max_cases (q : ℝ) ((2 * Y) ^ (n + 6)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left l2.le n.cast_nonneg]

end ThetaIterationBounds

theorem r5_win {x B C : ℝ} (hB : B ≤ 1) (hC : C ≤ 1) :
    max (min (4 * x) 1 + B + C - 2) 0 = max (min (4 * max x 0) 1 + B + C - 2) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, max_eq_right, max_eq_right] <;> linarith [min_le_left (4 * x) 1, min_le_left (4 * 0 : ℝ) 1]

/-- The theta window formula is unchanged by taking the positive part of its first profile difference before clipping. -/
theorem coordinateRenaming.theta_window_eq_pos_part_form (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL : ℝ) (i : ℕ) (μ : ℝ) :
    coordinateRenaming.thetaWindowProfile j de e dualComponentData heightLambda upperCutoffStep upperCutoffLambda projectiveTransportWitness lL i μ =
      max (min (4 * max (AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum dualComponentData heightLambda μ) e ((4 * j + 2) ^ 3) i - AdjacentProfileAveraging.geometricIteration 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum upperCutoffStep upperCutoffLambda μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * AdjacentProfileAveraging.geometricIteration (coordinateRenaming.valuationFiltrationPairingSum projectiveTransportWitness lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 :=
  r5_win (min_le_right _ _) (min_le_right _ _)

end

private theorem initial_indicator_profile_apply (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    initialIndicatorProfile j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold initialIndicatorProfile
  split_ifs <;> rfl

/-- A sum of successive differences weighted by initial segment indicators telescopes to the difference at the initial and terminal indices. -/
private theorem sum_weighted_tsub_eq_tsub_max {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · simp only [show ¬ m < k + 1 by omega, ↓reduceIte, max_eq_left h.le, max_eq_left (show k + 1 ≤ m by omega)]
      simp
    · simp only [show m < k + 1 by omega, ↓reduceIte, max_eq_right h, max_eq_right (show m ≤ k + 1 by omega), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

/-- A decreasing profile constant on grid cells decomposes into initial digit indicators weighted by successive profile differences at the right endpoints. -/
theorem IsScaledIntegral.IsLogGridStepProfile.eq_sum_initial_indicator_profiles {g : IsScaledIntegral} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hg : g.IsLogGridStepProfile a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        initialIndicatorProfile (p.2 + 1) (g.encodedInput p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have rayClassCharacterData : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * initialIndicatorProfile (j + 1) (g.encodedInput i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [initial_indicator_profile_apply, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl rayClassCharacterData, sum_weighted_tsub_eq_tsub_max (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R
          ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [g.log_step_pos])) g.base_scale_pos, le_rfl⟩]
      simp [ha.2.2.2 _ (le_max_right m n)]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [initial_indicator_profile_apply, Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hi) hμ)]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [initial_indicator_profile_apply, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

section

/-- The first theta iterate is the single-level profile given by the clipped and rescaled positive input. -/
theorem theta_first_iterate_eq_single_level (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    geometricIteration γ e 1 = singleLevelDigitProfile fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  funext i μ
  cases i <;> simp [geometricIteration, singleLevelDigitProfile, AdjacentProfileAveraging.geometricIteration, AdjacentProfileAveraging.thetaSeries, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.forwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, max_eq_right (neg_nonpos.mpr he)]

theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hWeightUniformBound : ∀ μ, (g μ : ℝ) ≤ M) (hWeightBoundLeScale : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun (_ : Nat.Primes) (_ : Unit) => singleLevelDigitProfile g) := by
  unfold HasBoundedPrimeDigitProfiles IsBoundedDecreasingDigitProfile
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩ <;> simp only [singleLevelDigitProfile]
  · split_ifs; exacts [hg, measurable_const]
  · split_ifs; exacts [NNReal.coe_le_coe.mp (hWeightUniformBound μ), zero_le]
  · simp
  · simp [show m ≠ 0 by omega]
  · split_ifs; exacts [(hWeightUniformBound μ).trans hWeightBoundLeScale, by simp; linarith]

/-- The first theta weight is measurable, bounded above by one quarter and bounded below by one sixteenth on the specified window. -/
theorem first_theta_weight_bounds_on_window {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  refine ⟨by unfold triangularSlopeExpression; fun_prop, fun μ => ?_, fun μ hμ => ?_⟩ <;>
    rw [Real.coe_toNNReal _ (by positivity)]
  · have : triangularSlopeExpression k (8 * l) μ ≤ 1 := by
      have e : μ * k / (8 * l) = μ / (8 * l) * k := by ring
      have e2 : 2 * μ / (8 * l) = 2 * (μ / (8 * l)) := by ring
      unfold triangularSlopeExpression
      rw [e, e2]
      rcases le_or_gt 0 μ with hμ | hμ
      · nlinarith [min_le_left 1 (μ / (8 * l) * k), div_nonneg hμ (by positivity : (0 : ℝ) ≤ 8 * l)]
      · nlinarith [min_le_right 1 (μ / (8 * l) * k), div_neg_of_neg_of_pos hμ (by positivity : (0 : ℝ) < 8 * l)]
    calc _ ≤ max (max (1 : ℝ) 0 / 2 - 1 / 8) 0 / 2 := by gcongr
      _ ≤ 1 / 4 := by norm_num [max_def]
  · obtain ⟨h1, h2⟩ := hμ
    have : min 1 (μ * k / (8 * l)) = 1 := min_eq_left (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)])
    have : 2 * μ / (8 * l) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have : 1 / 2 ≤ triangularSlopeExpression k (8 * l) μ := by unfold triangularSlopeExpression; linarith
    calc (1 : ℝ) / 16 ≤ max (max (1 / 2 : ℝ) 0 / 2 - 1 / 8) 0 / 2 := by norm_num [max_def]
      _ ≤ _ := by gcongr

/-- A sufficiently large window scale permits a count satisfying the lower size and step separation requirements. -/
theorem exists_count_of_large_window_scale {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hc : 1 ≤ S ^ c := one_le_pow₀ hS1
  have hk1 : (⌊S ^ (c + 1)⌋₊ : ℝ) ≤ S ^ (c + 1) := Nat.floor_le (by positivity)
  have hk : 99 * S ^ c < ⌊S ^ (c + 1)⌋₊ := by
    linarith [Nat.lt_floor_add_one (S ^ (c + 1)), mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ S ^ c), pow_succ S c]
  refine ⟨⌊S ^ (c + 1)⌋₊, by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  calc ((⌊S ^ (c + 1)⌋₊ : ℝ) * S) ^ c * ⌊S ^ (c + 1)⌋₊ ≤ (S ^ (c + 1) * S) ^ c * S ^ (c + 1) := by gcongr
    _ = S ^ (c * c + 3 * c + 1) := by ring
    _ ≤ 8 * l := by
      linarith [(pow_le_pow_right₀ hS1 (by nlinarith : c * c + 3 * c + 1 ≤ c * c + 4 * c + 40)).trans hl,
        (by positivity : (0 : ℝ) ≤ S ^ (c * c + 3 * c + 1))]

/-- The amplified single-level construction has degree cost bounded by both the growth parameter and the enlarged logarithmic power. -/
theorem single_level_degree_cost_bounds {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (hDualCompSum : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (hWindowLengthBound : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hp : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have hl0 : 40000 ≤ l := by linarith [hp 1 (by omega), pow_one S]
  have hL1 : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have h1 : 12800 * L ^ (c + 1) ≤ l :=
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := by gcongr <;> nlinarith
      _ = S ^ (c + 3) := by ring
      _ ≤ l := hp _ (by nlinarith)
  have h2 : 4 * S ^ 30 ≤ l :=
    calc 4 * S ^ 30 ≤ S * S ^ 30 := by gcongr; linarith
      _ = S ^ 31 := by ring
      _ ≤ l := hp _ (by nlinarith)
  have h3 : 16384 * L ^ (c + 1) ≤ L ^ (c * c + 4 * c + 40) :=
    calc 16384 * L ^ (c + 1) = 2 ^ 14 * L ^ (c + 1) := by norm_num
      _ ≤ L ^ 14 * L ^ (c + 1) := by gcongr
      _ = L ^ (c + 15) := by ring
      _ ≤ L ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
  have hl1 : (0 : ℝ) ≤ l := by linarith
  have h4 : (2 : ℝ) ≤ l * l := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ l * l)
  have h6 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ l) hl1
  have h7 := mul_le_mul_of_nonneg_left h1 hl1
  have h8 := mul_le_mul_of_nonneg_left h3 hl1
  have h9 := mul_le_mul_of_nonneg_left hL1 hl1
  exact ⟨by linarith, by linarith⟩

/-- A common enlarged modulus satisfies the shift conditions through order thirteen, the required separation bounds and a logarithmic size bound. -/
theorem exists_shift_modulus_through_thirteen {ω : PrimeWeightDistribution} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (hIntegralComparisonOrInputBound : Real.log S ≤ L) (hDualCompSum : 100 * L ≤ S) (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hLogYUpper : Real.log Y ≤ L)
    (hSupportedPrimesLeTwiceY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (hMismatchOrLogBound : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, ShiftData ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hY : (1 : ℝ) ≤ 2 * Y := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT := Nat.le_ceil S
  have hT2 : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)]
  have hA : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith [one_le_pow₀ (n := 13) hY]
  have hB : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 := (pow_le_pow_right₀ hS1 (by norm_num)).trans (pow_le_pow_left₀ (by positivity) hT 40)
  have hPY : ∀ P ∈ ω.S, ∀ m ≤ 13, ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 := fun P hP m hm =>
    (pow_le_pow_left₀ (by positivity) (hSupportedPrimesLeTwiceY P hP) m).trans (pow_le_pow_right₀ hY hm)
  have hlog : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.log_le_log (by positivity) hT2
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
    push_cast
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) :=
    ⟨q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40), by push_cast; ring⟩
  have hQ0 : (0 : ℝ) < Q := by rw [hQ]; positivity
  have hZ : (0 : ℝ) ≤ (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by positivity
  refine ⟨Q, (Nat.cast_pos.mp hQ0).ne', fun m hm α => ⟨by rw [hQ]; linarith, fun P hP => ?_⟩, fun P hP => ?_,
    ?_, by rw [hQ]; exact hlog⟩ <;> rw [hQ]
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    linarith [mul_le_mul (hPY P hP m hm) hB (by positivity) (by positivity)]
  · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hq)
    linarith [mul_le_mul (hPY P hP 1 (by norm_num)) (pow_le_pow_left₀ (by positivity) hT 40) (by positivity) (by positivity)]
  · exact mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_left (by positivity) hA)) (by positivity)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- The special fiber single-digit filtration is transported through the core level slice map. -/
def singleDigitFiberSlice (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration γ e)

end ShuktaAnalyticData

/-- The weight is reduced by the nonnegative input divided by the count, with half the original weight as a lower bound. -/
def dampedDigitWeight (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

theorem bounded_grid_mono_range {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R S : ℝ} (h : IsBoundedGridFiltration y δ R) (hRS : R ≤ S) :
    IsBoundedGridFiltration y δ S := by
  unfold IsBoundedGridFiltration at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem zero_bounded_grid_filtration {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ} (hδ : 0 < δ) : IsBoundedGridFiltration (0 : ValuedFiltration L) δ 0 := by
  unfold IsBoundedGridFiltration
  refine ⟨fun a => ?_, by simp [ValuedFiltration.zero_filtration_step], fun a ha => by simp [ValuedFiltration.zero_filtration_step, not_le.2 ha]⟩
  simp [ValuedFiltration.zero_filtration_step, mul_nonpos_iff, div_nonpos_iff, Int.ceil_le, hδ, hδ.le, not_le.2 hδ]

theorem mean_zero_filtration {L : Type} [NormalizedCompleteValuedLattice L] : (0 : ValuedFiltration L).slopeMoment = 0 := by
  have h := ValuedFiltration.slope_moment_box_add (0 : ValuedFiltration L) 0
  rw [Shukta.MetricCone.box_zero_right] at h
  linarith

/-- The multiplicative grid ratio at an index is the exponential of that index times the logarithmic spacing. -/
def IsScaledIntegral.gridRatioPower (g : IsScaledIntegral) (L : ℕ) : ℝ := Real.exp (L * g.η)

/-- The endpoint at a grid index is the base scale multiplied by the corresponding exponential ratio. -/
def IsScaledIntegral.gridEndpoint (g : IsScaledIntegral) (L : ℕ) : ℝ := g.β * g.gridRatioPower L

end

section
open ShuktaAnalysis.StepBoxUnion

/-- Returns the step-box band upper index m / 4 - 1. -/
def stepBandLimit (m : ℕ) : ℕ := m / 4 - 1

/-- Computes the base step-box gadget height at scale parameter 1/(2k) for band index a. -/
def initialStepBoxHeight (m A k a : ℕ) : ℕ := exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A a) (1 / (2 * k))

/-- Defines the piecewise step-box height profile on the exponential grid. -/
def stepBoxProfile (g : IsScaledIntegral) (L m A k : ℕ) (wd r : ℝ) (tileEnd a i : ℕ) : ℕ :=
  if i < L then initialStepBoxHeight m A k a
  else if i < tileEnd then
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

/-- Evaluates the normalized depth ratio at parameter mu scaled by r * wd. -/
def scaledDepthRatio (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (boxScale (stepBandLimit m)) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

/-- Packages parameter inequalities ensuring valid step-box union tiling and scale bounds. -/
structure StepBoxUnionParams (g : IsScaledIntegral) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA tileEnd : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  one_le_tile_count : 1 ≤ A
  mesh_le_tile_count : m ≤ A
  one_le_lower_index : 1 ≤ L
  mesh_mul_step_le_one : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  scale_parameter_pos : 0 < wd
  scale_factor_mem_Icc : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  lower_scale_ratio_ge : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.gridEndpoint L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (tileEnd α * g.η)
  lower_level_le : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma band_capacity_le_mesh {m : ℕ} (hm : 12 ≤ m) : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
  have : boxScale (stepBandLimit m) ≤ m := by unfold boxScale stepBandLimit; omega
  exact_mod_cast this

private lemma one_le_band_capacity (B₁ : ℕ) : (1 : ℝ) ≤ boxScale B₁ := by
  have : 1 ≤ boxScale B₁ := by unfold boxScale; omega
  exact_mod_cast this

private lemma band_offset_nonneg (B₁ A a : ℕ) : 0 ≤ depthGridThreshold B₁ A a := by
  unfold depthGridThreshold profileHeightBound; positivity

private lemma band_offset_mono (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    depthGridThreshold B₁ A a ≤ depthGridThreshold B₁ A b := by
  unfold depthGridThreshold profileHeightBound; gcongr

private lemma level_extension_gadget_antitone_shift (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    exists_level_extension_gadget B₁ c' μ ≤ exists_level_extension_gadget B₁ c μ := by
  unfold exists_level_extension_gadget boxSuperlevelCount
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma scaled_exp_mono (g : IsScaledIntegral) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.log_step_pos.le)) g.base_scale_pos.le

private lemma level_gadget_le_initial_height (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ≤ initialStepBoxHeight m A k a := by
  unfold initialStepBoxHeight
  exact (level_extension_gadget_antitone_shift _ (band_offset_mono _ _ (Nat.le_succ a)) y).trans
    (padded_count_antitone_mu _ _ hy)

/-- Shows that the step-box height profile is antitone in the grid index. -/
theorem StepBoxProfile.step_box_profile_antitone {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (stepBoxProfile g L m A k wd (r α) (tileEnd α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1]) h.scale_parameter_pos
  intro i j hij
  simp only [stepBoxProfile]
  split_ifs <;> first | omega | exact level_gadget_le_initial_height _ _ _ _ ((h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right (scaled_exp_mono g (by exact_mod_cast not_lt.mp ‹¬j < L›)) hr.le)) | exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right (scaled_exp_mono g (by exact_mod_cast hij)) hr.le)

/-- Approximates the level-extension gadget by depth divided by y up to an additive error of 6. -/
private lemma level_gadget_approx_depth_div {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y ≤
        exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y ∧
      (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) y : ℝ) ≤
        depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) y / y + 6 := by
  have hB : 2 ≤ stepBandLimit m := by unfold stepBandLimit; omega
  have h1 := depth_le_mul_padded_count hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  have h2 := mul_padded_count_le_depth_add_six hB (band_offset_nonneg (stepBandLimit m) A (a + 1)) hy
  exact ⟨by rw [div_le_iff₀ hy]; linarith, by rw [← sub_le_iff_le_add, le_div_iff₀ hy]; linarith⟩

/-- Constructs the equivariant limit data associated with the step-box profile at indices alpha and a. -/
def stepBoxLimitData {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}
    (h : StepBoxUnionParams g L m A k wd r iA tileEnd) (α a : ℕ) (hα : α < A) : EquivariantLimitData g L where
  rankProfile := stepBoxProfile g L m A k wd (r α) (tileEnd α) a
  anti := StepBoxProfile.step_box_profile_antitone h hα a
  flat := by
    intro i hi
    have := h.one_le_lower_index
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold stepBoxProfile
    split_ifs <;> first | rfl | omega

variable {g : IsScaledIntegral} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ} (h : StepBoxUnionParams g L m A k wd r iA tileEnd)
include h

private lemma scaled_ratio_pos_and_ge {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hrw := mul_pos (by linarith [(h.scale_factor_mem_Icc α hα).1] : 0 < r α) h.scale_parameter_pos
  exact ⟨hrw, (mul_pos g.base_scale_pos (Real.exp_pos _)).trans_le hμ,
    (h.lower_scale_ratio_ge α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem step_box_limit_data_height_eq {α : ℕ} (hα : α < A) (a : ℕ) : (stepBoxLimitData h α a hα).n = initialStepBoxHeight m A k a := by
  have := h.one_le_lower_index
  show stepBoxProfile g L m A k wd (r α) (tileEnd α) a 0 = _
  unfold stepBoxProfile
  split_ifs <;> first | rfl | omega

theorem step_box_profile_eq_one_on_tile {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tileEnd α) :
    stepBoxProfile g L m A k wd (r α) (tileEnd α) a i = 1 := by
  have := h.tiles α hα
  have hCutoffComparison := (h.scale_factor_mem_Icc α hα).2
  have hr0 : 0 < r α := by linarith [(h.scale_factor_mem_Icc α hα).1]
  have hTransportedMembership := h.scale_parameter_pos
  have hmw := band_capacity_le_mesh h.m_ge
  have := (h.lower_level_le α hα).trans (scaled_exp_mono g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  unfold stepBoxProfile
  simp only [show ¬ i < L by omega, hi', ↓reduceIte]
  apply padded_count_eq_one_of_mu_ge (band_offset_nonneg _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 hTransportedMembership)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le hTransportedMembership.le),
    mul_nonneg (sub_nonneg.2 hCutoffComparison) (mul_nonneg hTransportedMembership.le (Nat.cast_nonneg (α := ℝ) m))]

theorem initial_step_box_height_le_two_mul (a : ℕ) (ha : a < A) : initialStepBoxHeight m A k a ≤ 2 * m := by
  have := h.k_pos
  have := fiber_step_budget_le_node_budget (B₁ := stepBandLimit m) (band_offset_nonneg (stepBandLimit m) A a)
    (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ)))
  have := band_capacity_le_mesh h.m_ge
  have : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (initialStepBoxHeight m A k a : ℝ) ≤ 2 * m := by unfold initialStepBoxHeight; linarith
  exact_mod_cast this

theorem measurable_scaled_depth_ratio (α a : ℕ) : Measurable (scaledDepthRatio m A wd (r α) a) := by
  have hmono : Monotone (depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))) :=
    depth_monotone_mu (by linarith [one_le_band_capacity (stepBandLimit m)]) (band_offset_nonneg _ _ _)
  have hWeightedIntegrandEstimate : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp hWeightedIntegrandEstimate).div hWeightedIntegrandEstimate

/-- Bounds the scaled depth ratio between zero and min(m, m * wd / mu). -/
theorem scaled_depth_ratio_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ) :
    0 ≤ scaledDepthRatio m A wd (r α) a μ ∧ scaledDepthRatio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have hCutoffComparison := (h.scale_factor_mem_Icc α hα).2
  have hTransportedMembership := h.scale_parameter_pos
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := band_capacity_le_mesh h.m_ge
  have hBandCapGeOne := one_le_band_capacity (stepBandLimit m)
  have hDenominatorCondition : 0 ≤ depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have hDepthIdentity := depth_le_scaled_min_div_eight (m := (boxScale (stepBandLimit m) : ℝ)) (c := depthGridThreshold (stepBandLimit m) A (a + 1))
    (by linarith) hy
  have hMinimizerCondition := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  have hRankProfileEq := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ boxScale (stepBandLimit m))
  unfold scaledDepthRatio
  generalize depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1))
    (μ / (r α * wd)) = D at hDenominatorCondition hDepthIdentity ⊢
  have hBasisRadiusFactorGeEight : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg hDenominatorCondition hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul hBasisRadiusFactorGeEight (mul_le_mul_of_nonneg_right hCutoffComparison hTransportedMembership.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 hTransportedMembership.le]

/-- Shows that the scaled depth ratio increases by at most 10 when mu increases. -/
theorem scaled_depth_ratio_almost_antitone {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : scaledDepthRatio m A wd (r α) a μ' ≤ scaledDepthRatio m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (level_gadget_approx_depth_div h.m_ge A a hy').1
  have h2 := (level_gadget_approx_depth_div h.m_ge A a hy).2
  have h3 : (exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold scaledDepthRatio
  linarith

/-- Shows that mu times the scaled depth ratio is monotone increasing above the lower grid endpoint. -/
theorem mul_scaled_depth_ratio_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * scaledDepthRatio m A wd (r α) a μ ≤ μ' * scaledDepthRatio m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := scaled_ratio_pos_and_ge h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * scaledDepthRatio m A wd (r α) a ν =
      r α * wd * depth (boxScale (stepBandLimit m) : ℝ) (depthGridThreshold (stepBandLimit m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold scaledDepthRatio
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone_mu (by linarith [one_le_band_capacity (stepBandLimit m)])
    (band_offset_nonneg _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

/-- Bounds the scaled depth ratio above by the equivariant limit profile on the active interval. -/
theorem scaled_depth_ratio_le_limit_profile {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.gridEndpoint L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    scaledDepthRatio m A wd (r α) a μ ≤ (stepBoxLimitData h α a hα).limitRankIntegrand μ := by
  classical
  obtain ⟨hrw, hμ0, hLineNormSqIneq⟩ := scaled_ratio_pos_and_ge h hα hμ
  obtain ⟨-, hTileStartLeEnd, hTK⟩ := h.tiles α hα
  have hL := h.one_le_lower_index
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (level_gadget_approx_depth_div h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (tileEnd α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have hBetaLtMu : g.β < μ := (lt_mul_of_one_lt_right g.base_scale_pos
    (Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hL) g.log_step_pos))).trans_le hμ
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨tileEnd α, htop⟩
  have hspec := Nat.find_spec hex
  have hTimeIndexBound := Nat.find_min' hex htop
  have hMinimizerCondition : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec hTimeIndexBound hMinimizerCondition
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have hUniformPointwiseBound : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (hMinimizerCondition i₀ (by omega))
  have hUniformUpperOrConvexity : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have hIndexLtGridTop : i₀ < g.K := by omega
  have hmem : μ ∈ g.encodedInput i₀ := ⟨hUniformPointwiseBound, hUniformUpperOrConvexity⟩
  have hft : (stepBoxLimitData h α a hα).limitRankIntegrand μ = (stepBoxProfile g L m A k wd (r α) (tileEnd α) a i₀ : ℝ) := by
    simp only [EquivariantLimitData.limitRankIntegrand, stepBoxLimitData, not_le.mpr hBetaLtMu, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      rw [Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hj) hmem), mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr hIndexLtGridTop) hn
  rw [hft]
  unfold scaledDepthRatio
  refine hF.trans ?_
  have hle : exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) A (a + 1)) (μ / (r α * wd)) ≤
      stepBoxProfile g L m A k wd (r α) (tileEnd α) a i₀ := by
    have IsEligiblePermMatch : i₀ < tileEnd α := by omega
    unfold stepBoxProfile
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact level_gadget_le_initial_height m A k a hLineNormSqIneq
    · simp only [hi, IsEligiblePermMatch, ↓reduceIte]
      exact padded_count_antitone_mu _ _ (div_le_div_of_nonneg_right hUniformPointwiseBound.le hrw.le)
  exact_mod_cast hle

end
