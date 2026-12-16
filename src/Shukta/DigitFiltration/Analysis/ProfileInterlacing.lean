module

public import Mathlib
import Shukta.DigitFiltration.Windows.SmallBiasCones
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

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
  rw [h.long_scale_eq_count_mul_short]
  exact mul_pos (Nat.cast_pos.2 h.k_pos) h.interval_scale_pos

private lemma adjacent_profile_increment_le_one (h : HasShiftProfileConditions t lam e S k i₀ n om) (μ : ℝ) : adjacentProfileIncrement t lam μ ≤ 1 := by
  have := div_nonneg (le_max_right μ 0) (long_scale_pos h).le
  unfold adjacentProfileIncrement cappedScaleRatio positiveScaleRatio
  grind

/-- At each positive scale, the digit profile conditions give the recurrence's pointwise hypotheses. -/
theorem pointwise_shift_conditions_of_profile (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    ShiftedProfileRecurrence.IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ :=
  ⟨h.entropy_drop_pos, h.error_le_scale_bound, le_min zero_le_one (div_nonneg (le_max_right _ _) h.interval_scale_pos.le),
    min_le_left _ _, div_pos (lt_max_of_lt_left hμ) (long_scale_pos h), fun i => (om i μ).2,
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ),
    fun i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi],
    fun i => h.profile_le_succ_add_increment i μ, h.depth_ge_cutoff_add_error_margin⟩

private lemma bounded_decreasing_integer_step {g : ℝ → ℕ → ℝ} (N : ℕ) (h : HasShiftProfileConditions t lam e S k i₀ n om)
    (hm : (Measurable fun μ => shortScaleRatio t μ) → (Measurable fun μ => longScaleRatio lam μ) →
      (∀ i, Measurable fun μ => realProfileSlice om μ i) → ∀ i, Measurable fun μ => g μ i)
    (hB : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, g μ i ≤ S + 1 + n)
    (hmono : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ i, g μ (i + 1) ≤ max (g μ i) 0)
    (hz : ∀ {μ}, IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      ∀ {i}, N ≤ i → g μ i = 0) :
    IsBoundedDecreasingDigitProfile N fun i μ => if 0 < μ then (g μ i).toNNReal else 0 := by
  obtain ⟨hA, hP, hW⟩ := measurable_shift_profile_parameters h
  refine ⟨fun i => Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm hA hP hW i).real_toNNReal
    measurable_const, ⟨(S + 1 + n).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => funext fun μ => ?_⟩ <;>
    dsimp only <;> split_ifs with hμ
  · exact Real.toNNReal_le_toNNReal (hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i)
  · simp
  · exact max_le (hmono (pointwise_shift_conditions_of_profile h hμ) i) (le_max_right _ _)
  · simp
  · simp [hz (pointwise_shift_conditions_of_profile h hμ) hi]
  simp

private lemma coe_integer_step_le_of_bound {f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ} (h : HasShiftProfileConditions t lam e S k i₀ n om) {i : ℕ} {μ : ℝ}
    (hB : IsAdmissible e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n i₀ →
      (∀ i, realProfileSlice om μ i ≤ S) → ∀ i, f e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i ≤ S + 1 + n) :
    (integerStep f t lam e om i μ : ℝ) ≤ S + n + 2 := by
  have := (om 0 μ).2.trans (h.profile_height_le_scale 0 μ)
  unfold integerStep
  split_ifs with hμ
  · exact max_le (by linarith [hB (pointwise_shift_conditions_of_profile h hμ) (h.profile_height_le_scale · μ) i]) (by positivity)
  positivity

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
      max_eq_left (by linarith), max_eq_left (by unfold c'
                                                 linarith)⟩
  grind [a']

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
  have hn := cutoff_le_total_depth (pointwise_shift_conditions_of_profile h one_pos)
  have hanti : ∀ μ, Antitone (realProfileSlice om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.prefixAggregate.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → realProfileSlice om μ i = 0 := fun μ i hi => by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi]
  have hS := fun μ i => h.profile_height_le_scale i μ
  refine ⟨⟨fun i => (measurable_backward_shift_average hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (backward_average_le_weight_bound_add_one _ (adjacent_profile_increment_le_one h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (backward_average_succ_le _ (hanti μ) i)
  · funext μ
    simp only [ShuktaAnalysis.backwardAverageProfile, Pi.zero_apply]
    rw [backward_average_zero_at_depth (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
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
  have hS := (h.profile_height_le_scale · μ)
  have hw0 := (om 0 μ).2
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
  grind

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
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by simp_all)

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
      · simp_all
      · simp at statusFlagWeight
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [evalProjectivePolynomialPair, projectiveRatio, hf]
  | coe v =>
    have hScaleIdentity : g.eval v - v * f.eval v = 0 := by
      rcases statusFlagWeight with statusFlagWeight | statusFlagWeight
      · simpa using congrArg (Polynomial.eval v) statusFlagWeight
      simp_all
    have hf : f.eval v ≠ 0 := by
      intro hNonnegOrNonzero
      obtain ⟨u, w, huw⟩ := h
      simpa [hNonnegOrNonzero, show g.eval v = 0 by simp_all] using congrArg (Polynomial.eval v) huw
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
  simp_all

open Classical in
/-- A coprime projective polynomial pair other than the identity has at most its degree plus one fixed points. -/
theorem card_fixed_points_le_pair_degree_add_one (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => evalProjectivePolynomialPair f g v = v).card ≤ polynomialPairNatDegree f g + 1 := by
  set D := polynomialPairNatDegree f g
  set q := g - f * X with hq
  have hq0 : q ≠ 0 := by positivity
  have := UniformWeightBounds.natDegree_left_le_pair_degree f g
  have := UniformWeightBounds.natDegree_right_le_pair_degree f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := fun M hM => by
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  refine (Finset.card_eq_sum_ones _).trans_le ((Finset.sum_le_sum fun v hv => ?_).trans (UniformWeightBounds.sum_projective_order_le hq0 (by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]) _))
  have hfix := (Finset.mem_filter.mp hv).2
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff D = 0 := by
      by_contra hf
      have hl : evalProjectivePolynomialPair f g OnePoint.infty = projectiveRatio (f.coeff D) (g.coeff D) := rfl
      rw [hl, projectiveRatio, if_neg hf] at hfix
      simp_all
    have : q.natDegree ≤ D := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro M hM
      obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with hc | hc
      · simp_all
      · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
    rw [UniformWeightBounds.projective_order_infty]
    omega
  | coe v =>
    have hl : evalProjectivePolynomialPair f g (v : OnePoint k) = projectiveRatio (f.eval v) (g.eval v) := rfl
    have hf : f.eval v ≠ 0 := fun h0 => by
      rw [hl, projectiveRatio, if_pos h0] at hfix
      simp_all
    rw [hl, projectiveRatio, if_neg hf, OnePoint.coe_eq_coe] at hfix
    exact (rootMultiplicity_pos hq0).2 (by simp [hq, IsRoot, ((div_eq_iff hf).mp hfix), mul_comm])

theorem fiber_identity_ne_of_pair_degree_zero {f g : k[X]} (h : IsCoprime f g) (hD : polynomialPairNatDegree f g = 0) : g ≠ f * X := by
  rintro rfl
  have := UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (n := 1) (by simpa)
  simp_all

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_frobenius_pow_eq_expand f (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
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
    rw [UniformWeightBounds.pair_degree_pow]
    exact (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos r) (by omega)).ne'
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ N) => show valuation_node_pairing_bound (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      (p : ℤ) ^ r * (projectiveVanishingOrder v (polynomialPairNatDegree f₀ g₀) (fiberEquationPolynomial v f₀ g₀) : ℤ) by
    simp 
    rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl),
      UniformWeightBounds.line_order_frobenius_pow h (by omega) r v, min_le_iff]
    grind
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
    simp_all [polynomialPairNatDegree]
  have hD : polynomialPairNatDegree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [hW]
                                                                        exact (pow_pos (Fact.out : p.Prime).pos r).ne'
  unfold projectiveDiagonalNodeScore nodePairingScore
  rw [hW]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => ?_) _
  have ho := UniformWeightBounds.line_order_le_pair_degree h.pow hD v
  zify at ho
  simp 
  rw [UniformWeightBounds.node_score_eq_min_of_ne_zero _ _ v fun hl => hD (UniformWeightBounds.pair_degree_zero_of_line_form_zero h.pow hl), hW]
  simp_all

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
    simp [polynomialPairNatDegree]
  have hO : ∀ v : OnePoint (ZMod p),
      projectiveVanishingOrder v (p ^ e) (fiberEquationPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := UniformWeightBounds.line_order_frobenius_pow hc (by simp [one_X_pair_degree_eq_one]) e v
    rwa [hW, one_X_pair_degree_eq_one, identity_fiber_vanishing_order_eq_one, mul_one] at h
  simp only [projectiveDiagonalNodeScore, nodePairingScore, id]
  rw [Finset.sum_congr rfl fun v _ => UniformWeightBounds.node_score_eq_min_of_ne_zero (a v) v v ((fun v h0 =>
    pow_ne_zero e (Fact.out : p.Prime).ne_zero (hW ▸ UniformWeightBounds.pair_degree_zero_of_line_form_zero hc.pow h0)) v), hW]
  simp_all

theorem min_reflected_eq_twice_min_sub (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  grind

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
  linarith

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
    bound
  linarith

open Classical in
/-- Extending weights by zero preserves the limit score and, when the score is positive, the limit point map. -/
theorem limit_score_and_map_extend_by_zero :
    limitScore Finset.univ (fun v => if v ∈ N then ω v else 0) = limitScore N ω ∧
      (0 < limitScore N ω → limitPointMap Finset.univ (fun v => if v ∈ N then ω v else 0) = limitPointMap N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with hω'
  have hS : ∀ e (f g : (ZMod p)[X]), projectiveDiagonalNodeScore (wt p ω' e) Finset.univ f g = projectiveDiagonalNodeScore (wt p ω e) N f g := by
    intro e f g
    simp only [projectiveDiagonalNodeScore, nodePairingScore]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · exact Finset.sum_congr rfl fun v hv => by simp [hω', wt, hv]
    · intro v _ hv
      rw [show wt p ω' e v = 0 by simp_all [wt], valuation_node_pairing_bound]
      simp
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hl, hv⟩ := maximizer_limit_spec N ω F G hFG
  obtain ⟨hl', hv'⟩ := maximizer_limit_spec Finset.univ ω' F G fun e => by
    grind [IsOptimalProjectivePolynomialPair]
  simp [hS] at hl'
  have heq := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, he'⟩ := ((hv h).and (hv' (by simp_all))).exists
  simp_all

open Classical in
/-- When the limit score exceeds the diagonal and cardinality thresholds, the total weight and score gap bound the number of fixed points. -/
theorem card_limit_fixed_le_of_score_gap (hSampleInhabitation : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (diagonalLimitScore N ω)) < limitScore N ω) :
    ((Finset.univ.filter fun v => limitPointMap N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := ScoreAsymptotics.exists_maximizer_sequence ω N
  obtain ⟨hlim, hE⟩ := maximizer_limit_spec N ω F G hFG
  simp at hδ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨e, h1, h2, h3, h4⟩ := ((hlim.eventually (lt_mem_nhds hδ.1)).and ((hlim.eventually (lt_mem_nhds hδ.2.1)).and
    (((hlim.sub ((tendsto_const_nhds (x := diagonalLimitScore N ω)).add (ScoreAsymptotics.tendsto_const_div_prime_pow (p := p) (2 * N.card)))).eventually
      (lt_mem_nhds (sub_pos.2 (by simp_all)))).and (hE (NNReal.coe_pos.1 (hx.trans hδ.1)))))).exists
  rw [← h4]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := by simp_all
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
    exact le_add_of_nonneg_of_le (by positivity) (by simp_all)
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, -, -, hev, -⟩ := exists_frobenius_root_pair hc hD
  have c1 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_card_sub_two (wt p ω e) N (r := r) hc₀ hW)
  have c2 := (Int.cast_le (R := ℝ)).2 (score_frobenius_pow_le_weight_sum (wt p ω e) N r f₀ g₀)
  push_cast [← hf, ← hg] at c1 c2
  have hpr := pow_pos hp0 r
  rw [hev]
  by_cases hX : g₀ = f₀ * X
  · subst hX
    have hD1 : polynomialPairNatDegree f₀ (f₀ * X) = 1 := by
      simpa using UniformWeightBounds.pair_degree_mul_X_pow_of_coprime (f := f₀) (n := 1) (by simp_all)
    push_cast [hD1] at c2
    have hre : r = e := by
      have a : (p : ℝ) ^ r < p ^ (e + 1) := by
        rw [pow_succ]
        nlinarith
      have b : (p : ℝ) ^ e < p ^ (r + 1) := by
        rw [pow_succ]
        nlinarith
      rw [pow_lt_pow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)] at a b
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
      · grind
      · rw [min_eq_right h]
        grind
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


open MeasureTheory

theorem log_digit_measure_univ_eq_ofReal_log : logDigitMeasure p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (Shukta.DigitFiltrations.DigitReplication.map_logDigitMeasure_log (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  simp_all

theorem is_finite_measure_log_digit_measure : IsFiniteMeasure (logDigitMeasure p) :=
  ⟨by simp⟩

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


theorem IsDigitSupportApproximation.box {η η' : ℝ} {u u' : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (hu' : IsDigitSupportApproximation I₀ η' u') :
    IsDigitSupportApproximation I₀ (η + η') (u ⊞₂ u') :=
  (dist_proj_le_dist_of_mem support_fixed_set_closed_convex _ ((fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)).1.box _
    (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u) _ (proj_mem_closed_geodesic_convex support_fixed_set_closed_convex u'))).trans
    ((MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add hu hu'))

theorem IsDigitSupportApproximation.mono {η η' : ℝ} {u : W.M.F} (hu : IsDigitSupportApproximation I₀ η u) (h : η ≤ η') : IsDigitSupportApproximation I₀ η' u :=
  le_trans hu h

variable {g : DigitRenamingGroup}

theorem partition_opposite_translated_support (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (g • digitSupportComplement W I₀) := by
  have e : g • kernelPartitionFiltration W (restrictDigitCoordinates I₀) = kernelPartitionFiltration W (restrictDigitCoordinates I₀) := by rw [smul_partitionFiltration g (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀), hg]
  unfold ValuedFiltration.IsOppositeFiltration at *
  rw [← e, ← smul_box_eq, (partition_and_support_complement_opposite (W := W) I₀), digit_smul_zero]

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
  have h2 := (FlatLocus.box_smul_opposite_cancel (by rw [MetricCone.cone_box_comm]
                                                     simp_all) hx.symm (1 / 2) e).1
  simp_all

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
  have hm := support_fixed_set_closed_convex.convex u hu u' hu' _ ht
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
  have hF : IsDeterminedBy (renameDigits g⁻¹ Z) (restrictDigitCoordinates (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by simp_all⟩)
  have hB : (DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).IsDeterminedOnBlock (renameDigits g⁻¹ Z) := by
    bound
  have hB' := DigitProbabilityLemmas.determined_on_moved_block hB g
  rw [DigitProbabilityLemmas.rename_digits_mul_inv_cancel] at hB'
  obtain ⟨I', hI'⟩ := (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀)).renameDigits g
  refine ⟨(DigitBlock.replicatedSupport (I₀ ∪ (I \ I₀))).move g, g • kernelPartitionFiltration W (restrictDigitCoordinates (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [complement_eq_partition_box_union hd, smul_box_eq]
    rfl

end
section
open CompleteCAT0Space PolynomialFiltrations
open scoped BigOperators

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {SecondLabelType : Type} [Fintype SecondLabelType]





variable {p}







end

section


section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W)


theorem level_slice_list_box_fold {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.levelSliceRel (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.core_map_zero
  | cons a l ih =>
    simp 
    rw [c.core_map_box, ih]


theorem level_slice_finset_box_sum {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i => c.levelSliceRel (u i) := level_slice_list_box_fold c s.toList u





theorem level_slice_support_complement (I : Finset RichIndex) : c.levelSliceRel (digitSupportComplement c.W' I) = digitSupportComplement W I := c.F _ (digit_complement_input_admissible I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)


end Char

end

namespace FiniteResidueProbabilities
open Shukta.DigitFiltrations.DigitProbabilityLemmas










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

theorem squared_norm_excess_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ squaredNormExcess w x := by grw [squaredNormExcess, ← positive_diagonal_score_le_limit_score]
                                                                                                 simp

theorem deleted_node_map_update_self (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    deletedNodePointMap w (Function.update x i v) i = deletedNodePointMap w x i := by unfold deletedNodePointMap
                                                                                      grind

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
    (max_lt h.1 (max_lt (by grw [hc]
                            linarith) hd))
  rw [hs] at hfix
  have hf := hfix.trans <| add_le_add_left (show _ ≤ k ^ 2 / 2 by
    rw [div_le_iff₀ (by positivity)]
    nlinarith) 1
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
    · exact (lt_min hp (coe_pos.1 (by linarith))).ne' hv
    linarith
  have hx := total_weight_le_twice_limit_fixed N ω hp
  rw [hs, sum_filtered_push_eq_index_sum] at hx
  have : S ≤ 2 * E := by simpa [E, boundaryErrorSpace, hoff, hf] using hx
  nlinarith

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem prod_update_eq_mul_erase (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := open Finset Function in by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl (by simp_all)

/-- Replacing one coordinate by an independently drawn value from its own weight distribution preserves the weighted sum. -/
theorem weighted_sum_resample_coord_eq (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := open Finset Function in by
  let f (q : (∀ j, T j) × T i) := (update q.1 i q.2, q.1 i)
  let e := Involutive.toPerm f (by intro q
                                   simp [f])
  simp_rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  rintro ⟨t, s⟩
  simp [e, Involutive.toPerm, Equiv.coe_fn_mk, f]
  left
  rw [prod_update_eq_mul_erase, ← mul_prod_erase _ _ (mem_univ i)]
  ring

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
      grind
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
  linarith

end ProjectiveNodeScores

section
open CompleteCAT0Space PolynomialFiltrations

variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]


end

section






section Lat
variable {L : Type*} [NormalizedCompleteValuedLattice L]




end Lat

instance neZeroSumElimModulus {σ σ' : Type} (q : σ → ℕ) (q' : σ' → ℕ) [∀ α, NeZero (q α)] [∀ β, NeZero (q' β)]
    (x : σ ⊕ σ') : NeZero (Sum.elim q q' x) := by
  aesop







namespace IsSplitCodimOne







variable {σ : Type} [Fintype σ] [DecidableEq σ]


end IsSplitCodimOne
end

section

namespace RoundedConvolutionBounds




end RoundedConvolutionBounds

end
section




namespace IndicatorLiftBounds






namespace DivisorFiltrationData

end DivisorFiltrationData

end IndicatorLiftBounds

open MeasureTheory
open scoped NNReal BigOperators
open Shukta Shukta.DigitFiltrations MetricCone


namespace IntervalProfileBounds





/-- Composition with a measurable monotone function fixing zero preserves bounded decreasing digit profiles. -/
theorem bounded_profile_comp_monotone {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (hThresholdSetsMeasurable : Measurable F) : IsBoundedDecreasingDigitProfile n (fun i μ => F (a i μ)) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  ⟨fun i => hThresholdSetsMeasurable.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => funext fun μ => by simp_all⟩

theorem bounded_decreasing_digit_profile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) :
    IsBoundedDecreasingDigitProfile n (fun i μ => a i μ + b i μ) :=
  let ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  let ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => funext fun μ => by simp_all⟩


end IntervalProfileBounds

namespace ThetaIterationBounds










end ThetaIterationBounds



end

private theorem initial_indicator_profile_apply (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    initialIndicatorProfile j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold initialIndicatorProfile
  aesop

/-- A sum of successive differences weighted by initial segment indicators telescopes to the difference at the initial and terminal indices. -/
private theorem sum_weighted_tsub_eq_tsub_max {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · grind
    · simp [show m < k + 1 by omega, max_eq_right h, max_eq_right (show m ≤ k + 1 by omega), mul_one]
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
      rw [Finset.sum_congr rfl (by
        intro j _
        rw [initial_indicator_profile_apply, Set.indicator_of_mem hμ, Pi.one_apply]), sum_weighted_tsub_eq_tsub_max (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R
          ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [g.log_step_pos])) g.base_scale_pos, le_rfl⟩]
      simp [ha.2.2.2 _ (le_max_right m n)]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [initial_indicator_profile_apply, Set.indicator_of_notMem (Set.disjoint_right.mp (g.disjoint_log_grid_intervals hi) hμ)]
      simp
    simp_all
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [initial_indicator_profile_apply, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

section







namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)


end ShuktaAnalyticData







end

section
open ShuktaAnalysis.StepBoxUnion






end
