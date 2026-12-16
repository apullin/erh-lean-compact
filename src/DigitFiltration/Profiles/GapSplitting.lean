module

public import DigitFiltration.Fourier.PartitionedKernels
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.ProfileOrder

/-! Bounds squared errors for complementary gap fractions and preserves monotonicity when a controlled gap contribution is added to the lower profile. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProfileGapEstimates
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

/-- Dividing an approximate gap into complementary fractions incurs squared error bounded by the exact split error plus a term linear in the tolerance. -/
theorem split_sq_error_le_of_gap {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hPositiveOrNonneg : 0 ≤ t) (hApproxTermLeTrueGap : t ≤ τ)
    (he : τ - t ≤ δ * μ) (total_error_nonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (hReferenceUpperBoundRelation : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left hApproxTermLeTrueGap hu
  have hScaledGapNonneg : 0 ≤ u * t := mul_nonneg hu hPositiveOrNonneg
  have hWeightNonneg : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ hScaledGapNonneg hut 2
  have hP0 : 0 ≤ P := by linarith
  have hGapErrorLeUniformScale : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ total_error_nonneg)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 hGapErrorLeUniformScale 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul hGapErrorLeUniformScale huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem bounded_measurable_sq {f : ℝ → ℝ} (hf : ShiftProfilePairing.IsBoundedMeasurableReal f) : ShiftProfilePairing.IsBoundedMeasurableReal (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

/-- Adding a bounded fraction of a measurable gap contribution to the lower profile preserves bounded decrease under interleaving and support conditions. -/
theorem bounded_decreasing_lower_add_scaled_gap (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (hApproxDigitGapLeTrueGap : ∀ m μ, t m μ ≤ A m μ - C m μ) (hGapProfileZeroOffInterval : ∀ m μ, μ ∉ openDigitInterval p → t m μ = 0) (hGapProfileZeroPastDepth : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : IsBoundedDecreasingDigitProfile n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨hLowerProfileMeasurable, ⟨lowerProfileBound, hBC⟩, hLowerDigitProfileAntitone, hLowerProfileZeroPastDepth⟩ := hC
  obtain ⟨-, ⟨hProfileUniformBound, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (hLowerProfileMeasurable m).add (measurable_const.mul (htm m)), ⟨lowerProfileBound + hProfileUniformBound, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((hApproxDigitGapLeTrueGap m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ openDigitInterval p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (hApproxDigitGapLeTrueGap _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [hGapProfileZeroOffInterval _ _ hμ, mul_zero, add_zero]
      exact hLowerDigitProfileAntitone m μ
  · funext μ
    simp [hLowerProfileZeroPastDepth m hm, hGapProfileZeroPastDepth m hm]


theorem is_digit_weight_restrict_profile [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator ShuktaAnalysis.Cone.measurable_set_digit_interval, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, hB i μ]
  · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ]

end ShuktaAnalysis.ProfileGapEstimates
