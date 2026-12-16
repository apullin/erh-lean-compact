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
  suffices (τ - t) * (τ - t + 2 * u * t) + 2 * (u * t) ^ 2 ≤
      δ * P * (P + 2 * B) + 2 * (u * τ) ^ 2 by linear_combination this
  gcongr <;> nlinarith

theorem bounded_measurable_sq {f : ℝ → ℝ} (hf : ShiftProfilePairing.IsBoundedMeasurableReal f) : ShiftProfilePairing.IsBoundedMeasurableReal (fun μ => f μ ^ 2) := by
  simpa only [pow_two] using hf.mul hf

/-- Adding a bounded fraction of a measurable gap contribution to the lower profile preserves bounded decrease under interleaving and support conditions. -/
theorem bounded_decreasing_lower_add_scaled_gap (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (hApproxDigitGapLeTrueGap : ∀ m μ, t m μ ≤ A m μ - C m μ) (hGapProfileZeroOffInterval : ∀ m μ, μ ∉ openDigitInterval p → t m μ = 0) (hGapProfileZeroPastDepth : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : IsBoundedDecreasingDigitProfile n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨a, ha⟩ := hA.2.1
  obtain ⟨hm, ⟨c, hc⟩, hmono, hz⟩ := hC
  have bound m μ := add_le_add_right
    ((mul_le_of_le_one_left zero_le hs).trans (hApproxDigitGapLeTrueGap m μ)) (C m μ)
  simp only [add_tsub_eq_max] at bound
  refine ⟨by fun_prop, ⟨max c a, fun m μ => (bound ..).trans (by gcongr <;> solve_by_elim)⟩, fun m μ => ?_, ?_⟩
  · by_cases h : μ ∈ openDigitInterval p
    · exact (bound ..).trans ((max_le (hmono ..) (hAC m μ h).2).trans le_self_add)
    · simp_all
  · intros
    funext
    simp_all

theorem is_digit_weight_restrict_profile [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) :=
  (is_small_bias_of_profile_slice ha i).1

end ShuktaAnalysis.ProfileGapEstimates
