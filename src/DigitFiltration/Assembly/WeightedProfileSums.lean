module

public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.ProfileOrder
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Amplification.Theta.ProfileInterlacing

/-! Shows that finite weighted profile sums assemble to the corresponding convolution sums of prime-power and special-fiber filtrations. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone
open IntervalProfileBounds Cone List Core

theorem IsBoundedDecreasingDigitProfile.add {n : ℕ} {a b} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) :=
  bounded_decreasing_digit_profile_add ha hb

theorem IsBoundedDecreasingDigitProfile.smul {n : ℕ} {a} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) :=
  bounded_profile_comp_monotone ha
    (monotone_mul_left_of_nonneg zero_le) (mul_zero t) (by fun_prop)

variable (w : ShuktaAnalyticData)

/-- The special fiber filtration of a weighted profile sum equals the convolution sum of the weighted special fiber filtrations. -/
theorem ShuktaAnalyticData.fiber_digit_filtration_weighted_sum (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, IsBoundedDecreasingDigitProfile n (a i)) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    w.specialFiberDigitFiltration P n (fun m μ ↦ ∑ i ∈ s, c i * a i m μ) E = finsetBoxFold s fun i ↦ c i • w.specialFiberDigitFiltration P n (a i) E := by
  by_cases h : 7 ≤ (P : ℕ)
  · convert_to w.specialFiberDigitFiltration P n (s.toList.map fun i ↦ c i • a i).sum E = _ using 2
    · simp [funext_iff, Finset.sum_map_toList, Finset.sum_apply, smul_eq_mul]
    simp only [specialFiberDigitFiltration, dite_eq_left h, finsetBoxFold, ← Finset.mem_toList] at ha ⊢
    generalize s.toList = l at ha ⊢
    -- Track boundedness of each tail so that the assembly addition theorem applies.
    suffices IsBoundedDecreasingDigitProfile n (l.map fun i ↦ c i • a i).sum ∧ _ from this.2
    induction l with
    | nil =>
      simp [IsBoundedDecreasingDigitProfile, measurable_zero,
        assemble_prime_power_zero_profile _ hE, core_map_zero]
    | cons i l ih =>
      rw [forall_mem_cons] at ha
      have := ih ha.2
      simp_all [IsBoundedDecreasingDigitProfile.add, IsBoundedDecreasingDigitProfile.smul,
        assemble_prime_power_add, assemble_prime_power_smul, core_map_box, core_map_smul]
  · simp [specialFiberDigitFiltration, h, finset_box_fold_eq_zero]

end ShuktaAnalysis
