module


public import Shukta.DigitFiltration.Analysis.CenteredComparisons
public import Shukta.DigitFiltration.Analysis.PairedProfileSymmetry
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing
public import Shukta.DigitFiltration.Assembly.SplitErrorBounds
public import Shukta.DigitFiltration.Assembly.WeightedProfileSums
/-! Builds shifted step-box profiles and controls special-fiber shear pairings and projective approximation using Fano and carry probability bounds. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)


theorem restrictToDigitInterval_eq_self {p : ℕ} (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : restrictToDigitInterval p γ = γ := by
  rw [restrictToDigitInterval, hW.1 p, Set.indicator_eq_self]
  exact fun μ h => (hγ μ h).imp_right (·.trans_le hlo)

theorem integral_logDigitMeasure_eq_div {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logDigitMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [DigitWeightTrim.integral_logDigitMeasure_eq_Ico, ← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioi]
  congr 1 with μ
  by_cases h : f μ = 0
  · simp [Set.indicator_apply, h]
  obtain ⟨h1, h2⟩ := hf μ h
  simp [h1.le, h2, one_pos.trans h1, div_eq_inv_mul]




/-- Logarithmic inner product of two n-level digit profiles integrated against dμ / μ on (0, ∞). -/
def logProfilePairing (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * b m μ / μ

/-- Logarithmic total valuation of an n-level digit profile integrated against dμ / μ on (0, ∞). -/
def logTotalValuation (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) / μ

theorem coneDigitPairing_eq_logProfilePairing {p : ℕ} [Fact p.Prime] (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.limitTowerPairing p n a b = logProfilePairing n a b := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [restrictToDigitInterval_eq_self hW hlo (ha m), restrictToDigitInterval_eq_self hW hlo (hb m)]
  exact integral_logDigitMeasure_eq_div fun μ hμ => (ha m μ (by simp_all)).imp_right (·.trans_le hlo)

/-- Updates the i-th residue pattern coordinate by adding s times the j-th coordinate. -/
def shearResidueTuple {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (s : ZMod m) :
    σ → DigitSampleSpace → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

/-- Sums the prime-p cone self-pairings across a finite family of digit profiles. -/
def sumConeSelfPairing (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.limitTowerPairing p n (b α) (b α)

/-- Sums the prime-p cone total valuations across a finite family of digit profiles. -/
def sumConeTotalValuation (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.totalValuation p n (b α)

/-- Sums over n levels the prime-p digit-interval integral of the difference between two profiles. -/
def restrictedProfileDiffSum (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Shukta.DigitFiltrationSynthesis.openDigitInterval p, ((a m μ : ℝ) - c m μ)

/-- Sums the logarithmic self-pairings across a finite family of digit profiles. -/
def sumLogSelfPairing (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logProfilePairing n (b α) (b α)

/-- Sums the logarithmic total valuations across a finite family of digit profiles. -/
def sumLogTotalValuation (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, logTotalValuation n (b α)

/-- Sums over n levels the integral on (0, ∞) of the difference between two digit profiles. -/
def profileDiffIntegralSum (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

/-- Step weight of a step-box union truncated above 3 * hi / P and capped by s / S.f i. -/
def truncatedStepWeight (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

/-- Digit profile formed by shifting levels of a prime-truncated step-box union by k and rescaling. -/
def shiftedStepBoxProfile (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity).toNNReal) * (g.encodedInput i).indicator 1 μ

namespace ShiftedStepProfiles






end ShiftedStepProfiles


attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}


end Flat











structure StepTruncationTransferData where
  h : ℕ
  D : ℕ
  intermModulus : ℕ
  neZero_stepH : NeZero h
  neZero_coarseD : NeZero D
  neZero_intermModulus : NeZero intermModulus
  neZero_coarse_mul_h_sq : NeZero (D * h ^ 2)

attribute [instance] StepTruncationTransferData.neZero_stepH StepTruncationTransferData.neZero_coarseD StepTruncationTransferData.neZero_intermModulus StepTruncationTransferData.neZero_coarse_mul_h_sq

namespace ScalarCarryProb

theorem uniformEventProb_mono_of_imp {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  MeasureTheory.measureReal_mono h


end ScalarCarryProb

end ShuktaAnalysis
end
end
end
