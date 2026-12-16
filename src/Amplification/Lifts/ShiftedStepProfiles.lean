module

public import Amplification.Windows.ModulusBootstrap
public import Amplification.Windows.TrimmedWeights
public import PrimeEstimate.TiledWindowSums
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Profiles.LogarithmicPairings
public import Shukta.AnalyticPrerequisites
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.SplitErrorBounds
public import Amplification.Theta.PairedProfileSymmetry
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.QuarticTiles
public import Amplification.Theta.QuadraticContraction
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Assembly.WeightedProfileSums
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Profiles.GaussianMomentBounds
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Probability.FreshBlockSampling
public import ShuktaDegree.AdelicConstruction
public import DigitFiltration.Lifts.PlaneWindowEstimates

/-! Builds shifted step-box profiles and controls special-fiber shear pairings and projective approximation using Fano and carry probability bounds. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)

/-- Computes the cone pairing of two special-fiber digit filtrations sharing a uniform residue pattern. -/
theorem ShuktaAnalyticData.conePairing_specialFiberDigitFiltration (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (hb : IsBoundedDecreasingDigitProfile n b) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    conePairing (w.specialFiberDigitFiltration P n a E) (w.specialFiberDigitFiltration P n b E) = Cone.limitTowerPairing P n a b := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos h7, dif_pos h7, ((w.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.pairing_assemble_prime_power (w.sys P h7) ha hb hE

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
  simp [Set.indicator_apply, h1.le, h2, one_pos.trans h1, div_eq_inv_mul]

theorem DigitApproximationScales.errorParam_le_one_div_hundred (sc : DigitApproximationScales) : sc.e ≤ 1 / 100 :=
  sc.error_le_scale_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_scale)

theorem DigitApproximationScales.errorParam_lt_one (sc : DigitApproximationScales) : sc.e < 1 :=
  sc.errorParam_le_one_div_hundred.trans_lt (by norm_num)

theorem abs_sq_sub_sq_le_of_bounds {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hConstantLeThreshold : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  have : x + c ≤ 100 * T := by nlinarith [le_abs_self (x - c), sq_nonneg (√T - 1), Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  nlinarith [mul_le_mul hxc this (add_nonneg hx hc) he.le]

private theorem sqrt_H_le_fanoBound {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {x T : ℝ}
    (hb : Real.binEntropy (uniformEventProb fun ω => D ω ≠ 0) ≤ Real.binEntropy x)
    (hx : uniformEventProb (fun ω => D ω ≠ 0) ≤ x) (hm : Real.log m ≤ T) : √(H D) ≤ fanoBound x T := by
  have hF := entropy_le_of_prob_ne_constant hD (0 : ZMod m)
  rw [ZMod.card] at hF
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hx hm (Real.log_natCast_nonneg m) (measureReal_nonneg.trans hx)])

/-- Bounds the distance between special-fiber digit filtrations in terms of the Fano bound on disagreement probability. -/
theorem ShuktaAnalyticData.dist_specialFiberFiltration_le_fano (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (hFirstConstraint : ∀ m μ, a m μ ≤ 1) {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E') {τ₀ T : ℝ}
    (hτ : uniformEventProb (fun ω => E ω ≠ E' ω) ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.specialFiberDigitFiltration P n a E) (w.specialFiberDigitFiltration P n a E') ≤ 4 * fanoBound τ₀ T := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h7
  · rw [(w.core P).isometry_core_filtration_map.dist_eq]
    refine (Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hE hPointwiseCompatibility).trans ?_
    rw [NNReal.coe_one, mul_one]
    gcongr
    have h0 : 0 ≤ uniformEventProb fun ω => E ω ≠ E' ω := measureReal_nonneg
    refine sqrt_H_le_fanoBound (D := fun ω => E ω - E' ω) ((hE.1.commonRefinement hPointwiseCompatibility.1).comp fun p => p.1 - p.2) ?_ ?_ (by rwa [Nat.cast_pow, Real.log_pow])
    all_goals simp_rw [sub_ne_zero]
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
    · exact hτ
  · simp [fanoBound]

/-- Logarithmic inner product of two n-level digit profiles integrated against dμ / μ on (0, ∞). -/
def logProfilePairing (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * b m μ / μ

/-- Logarithmic total valuation of an n-level digit profile integrated against dμ / μ on (0, ∞). -/
def logTotalValuation (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) / μ

theorem coneDigitPairing_eq_logProfilePairing {p : ℕ} [Fact p.Prime] (hW : HasExplicitDigitIntervalCriteria) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.limitTowerPairing p n a b = logProfilePairing n a b := by
  unfold Cone.limitTowerPairing logProfilePairing
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [restrictToDigitInterval_eq_self hW hlo (ha m), restrictToDigitInterval_eq_self hW hlo (hb m)]
  exact integral_logDigitMeasure_eq_div fun μ hμ => (ha m μ (by rintro h; simp [h] at hμ)).imp_right (·.trans_le hlo)

private theorem integral_sq_div_le_log {a : ℕ → ℝ → ℝ≥0} {n : ℕ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) (h1 : ∀ m μ, a m μ ≤ 1)
    (hs : ∀ m μ, a m μ ≠ 0 → μ ∈ Set.Ioc lo hi) : logProfilePairing n a a ≤ n * Real.log (hi / lo) := by
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (hi / lo)) fun m _ => ?_).trans_eq (by simp)
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun μ => μ⁻¹) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => by positivity)
          ((((continuousOn_inv₀.mono fun μ hμ => (hlo.trans_le hμ.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
            measurableSet_Ioc).restrict) (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
    _ = Real.log (hi / lo) := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hlo.le)), ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle)]
  by_cases h : a m μ = 0
  · simpa [h] using Set.indicator_nonneg (fun x (hx : x ∈ Set.Ioc lo hi) => inv_nonneg.2 (hlo.trans hx.1).le) μ
  have : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
  rw [Set.indicator_of_mem (hs m μ h)]
  exact (div_le_div_of_nonneg_right (mul_le_one₀ this (a m μ).2 this) hμ.le).trans_eq (one_div μ)

theorem logProfilePairing_self_le_mul_log {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : logProfilePairing n a a ≤ n * Real.log Y := by
  simpa using integral_sq_div_le_log one_pos hY h1 fun m μ h => (hs m μ h).imp_right le_of_lt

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

private theorem truncatedStepWeight_nonneg {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} (hs : 0 ≤ s) {P i : ℕ} :
    0 ≤ truncatedStepWeight g S hi s P i := by
  unfold truncatedStepWeight
  have := g.base_scale_pos
  split_ifs <;> positivity

private theorem level_mul_truncatedStepWeight_le {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} (hs : 0 ≤ s) {P i : ℕ} :
    (S.f i : ℝ) * truncatedStepWeight g S hi s P i ≤ s := by
  unfold truncatedStepWeight
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans (le_of_eq (by field_simp [h.2.1]))
  · simpa using hs

private theorem shifted_step_index_le_length {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k i : ℕ}
    (hiK : i < g.K) {μ : ℝ} (hμ : μ ∈ g.encodedInput i) {m : ℕ} :
    shiftedStepBoxProfile g S hi s P M k m μ = (((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / M).toNNReal := by
  unfold shiftedStepBoxProfile
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiK) fun j _ hj => by simp [mt (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem · hμ) hj]]
  simp [hμ]

private theorem shiftedStepBoxProfile_eq_zero_outside {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} {k : ℕ}
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) {m : ℕ} : shiftedStepBoxProfile g S hi s P M k m μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i (Finset.mem_range.1 hi)]

private theorem shiftedStepBoxProfile_antitone {g : IsScaledIntegral} {S : StepBoxUnion g} {hi s : ℝ} {P : ℕ} {M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    {k k' m m' : ℕ} (h : m + k ≤ m' + k') {μ : ℝ} : shiftedStepBoxProfile g S hi s P M k' m' μ ≤ shiftedStepBoxProfile g S hi s P M k m μ :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left h _) (truncatedStepWeight_nonneg hs)) hM)) (by positivity)

/-- Shows the shifted step-box profile is bounded, decreasing, step-constant, and bounded above by one. -/
theorem shiftedStepBoxProfile_admissible (n : ℕ) (g : IsScaledIntegral) (P : Nat.Primes) (S : StepBoxUnion g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s) (hWitnessEstimate : s ≤ MatchesOrbitActivity) (k : ℕ) :
    IsBoundedDecreasingDigitProfile n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧ g.IsLogGridStepProfile (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k) ∧
      ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := by
  have hle : ∀ m μ, shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ ≤ 1 := fun m μ => by
    by_cases h : ∃ j < g.K, μ ∈ g.encodedInput j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [shifted_step_index_le_length hj hμ, Real.toNNReal_le_one]
      exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (truncatedStepWeight_nonneg hs)).trans
        ((level_mul_truncatedStepWeight_le hs).trans hWitnessEstimate)) (hs.trans hWitnessEstimate)
    · exact (shiftedStepBoxProfile_eq_zero_outside (by simpa using h)).trans_le zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => shiftedStepBoxProfile_antitone hs (hs.trans hWitnessEstimate) (by omega), fun m hm => ?_⟩,
    ⟨fun m i hiK μ hμ μ' hμ' => ?_, fun m μ h => shiftedStepBoxProfile_eq_zero_outside h⟩, hle⟩
  · unfold shiftedStepBoxProfile
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · funext μ
    exact Finset.sum_eq_zero fun i _ => by simp [Nat.sub_eq_zero_of_le (show S.f i ≤ m + k by have := hf i; omega)]
  · rw [shifted_step_index_le_length hiK hμ, shifted_step_index_le_length hiK hμ']

theorem mul_shiftedStepBoxProfile_self_eq (g : IsScaledIntegral) (S : StepBoxUnion g) (hi : ℝ) (P : ℕ) {s MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (k m : ℕ) (μ : ℝ) :
    (s / MatchesOrbitActivity).toNNReal * shiftedStepBoxProfile g S hi s P s k m μ = shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ := by
  simp only [shiftedStepBoxProfile, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
  rcases hs.eq_or_lt with rfl | hs'
  · simp [truncatedStepWeight, min_eq_right (mul_pos g.base_scale_pos (Real.exp_pos _)).le]
  · rw [← Real.toNNReal_mul (div_nonneg hs hWitnessEstimate.le)]
    congr 1
    field_simp

theorem IsScaledIntegral.stepProfile_eq_zero_of_notMem_Ioc (g : IsScaledIntegral) {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a) (m : ℕ) {μ : ℝ}
    (hμ : μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) : a m μ = 0 :=
  ht.2 m μ fun _ hi hmem => hμ ⟨g.beta_lt_of_mem_scaleBin hmem, g.le_beta_mul_exp_of_mem_scaleBin hi hmem⟩

theorem logProfilePairing_self_le_mul_K_eta {g : IsScaledIntegral} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsLogGridStepProfile a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) : logProfilePairing n a a ≤ n * (g.K * g.η) := by
  have hβ := g.base_scale_pos
  have := g.log_step_pos
  simpa [hβ.ne'] using integral_sq_div_le_log hβ (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))) h1
    fun m μ h => by_contra fun h' => h (g.stepProfile_eq_zero_of_notMem_Ioc ht m h')

namespace ShiftedStepProfiles

theorem shiftedStepBoxProfile_interlace_bounds (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) {MatchesOrbitActivity : ℝ} (hs : 0 ≤ s)
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (m : ℕ) (μ : ℝ) :
    shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 m μ ∧
      shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0 (m + 1) μ ≤ shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1 m μ :=
  ⟨shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega), shiftedStepBoxProfile_antitone hs hWitnessEstimate.le (by omega)⟩

theorem finset_box_specialFiber_reindex (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun ω k => E k ω) :
    (finsetBoxFold Finset.univ fun t => w.specialFiberDigitFiltration P n (a (e t)) (E (e t))) =
      finsetBoxFold Finset.univ fun k => w.specialFiberDigitFiltration P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · simp only [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos hP, ← Core.level_slice_finset_box_sum]
    obtain ⟨ℒ, hℒ, hmem, -, -⟩ := (w.sys P hP).exists_flat_cone_orthogonal_digit_parts hE
    rw [← Finset.map_univ_equiv e, DigitCombination.finset_box_map_embedding hℒ e.toEmbedding fun i _ => hmem _ _ (Cone.prime_power_assembly_mem_cone _ (ha _))]
    rfl
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, hP, finset_box_fold_eq_zero]

/-- The shifted step index locates the active part of a digit profile. -/
def shiftedStepIndex {σ : Type} (intermModulus modQ2 : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim intermModulus modQ2


/-- This function gives a piece of the shifted digit profile at a specified index. -/
def shiftedProfilePiece {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end ShiftedStepProfiles

theorem scale_product_ne_zero_of_pos (sc : DigitApproximationScales) (g : IsScaledIntegral) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : StepBoxUnion g) (hi : ℝ) (hS : S.BoundedLevel hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((shiftedStepBoxProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          shiftedStepBoxProfile g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.base_scale_pos
  have hT := sc.hundred_le_scale
  have hT0 : (0 : ℝ) < sc.T := by linarith
  have hQ : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := hs.elim (fun h => h.ge) fun h => (div_pos hβ hT0).le.trans h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  refine ⟨_, _, le_max_left _ _, hc, (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le), by
    have hhi : 0 < hi := hβ.trans_le ((le_max_left _ _).trans (hc.trans (min_le_left _ _)))
    calc _ ≤ hi / (3 * hi / (P : ℕ)) :=
          div_le_div₀ hhi.le (min_le_left _ _) (by positivity) (le_max_right _ _)
      _ = ((P : ℕ) : ℝ) / 3 := by field_simp
      _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith, fun m μ hd => ?_⟩
  on_goal 2 => refine ⟨g.β, g.β, le_rfl, le_rfl, le_mul_of_one_le_right hβ.le (by nlinarith), by rw [div_self hβ.ne']; nlinarith, fun m μ hd => ?_⟩
  all_goals
    by_cases hμ : ∃ i < g.K, μ ∈ g.encodedInput i
    swap
    · push Not at hμ
      simp [shiftedStepBoxProfile_eq_zero_outside hμ] at hd
    obtain ⟨i, hiK, hμi⟩ := hμ
    simp only [shifted_step_index_le_length hiK hμi] at hd ⊢
    unfold truncatedStepWeight at hd ⊢
    split_ifs at hd ⊢ with hc'
    swap
    · simp at hd
    have hmf : m < S.f i := by
      by_contra h
      simp [Nat.sub_eq_zero_of_le (not_lt.1 h), Nat.sub_eq_zero_of_le (Nat.le_succ_of_le (not_lt.1 h))] at hd
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), ← sub_div, ← sub_mul,
      show S.f i - (m + 0) = S.f i - (m + 1) + 1 by omega, Nat.cast_succ, add_sub_cancel_left, one_mul] at hd ⊢
    rw [mul_div_cancel₀ _ hQ.ne']
    have h1 : max g.β (3 * hi / (P : ℕ)) ≤ μ := max_le (g.beta_lt_of_mem_scaleBin hμi).le (hc'.2.2.trans hμi.1.le)
    have h2 : μ ≤ min hi (g.β * sc.T) := le_min (hμi.2.trans (hS i hiK hc'.1 hc'.2.1))
      ((g.le_beta_mul_exp_of_mem_scaleBin hiK hμi).trans (mul_le_mul_of_nonneg_left hK hβ.le))
    refine ⟨by first | exact ⟨h1, h2⟩ | exact absurd (h1.trans h2) hc, le_min ?_ ?_, (min_le_left _ _).trans hμi.1.le⟩
    · exact (div_le_self hβ.le (by nlinarith)).trans (le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.log_step_pos; positivity)))
    · rcases hs with h | h
      · exact (hd (by rw [h, zero_div, min_eq_right (by positivity), zero_div])).elim
      · rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hc'.2.1)]
        nlinarith [(div_le_iff₀ hT0).1 h.1, (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n)]

section

attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow


end

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

theorem step_box_bounds_of_admissible (h : IsFlatSubcone 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ (fun α => u (Sum.inl α)) ⊞₂ finsetBoxFold Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  rw [huniv, h.flat_convolution_disjoint_union (Finset.disjoint_map_inl_map_inr _ _) fun i _ => hu i,
    h.finset_box_map_embedding _ fun i _ => hu _, h.finset_box_map_embedding _ fun i _ => hu _]
  rfl

end Flat

/-- Bounds at the supported primes give an approximate projective pair. -/
theorem ShuktaAnalyticData.approx_projective_pair_of_prime_bounds (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    0 ≤ conePairing (w.specialFiberDigitFiltration P n a E) (kernelPartitionFiltration (w.A.res P) Z) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h
  · rw [← (w.core P).core_map_partitionFiltration integerNodeProjectiveConv, ((w.core P).core_map_preserves_pairing_norm _ _).1]
    exact Cone.assembled_pairing_nonneg (w.sys P h) ha hE ((partitionFiltration_fixed_by_stabilizer integerNodeProjectiveConv).fixed_over_finite_digits_of_local integerNodeProjectiveConv)
  · simp

/-- The special fiber pairing is controlled by the digit profile after shearing the locally uniform input. -/
theorem ShuktaAnalyticData.special_fiber_shear_pairing_bound (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hCosetSummability : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Γ : Type}
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    logProfilePairing n b a ≤ conePairing (w.specialFiberDigitFiltration P n b E) (w.specialFiberDigitFiltration P n a E ⊞₂ kernelPartitionFiltration (w.A.res P) Z) := by
  refine le_trans ?_ (ConeCalculus.pairing_sum_le_pairing_box _ _ _)
  rw [w.conePairing_specialFiberDigitFiltration P h7 hb ha hE, coneDigitPairing_eq_logProfilePairing w.explicit_digit_interval_criteria hlo hCosetSummability hsa]
  linarith [w.approx_projective_pair_of_prime_bounds P hb hE integerNodeProjectiveConv]

/-- The entropy comparison bounds the distance for the sheared special fiber digit filtration. -/
theorem ShuktaAnalyticData.dist_special_fiber_shear_le_entropy (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hFirstConstraint : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (hInputContextIndep : Indep E Z)
    (hPointwiseCompatibility : IsLocallyUniform E') (hShiftedResidueUniform : IsLocallyUniform fun ω => E ω + κ (Z ω)) :
    dist (w.specialFiberDigitFiltration P n a E ⊞₂ kernelPartitionFiltration (w.A.res P) Z) (w.specialFiberDigitFiltration P n a E' ⊞₂ kernelPartitionFiltration (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have hs := Cone.assemble_box_partition_shift_eq (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hE hInputContextIndep
  simp only [one_smul] at hs
  simp only [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
  rw [← (w.core P).core_map_partitionFiltration integerNodeProjectiveConv, ← (w.core P).core_map_box, ← (w.core P).core_map_box, ← hs,
    (w.core P).isometry_core_filtration_map.dist_eq]
  refine (ConeCalculus.dist_box_le_sum_dist _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  simpa using Cone.dist_assemble_le_sqrt_diff_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hFirstConstraint 0 μ) hShiftedResidueUniform hPointwiseCompatibility

/-- The mismatch probability and the logarithmic size bound control the entropy of a local difference variable. -/
theorem entropy_le_fano_of_local_mismatch {m : ℕ} [NeZero m] {D : DigitSampleSpace → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : uniformEventProb (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (hInitialMismatchNonneg : 0 ≤ τ₀) (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4) (hWeightNonneg : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ fanoBound (2 * τ₀ + 2 * τ) T := by
  have h0 : 0 ≤ uniformEventProb fun ω => D ω ≠ 0 := measureReal_nonneg
  refine sqrt_H_le_fanoBound hD ?_ (by linarith) hm
  by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
  on_goal 2 => rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
  all_goals exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem cone_pairing_sub_le_norm_mul_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x x' y : X) :
    conePairing x y - conePairing x' y ≤ dist x x' * radialNorm y := by
  have h := ConeCalculus.cone_pairing_four_point_bound x x' y 0
  rw [ConeCalculus.cone_pairing_zero_right, ConeCalculus.cone_pairing_zero_right] at h
  unfold radialNorm
  linarith

theorem log_ratio_bound_for_approximation (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ logProfilePairing n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

/-- The growth and error parameters give bounds on the approximation ratio and the auxiliary cutoffs. -/
theorem approximation_ratio_bounds {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have hEnumerationBound : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    rw [le_div_iff₀ he]
    linarith
  have hr0 : 0 < r := by linarith
  have hDegreeBoundLeRatio : G ≤ r / 100 := by nlinarith
  have hLogScaleBound : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  refine ⟨hr, by linarith, by nlinarith,
    by nlinarith [mul_le_mul_of_nonneg_left (add_le_add_left hLogScaleBound 1) (by positivity : (0 : ℝ) ≤ 20 * G)], by nlinarith, ?_, by nlinarith⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- A locally uniform remainder independent of the quotient gives the reduced pairing for the prefix profile. -/
theorem ShuktaAnalyticData.reduced_prefix_pairing_of_indep (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (hInputContextIndep : Indep E Z) : conePairing (kernelPartitionFiltration (w.A.res P) (commonRefinement E Z)) (w.specialFiberDigitFiltration P n a E) = ShuktaAnalysis.Cone.totalValuation P n a := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, ← (w.core P).core_map_partitionFiltration (Loc.commonRefinement hInputContextIndep.1 hInputContextIndep.2.1),
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.pairing_joint_partition_eq_valuation (w.sys P hP) ha hE hInputContextIndep

theorem log_modulus_bound_of_projective_cutoff (hW : HasExplicitDigitIntervalCriteria) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    ShuktaAnalysis.Cone.totalValuation P n a = logTotalValuation n a := by
  unfold Cone.totalValuation logTotalValuation
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictToDigitInterval_eq_self hW hlo (hsupp i)]
  exact integral_logDigitMeasure_eq_div fun μ h => (hsupp i μ (by exact_mod_cast h)).imp_right (·.trans_le hlo)

theorem remainder_entropy_le_of_modulus_ratio {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : fanoBound τ₀ T ≤ 2 * e / T := by
  have hT0 : 0 < T := by linarith
  have hr0 : 0 ≤ e / T := by positivity
  have heT : e * T ≤ 1 := by rwa [le_div_iff₀ hT0] at he1
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ hT0]
    nlinarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hb := projective_comparison_of_profile_bounds h0 (hτ.trans (by nlinarith [pow_le_pow_left₀ hr0 hr1 4]))
  have h4 : τ₀ * T ≤ (e / T) ^ 2 := by
    have : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hτ hT0.le, mul_le_mul_of_nonneg_left (show e * (e / T) ≤ 1 by nlinarith) (sq_nonneg (e / T))]
  rw [fanoBound, Real.sqrt_le_iff]
  exact ⟨by positivity, by linarith [show (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 by ring]⟩

/-- A digit profile gives a projective comparison with the required support and approximation bounds. -/
theorem ShuktaAnalyticData.exists_projective_comparison_of_profile (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) (B : DigitBlock) :
    -ShuktaAnalysis.Cone.totalValuation P n a ≤ conePairing (w.specialFiberDigitFiltration P n a E) (B.negateInput (w.A.res P)) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  rw [dif_pos hP, show B.negateInput (w.A.res P) = (w.core P).levelSliceRel (B.negateInput (w.core P).W') by
    rw [DigitBlock.negateInput, DigitBlock.negateInput, (w.core P).core_map_action, level_slice_support_complement (w.core P)],
    ((w.core P).core_map_preserves_pairing_norm _ _).1]
  simpa [Cone.assembleDigitBox, finsetBoxFold] using Cone.neg_total_valuation_le_family_pairing (w.sys P hP) (σ := Unit) (A := fun _ => a)
    (F := fun ω _ => E ω) (fun _ => ha) (hE.comp (equal_fiber_sizes_of_equiv (Equiv.funUnique Unit _).symm)) B

structure StepTruncationTransferData (w : ShuktaAnalyticData) (sc : DigitApproximationScales) (g : IsScaledIntegral) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → StepBoxUnion g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.HasApproximateProjectivePair sc (q α) (S α).prefixAggregate)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : DigitApproximationScales
  refinedScale : DigitApproximationScales
  cubedScale_params_eq : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  cubedScale_admissible : HasAccurateScaledWindow cS sc' g
  refinedScale_params_eq : refinedScale.ω = sc.ω ∧ refinedScale.n = sc.n ∧ refinedScale.lo = sc.lo ∧ refinedScale.Y = sc.Y ∧ refinedScale.T = 2 * sc.T
  e'' : refinedScale.e = (sc.T ^ 30)⁻¹
  τ'' : refinedScale.τ ≤ sc.τ ∧ refinedScale.τ ≤ sc'.τ ∧ refinedScale.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ refinedScale.G ∧ sc'.G ≤ refinedScale.G
  h : ℕ
  D : σ → ℕ
  intermModulus : σ → ℕ
  neZero_stepH : NeZero h
  neZero_coarseD : ∀ α, NeZero (D α)
  neZero_intermModulus : ∀ α, NeZero (intermModulus α)
  neZero_coarse_mul_h_sq : ∀ α, NeZero (D α * h ^ 2)
  pow_fortyOne_le_h : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  interm_mul_pow_le_q : ∀ α, (intermModulus α : ℝ) * sc.T ^ 40 ≤ q α
  modulus_q_le_two_mul_coarse : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  cube_mul_h_mul_D_le_q : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  level_mul_K_eta_le_log_q : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  cubedScale_pow_le_coarse : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  coarse_mul_pow_le_interm : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ intermModulus α
  four_cube_mul_coarse_le_tau : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * intermModulus α
  sum_log_moduli_le_cubedT : ∑ α, (Real.log (intermModulus α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  four_card_mul_Y_pow_le_tau : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  unshiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair w refinedScale (intermModulus α) (neZero_intermModulus α) (shiftedStepBoxProfile g (S α) (hi α) (s α) P (s α) 0)
  shiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair w refinedScale (D α * h ^ 2) (neZero_coarse_mul_h_sq α)
    (shiftedStepBoxProfile g (S α) (hi α) (s α) P (s α) 1)
  combined_shifted_lifts_approx : ∀ (U' : ∀ α, DigitSampleSpace → ZMod (intermModulus α)) (Y' : ∀ α, DigitSampleSpace → ZMod (D α * h ^ 2)),
    (∀ α, @IsLocallyUniform _ (@ZMod.fintype _ (neZero_intermModulus α)) (U' α)) →
    (∀ α, @IsLocallyUniform _ (@ZMod.fintype _ (neZero_coarse_mul_h_sq α)) (Y' α)) →
    w.HasCenteredDigitBoxLift sc' (fun k : σ ⊕ σ => k.elim
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => liftModularBasisVector (U' α)) (fun α => liftModularBasisVector (Y' α)))
      (finsetBoxFold Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (unshiftedLiftPair α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (shiftedLiftPair α).Y (Y' α)))
  refinedBaseLiftPair : ∀ α, w.HasApproximateProjectivePair refinedScale (q α) (S α).prefixAggregate
  refinedBaseLift_eq : ∀ α, (refinedBaseLiftPair α).Y = (J α).Y

attribute [instance] StepTruncationTransferData.neZero_stepH StepTruncationTransferData.neZero_coarseD StepTruncationTransferData.neZero_intermModulus StepTruncationTransferData.neZero_coarse_mul_h_sq

namespace ScalarCarryProb

open Classical in
private theorem prob_le_div_of_card {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (p : ZMod n → Prop) {c : ℕ}
    (h : (Finset.univ.filter p).card ≤ c) : uniformEventProb (fun ω => p (E ω)) ≤ (c : ℝ) / n := by
  rw [DigitProbabilityLemmas.event_prob_of_locally_uniform hE p, SharedLabelAssignment.uniformEventProb, ZMod.card]
  gcongr

/-- Bounds the lower boundary probability of a uniform ZMod n variable by c / n. -/
theorem prob_val_lt_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω => (E ω).val < c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (·.val < c) ((Finset.card_le_card_of_injOn ZMod.val (fun u hu => by simpa using hu)
    fun a _ b _ hab => ZMod.val_injective n hab).trans_eq (Finset.card_range c))

/-- Bounds the upper carry-overflow probability of a uniform ZMod n variable by c / n. -/
theorem prob_upper_wrap_le_div {n : ℕ} [NeZero n] {E : DigitSampleSpace → ZMod n} (hE : IsLocallyUniform E) (c : ℕ) :
    uniformEventProb (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n :=
  prob_le_div_of_card hE (n ≤ ·.val + c) ((Finset.card_le_card_of_injOn ZMod.val (t := Finset.Ico (n - c) n)
    (fun u hu => by have := u.val_lt; simp at hu ⊢; omega) fun a _ b _ hab => ZMod.val_injective n hab).trans (by simp; omega))

theorem uniformEventProb_mono_of_imp {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  MeasureTheory.measureReal_mono h

/-- Bounds the probability that a scalar high-low block carry shift disagrees with direct block addition by 1 / h. -/
theorem prob_scalar_carry_mismatch_le_inv {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : DigitSampleSpace → ZMod (h ^ 2)} {lowerScaleLimitWitness : DigitSampleSpace → ZMod h} {L Y₀ : DigitSampleSpace → ZMod D} (hH : IsLocallyUniform lowerScaleLimitWitness) :
    uniformEventProb (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((lowerScaleLimitWitness ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((lowerScaleLimitWitness ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  refine (uniformEventProb_mono_of_imp fun ω hω => ?_).trans ((hH.2 0).trans_le (by rw [ZMod.card]))
  by_contra h0
  apply hω
  have h1 := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).1 h0)
  have h2 := (lowerScaleLimitWitness ω).val_lt
  have hy := (Y₀ ω).val_lt
  have hl := (L ω).val_lt
  have hle : (Y₀ ω).val ≤ (lowerScaleLimitWitness ω).val * D + (L ω).val := by nlinarith
  have h3 : (lowerScaleLimitWitness ω).val * D + D ≤ h * D := by nlinarith
  rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (h2.trans_le (Nat.le_self_pow two_ne_zero h)), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', add_assoc,
    Nat.add_sub_cancel' hle, ← add_assoc, ← add_mul, Nat.add_mod, Nat.add_mod (_ * D), Nat.mul_comm D, Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right, Nat.mod_mod]

end ScalarCarryProb

end ShuktaAnalysis
end
end
end
