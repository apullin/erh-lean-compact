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
namespace ShuktaAnalysis.FourierKernelPairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open Cone in
theorem const_excess_gap_eq_max (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [scaledDiagonalScore, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

open Set in
omit [Fact p.Prime] in
open Cone in
/-- Gives pointwise upper and lower bounds on the excess gap aggregate for constant profile families. -/
theorem const_excess_gap_bounds (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Icc lo hi).indicator (fun μ ↦ 2 * hi * μ) μ ≤
        (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m μ : ℝ) * min hi μ := by
  rw [const_excess_gap_eq_max]
  have hsub := NNReal.coe_sub hca
  rw [hsub]
  have hIndexPos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Icc lo hi).indicator (fun μ ↦ 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Icc lo hi
      · rw [indicator_of_mem hm]
        have := le_trans hμ.le hm.2
        positivity
      · rw [indicator_of_notMem hm]
    have hMinimizerCondition := min_eq_left hμ.le
    rw [hMinimizerCondition]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have hMinimizerCondition := min_eq_left h3
    rw [hMinimizerCondition]
    have hRankOrCardComparison : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ hIndexPos] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, indicator_of_mem (show μ ∈ Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith


open Cone DigitFiltrationSynthesis MeasureTheory Set Real ProjectiveNodeScores NNReal Filter in
/-- Upper-bounds the log-digit integral of the excess gap for constant profile families. -/
theorem const_excess_gap_integral_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi exclSet : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (profile_le_max_bound : ∀ μ, (a m μ : ℝ) ≤ exclSet) :
    digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤ N.card * exclSet * log p := by
  have hDigitIntervalMeasurable := hW.1 p
  have := is_finite_measure_log_digit_measure (p := p)
  have hTermLowerNonneg := le_trans (a m 0).2 (profile_le_max_bound 0)
  have hPointwiseRewrite : ∀ μ, (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m) μ : ℝ) ≤ N.card * exclSet := by
    intro μ
    by_cases hμ : μ ∈ Ioo 1 (p : ℝ)
    · have hμ' := hDigitIntervalMeasurable ▸ hμ
      have hμ0 := lt_trans zero_lt_one hμ.1
      rw [restrictToDigitInterval, indicator_of_mem hμ']
      have h1 := (const_excess_gap_bounds N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ exclSet := by
        have := profile_le_max_bound μ; have := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * exclSet :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' := hDigitIntervalMeasurable ▸ hμ
      rw [restrictToDigitInterval, indicator_of_notMem hμ', coe_zero]
      positivity
  calc digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m))
      ≤ ∫ _, (N.card * exclSet : ℝ) ∂logDigitMeasure p :=
        integral_mono_of_nonneg (Eventually.of_forall fun μ ↦ coe_nonneg _)
          (integrable_const _) (Eventually.of_forall hPointwiseRewrite)
    _ = N.card * exclSet * log p := by
        rw [integral_const, smul_eq_mul, log_digit_measure_real_univ]; ring

open Cone DigitFiltrationSynthesis MeasureTheory Finset Set in
/-- Shows that the total valuation of the aggregated lower profile dominates the cardinality times the base valuation. -/
theorem card_mul_totalValuation_le_lower (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) := by
  obtain ⟨-, hC⟩ := uniform_fourier_profiles_eq_transfers (N := N) hW ha hc hac hk hd
  have hLowerProfileValid : IsBoundedDecreasingDigitProfile n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) :=
    lower_fourier_profile_bounded_decreasing hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)
  simp only [Cone.totalValuation, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [digitWeightMass]
  rw [← integral_const_mul]
  refine integral_mono ((integrable_digit_weight (is_small_bias_of_profile_slice hc i).1).const_mul _) (integrable_digit_weight (is_small_bias_of_profile_slice hLowerProfileValid i).1) fun μ ↦ ?_
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ uniformDigitTransfer N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [restrictToDigitInterval, indicator_of_notMem hμ]


end ShuktaAnalysis.FourierKernelPairing
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))




end ShuktaAnalysis
namespace ShuktaAnalysis
namespace PrimeNodeReduction
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

theorem fiber_zero_family {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (PrimeFieldClosure p)) :
    projectiveConv p (N.map (primePointEmbedding p)) (fun _ ↦ (0 : M.F)) s = 0 := by
  have h1 := projective_conv_prime_nodes_smul (M := M) (p := p) (z := fun _ ↦ (0 : M.F)) (s := s) N 1
  have h2 := norm_projective_conv_eq (M := M) p (N.map (primePointEmbedding p)) (fun _ ↦ (0 : M.F)) (inverseIterate p 1 s) s
  simp only [smul_cone_origin] at h1
  rw [h1, radial_norm_smul] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : radialNorm (projectiveConv p (N.map (primePointEmbedding p)) (fun _ ↦ (0 : M.F)) s) = 0 := by
    have hn := radial_norm_nonneg (projectiveConv p (N.map (primePointEmbedding p)) (fun _ ↦ (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem radialNorm_fourier_kernel_le_sum {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z s) ≤ ∑ v ∈ N, radialNorm (z v) := by
  unfold realPlaceFourierKernel
  have hl := dist_projective_conv_le (M := M) p (N.map (primePointEmbedding p)) (fun v ↦ z (Function.invFun (primePointEmbedding p) v))
    (fun _ ↦ 0) (primePointEmbedding p s)
  rw [fiber_zero_family] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Function.leftInverse_invFun (primePointEmbedding p).injective v]
  rfl

theorem sq_sub_two_mul_le_sq_of_sub_le {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (hCombinedProfileOrPowerBound : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem sq_le_sq_add_two_mul_of_le_add {B B' δ M : ℝ} (hB : 0 ≤ B) (hBudgetSlack : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : ShuktaAnalyticData) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet lo hi suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ℤ) (c : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.A.M k)

/-- Embeds a tuple of integer nodes into the projective line over the algebraic closure of F_P. -/
def intNodesToAlgClosure P {k} (c : Fin k → ℤ) : Fin k → OnePoint (primeFieldAlgClosure P) :=
  fun v ↦ ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

/-- Appends the point at infinity to the embedded integer nodes over the algebraic closure of F_P. -/
def intNodesSnocInfty (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (primeFieldAlgClosure P) :=
  fun v ↦ Fin.lastCases OnePoint.infty (intNodesToAlgClosure P c) v


theorem primePointEmbedding_int_cast (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    primePointEmbedding (P : ℕ) (K := primeFieldAlgClosure P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
  simp [primePointEmbedding]



end PrimeNodeReduction
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable (w : ShuktaAnalyticData) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet lo hi suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ℤ) (c : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.A.M k)


open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))





namespace RationalNodeConv
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations PrimeNodeReduction

variable (w : ShuktaAnalyticData) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet lo hi suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ℤ) (c : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.A.M k)




end RationalNodeConv
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations
variable (w : ShuktaAnalyticData) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet lo hi suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ℤ) (c : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.A.M k)




attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow


namespace ScaleParamBounds
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations


/-- Bounds the combined exceptional prime weight by one half under polynomial scale separation. -/
theorem exceptional_weight_sum_le_half {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have hAlmostEverywhereCondition : 1 ≤ t := by linarith
  have hTPow61Prop : 1 ≤ t ^ 61 := one_le_pow₀ hAlmostEverywhereCondition
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have hTPow129Ge : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ hAlmostEverywhereCondition (by norm_num)
    nlinarith
  have hTPow190Split : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have hTPow190Pos : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hTPow190Pos, hTPow190Split]
    nlinarith
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  have hTPow185Nonneg : 0 ≤ t ^ 185 := by positivity
  have hTPow187Split : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have hPositiveScaleFactor := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ hPenaltyNonneg]
    have hRightSideCondition : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have hPositiveMargin : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) hRightSideCondition (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have hSuccessiveOrder : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith



/-- Collects nine elementary numerical bounds relating the scale parameter T, step size beta, and node count k. -/
theorem scale_param_budget_bounds {T β MatchesOrbitActivity e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hScaleLeBetaTSq : MatchesOrbitActivity ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ MatchesOrbitActivity * e ∧ MatchesOrbitActivity * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * MatchesOrbitActivity * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hThresholdCondition := le_trans (pow_le_pow_right₀ hSummationOrLowerBound hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ hSummationOrLowerBound
  have hStrictNondegeneracy : 0 < β := by linarith
  have hDecompositionRelation : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ hSummationOrLowerBound (by omega)
  refine ⟨by positivity, mul_nonneg hNormScaleNonneg he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, hThresholdCondition⟩
  · calc MatchesOrbitActivity * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul hScaleLeBetaTSq (he.trans (inv_anti₀ (by positivity) hDecompositionRelation)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num))) hStrictNondegeneracy.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * MatchesOrbitActivity * T ^ 4)
    have h4 : MatchesOrbitActivity * T ^ 4 ≤ β * T ^ 6 := by
      calc MatchesOrbitActivity * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right hScaleLeBetaTSq (by positivity)
        _ = β * T ^ 6 := by ring
    have hTerminalRelation : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ hSummationOrLowerBound (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have hIndexPos := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ hIndexPos (by positivity)]
    have hPowLowerBound : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ hSummationOrLowerBound (by norm_num))
    have hSPow60Bound : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have hPolynomialOverheadBound : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hPowLowerBound (mul_nonneg hStrictNondegeneracy.le hPolynomialOverheadBound), mul_le_mul_of_nonneg_left hk hStrictNondegeneracy.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ hSummationOrLowerBound (by omega)) hβ

end ScaleParamBounds
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

open Real in
theorem scaled_grid_endpoint_mono (g : IsScaledIntegral) {i i' : ℕ} (h : i ≤ i') :
    g.β * exp (i * g.η) ≤ g.β * exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.log_step_pos.le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 this) g.base_scale_pos.le

open Nat in
theorem disjoint_scaled_grid_intervals (g : IsScaledIntegral) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.encodedInput i) (g.encodedInput i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hμ hμ'
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have e := scaled_grid_endpoint_mono g (succ_le_of_lt hlt)
    rw [cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := scaled_grid_endpoint_mono g (succ_le_of_lt hlt)
    rw [cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem prefix_aggregate_of_mem_grid_interval {g} (s : StepBoxUnion g) {i} (hi : i < g.K) {μ} (hμ : μ ∈ g.encodedInput i) m :
    s.prefixAggregate m μ = if m < s.f i then s.φ i else 0 := by
  unfold StepBoxUnion.prefixAggregate
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ hSideCondition
    have hn : μ ∉ g.encodedInput i' := fun h' ↦ Set.disjoint_left.1 (disjoint_scaled_grid_intervals g hSideCondition) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem prefix_aggregate_eq_zero_off_grid {g} (s : StepBoxUnion g) {μ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) m :
    s.prefixAggregate m μ = 0 := by
  unfold StepBoxUnion.prefixAggregate
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem step_box_prefix_aggregate_le_one {g} (s : StepBoxUnion g) m (μ : ℝ) : s.prefixAggregate m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [prefix_aggregate_of_mem_grid_interval s hi hμ]
    split_ifs
    · exact s.step_weight_le_one i
    · exact zero_le_one
  · push_neg at h
    rw [prefix_aggregate_eq_zero_off_grid s h]
    exact zero_le_one

open Finset in
/-- A depth bound on the step box makes its prefix aggregate a bounded decreasing digit profile. -/
theorem step_box_prefix_aggregate_bounded_decreasing {g} (s : StepBoxUnion g) {n} (hf : ∀ i, s.f i ≤ n) : IsBoundedDecreasingDigitProfile n s.prefixAggregate := by
  refine ⟨fun m ↦ ?_, ⟨1, step_box_prefix_aggregate_le_one s⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · change Measurable fun μ ↦ ∑ i ∈ range g.K,
      (if m < s.f i then s.φ i * (g.encodedInput i).indicator 1 μ else 0)
    refine measurable_sum _ fun i _ ↦ ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold IsScaledIntegral.encodedInput; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold StepBoxUnion.prefixAggregate
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [StepBoxUnion.prefixAggregate, Pi.zero_apply]
    refine sum_eq_zero fun i _ ↦ ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem prefix_aggregate_on_scaled_grid {g : IsScaledIntegral} (s : StepBoxUnion g) : g.IsLogGridStepProfile s.prefixAggregate := by
  refine ⟨fun m i hi μ hμ μ' hμ' ↦ ?_, fun m μ hμ ↦ prefix_aggregate_eq_zero_off_grid s hμ m⟩
  rw [prefix_aggregate_of_mem_grid_interval s hi hμ, prefix_aggregate_of_mem_grid_interval s hi hμ']

theorem prefix_indicator_mono_depth {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem prefix_indicator_succ_le {m a b} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl


end ShuktaAnalysis
end
end
end
