module

public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Windows.WeightTowerLimits
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import ShuktaDegree.Nodes.TelescopingBudgets
public import TensorValuation.Graph.IntegralRestrictions
public import ShuktaDegree.Nodes.LocalEvaluationPairings
public import ShuktaDegree.Nodes.HeightCorrections
public import Filtration.Partition.GaussianPairLaws
public import RankedSubspace.ConstraintRealization
public import ShuktaDegree.Nodes.FiniteJetProfilesPart3
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import ShuktaDegree.Nodes.AbcConfiguration
public import Valuation.Local.Saturation
public import ShuktaDegree.LatticeDegrees
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.MeasuredCells
public import Ultraproduct.TightFiltrations
public import PolynomialFiltration.GradedSaturation

/-! Packages exact local joins, digit-profile criteria, and uniform degree and reduction estimates for arithmetic Shukta analysis. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

/-- Specifies the digit interval as the open interval from one to p and characterizes the admissible digit window by explicit inequalities. -/
def HasExplicitDigitIntervalCriteria : Prop :=
  (∀ p : ℕ, Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), Shukta.DigitFiltrations.FlatLocus p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ Shukta.DigitFiltrations.lo η l ∧ Shukta.DigitFiltrations.windowUpperEndpoint η l ≤ p


/-- Asserts that localization commutes with joins of any two generating filtration steps at each prime. -/
def HasExactLocalStepJoins (A : ArithmeticShukta) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps, A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U'

/-- Restricts a nonnegative profile to the designated digit interval of the prime. -/
def restrictToDigitInterval (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (Shukta.DigitFiltrationSynthesis.openDigitInterval p).indicator γ

/-- Asserts that a profile is measurable, uniformly bounded, pointwise decreasing in its level, and zero from level n onward. -/
def IsBoundedDecreasingDigitProfile (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

/-- Uses the indicator of a real set for the first j levels of a profile and gives zero at later levels. -/
def initialIndicatorProfile (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

/-- Combines digit filtrations formed from successive differences of a profile over the first n levels. -/
def assemblePrimePowerDigitFiltration {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  finsetBoxFold (Finset.range n) fun m => S.G (restrictToDigitInterval p (a m - a (m + 1))) n (m + 1) E






/-- Places a real profile at level zero and sets all subsequent levels to zero. -/
def singleLevelDigitProfile (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure PrimeWeightDistribution where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  prime_weight_normalizer_pos : 0 < Λ
  seven_le_supported_prime : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  prime_weights_sum_one : ∑ P ∈ S, w P = 1
  prime_weight_le_log_ratio : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace PrimeWeightDistribution

/-- Asserts that every prime in the support lies between the stated inclusive real bounds. -/
def HasPrimeSupportInClosedInterval (ω : PrimeWeightDistribution) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

/-- Asserts that the support lies in the multiplicative short interval from just above Y through Y times one plus zeta. -/
def HasShortIntervalPrimeSupport (ω : PrimeWeightDistribution) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
/-- Asserts that primes failing a predicate carry at most the given mass in the prime weight distribution. -/
def HasSmallExceptionalPrimeWeight (ω : PrimeWeightDistribution) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end PrimeWeightDistribution

structure ShuktaAnalyticData where
  A : ArithmeticShukta
  d : ShuktaDegree A
  degree_bounds_at_two_thousand : d.HasUniformShuktaDegreeBounds 2000
  exact : HasExactLocalStepJoins A
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput (digits P)

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData)

/-- Constructs the special-fiber filtration from a digit profile and prime-power digits at primes at least seven, with zero elsewhere. -/
def specialFiberDigitFiltration (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h) n a E) else 0

/-- Constructs the special-fiber filtration from one residue digit pattern and a profile restricted to the digit interval. -/
def specialFiberSingleDigitFiltration (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : DigitSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).levelSliceRel ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e)

/-- Asserts the existence of a filtration satisfying the prescribed rationality bounds within the given distance. -/
def HasNearbyRationalFiltration (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

/-- Requires that outside a set of small prime weight, each matching prime-power digit pattern approximates the reduction of the given filtration. -/
def HasApproximateDigitReductions (ω : PrimeWeightDistribution) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : DigitSampleSpace → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform E ∧ uniformEventProb (fun ω => E ω ≠ reduceIntVariable _ (liftModularBasisVector X) ω) ≤ τ → dist (w.A.reduceFiltration P x) (w.specialFiberDigitFiltration P n a E) ≤ e

/-- Packages equivariant centered approximate lifts of modular digit data with stabilizer and weighted reduction guarantees. -/
structure DigitPatternLiftFamily (ω : PrimeWeightDistribution) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (DigitSampleSpace → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, IsLocallyUniform X → (Y X).slopeMoment = 0
  fix : ∀ X, IsLocallyUniform X → IsFixedOverVariable X (Y X)
  approx : ∀ X, IsLocallyUniform X → w.HasNearbyRationalFiltration (Y X) R B e
  names : ∀ X, IsLocallyUniform X → w.HasApproximateDigitReductions ω n a X (Y X) e τ ε

end ShuktaAnalyticData


/-- Bundles arithmetic Shukta existence with exact local joins, degree existence, uniform degree estimates, and explicit digit interval criteria. -/
structure ShuktaAnalysisPrerequisites : Prop where
  arith : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A
  degree : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)
  degree_bounds_at_two_thousand : ∀ (A : ArithmeticShukta) (d : ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria

namespace UniformDegreeEstimates
open Shukta.ArithmeticShukta

theorem discretized_degree_constant_le_2000 : (3 + 4 * √standardGaussianFourthMoment) * Real.pi ≤ 2000 := by
  have : standardGaussianFourthMoment = 3 := by
    unfold standardGaussianFourthMoment
    show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
    rw [standard_gaussian_even_moment]
    norm_num [Nat.doubleFactorial]
  have hs : √(3 : ℝ) ≤ 2 := by nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [this]
  nlinarith [Real.pi_le_four, Real.pi_pos]

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem deg_unit_top_eq_zero : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  simpa [d.adjusted_subspace_degree_trivial] using d.adjusted_subspace_degree_top (PrimeLocalPointFamily.triv A) (ι := Unit)

theorem deg_unit_bot_eq_zero : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  simpa [d.adjusted_subspace_degree_trivial] using d.adjusted_subspace_degree_bot (PrimeLocalPointFamily.triv A) (ι := Unit)

theorem step_discretize_then_clip (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.discretizeLevels δ θ h).truncateRange a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_grid_rounding_error_le {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) h.le
  have h2 := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one ((b - θ) / δ)).le h.le
  rw [abs_le]; constructor <;> nlinarith

open Classical in
theorem discretized_realization_is_fg {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) :
    A.IsFinitelyGeneratedFiltration (((A.F x).discretizeLevels δ θ h).truncateRange a) := by
  constructor
  · apply Set.Finite.subset (insert ⊤ (insert ⊥ ((Finset.Icc ⌈(-(a : ℝ) - θ) / δ⌉ ⌈((a : ℝ) - θ) / δ⌉).image
      fun n : ℤ => (A.F x).step (θ + δ * n))) : Finset (A.M.Sub Unit)).finite_toSet
    rintro _ ⟨b, rfl⟩
    rw [step_discretize_then_clip]
    split_ifs with h1 h2
    · simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr
        ⟨Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) h.le), Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) h.le)⟩)))
    · simp
  · intro b
    rw [step_discretize_then_clip]
    split_ifs <;> apply isGeneratedSubspace_of_mem_gen
    exacts [top_mem_generating_filtration_steps A, ⟨x, _, hx, rfl⟩, bot_mem_generating_filtration_steps A]

theorem neg_deg_grid_step_le_cauchy {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0)
    (b : ℝ) : -d.deg ((((A.F x).discretizeLevels δ θ h).truncateRange a).step b) ≤
      (3 + 4 * √standardGaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
  have hK : 0 ≤ (3 + 4 * √standardGaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
  rw [step_discretize_then_clip]
  split_ifs
  · rw [deg_unit_top_eq_zero]; linarith
  · have hst := d.step _ ⟨x, θ + δ * ⌈(b - θ) / δ⌉, hx, rfl⟩
    rw [A.toFilteredSubspaceSystem.realization_step_rank_eq_gaussian hx] at hst
    have hσ : 0 ≤ x.norm := by rw [← (A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]; exact dist_nonneg
    linarith [gaussian_entropy_le_cauchy_envelope hσ h (abs_grid_rounding_error_le θ b h)]
  · rw [deg_unit_bot_eq_zero]; linarith

theorem has_discretized_degree_bound : d.HasDiscretizedRealizationDegreeBound 2000 := by
  intro x δ θ h a hx
  have hfin := discretized_realization_is_fg (A := A) hx θ h a
  have hσ : 0 ≤ x.norm := by rw [← (A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  refine ⟨hfin, ?_⟩
  have key : d.D (((A.F x).discretizeLevels δ θ h).truncateRange a) ≤ (3 + 4 * √standardGaussianFourthMoment) * ((x.norm + δ) * Real.pi) := by
    rw [ShuktaDegree.D, ← integral_neg, ← integral_scaled_cauchy_kernel hs, ← integral_const_mul]
    exact integral_mono (d.integrable_degree_of_generated_filtration hfin).neg ((integrable_scaled_cauchy_kernel hs).const_mul _)
      fun b => neg_deg_grid_step_le_cauchy d hx θ h a b
  rw [(A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]
  nlinarith [mul_le_mul_of_nonneg_right discretized_degree_constant_le_2000 hs.le]

/-- The grid box defect lower bound holds with any constant at least 96. -/
theorem has_grid_box_defect_lower_bound {C : ℝ} (hC : 96 ≤ C) : d.HasGridBoxDefectLowerBound C := by
  intro y z δ R hδ hR hy' hz' hy hz
  have hm := d.grid_box_integral_lower_bound hδ hR hy' hz' hy hz d.deg (deg_unit_bot_eq_zero d) (deg_unit_top_eq_zero d)
    (fun ℓ => Real.log ℓ) 1 (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.relTendsto_sup_left hS hS'
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  unfold ShuktaDegree.boxDegreeDefect ShuktaDegree.D
  nlinarith [mul_le_mul_of_nonneg_right hC hl]


theorem node_degree_estimate_of_uniform_bound (hR : 1 ≤ E.totalWindowRadius) {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E e) (IntegralNodeDegreeEstimates.sourceDirectSum E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
  have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he s
  have h0 := d.nonpos _ (ArithmeticShukta.node_subspace_is_generated E.toDivisorFiltrationData E.fin e)
  rw [Finset.sum_neg_distrib] at h
  linarith

/-- The adelic node matrix defect estimate holds with any constant at least 90. -/
theorem has_node_matrix_defect_bound : d.HasNodeDegreeAndReductionBounds 90 := by
  intro k E e he hR
  refine ⟨?_, _, fun P => ENNReal.toReal_nonneg, node_degree_estimate_of_uniform_bound d E hR he, fun P E' h => IntegralNodeDegreeEstimates.node_reduction_rank_gain_le_defect E d h e⟩
  have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he ∅
  simp only [Finset.sum_empty, add_zero] at h
  linarith

/-- The weighted node reduction error estimates hold for every constant at least 90. -/
theorem has_weighted_node_reduction_errors : d.HasWeightedNodeReductionErrors 2000 := by
  intro k E
  refine ⟨IntegralNodeDegreeEstimates.squaredNormExcess E, IntegralNodeDegreeEstimates.squared_norm_excess_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => IntegralNodeDegreeEstimates.reduced_output_norm_sq_eq_add_rank_gain E h hp hp', fun p hp => IntegralNodeDegreeEstimates.reduced_output_dist_sq_le_rank_gain E h hp⟩⟩
  have hm : 0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) :=
    mul_nonneg (by positivity) (by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.totalWindowRadius))
  calc ∑ P ∈ s, IntegralNodeDegreeEstimates.squaredNormExcess E P * Real.log P
      ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.totalWindowRadius),
          A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E (j + 1)) (IntegralNodeDegreeEstimates.sourceDirectSum E (j + 1)) * Real.log P :=
        Finset.sum_le_sum fun P _ => by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (IntegralNodeDegreeEstimates.norm_excess_sq_le_twice_add E d P) (Real.log_natCast_nonneg _)
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j hj => have := Finset.mem_range.mp hj; node_degree_estimate_of_uniform_bound d E (by omega) (by omega) s
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

/-- The node telescoping degree estimate holds for every constant at least 200. -/
theorem has_node_telescoping_degree_bound : d.HasNodeTelescopingDegreeBound 200 := by
  intro k E p ν 𝔓 hc hp hd hν
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_height_term d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold primeValuationLogSum
    linarith
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν _
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_with_row_term d E hp hv₀ hlt hj)
    rw [NodeDegreeTelescoping.sum_row_defect_eq_filtration_defect d (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)] at h
    unfold primeValuationLogSum
    nlinarith

theorem log_double_product_le_twice {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  have := Real.log_le_log (by positivity) (show 2 * H * (2 * m) ≤ (2 * H * m) ^ 2 by nlinarith)
  rw [Real.log_pow] at this
  exact_mod_cast this

/-- The terminal section degree is bounded below by the sum of negative adjusted node filtration degrees minus an explicit logarithmic error. -/
theorem terminal_node_degree_ge_sum (ν : PrimeLocalPointFamily A) :
    ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) - 360 * E.totalWindowRadius ^ 2 * (2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  have h := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum E d ν le_rfl
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simpa [h0] using h
  · have hl := log_double_product_le_twice (by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR : (1 : ℝ) ≤ E.H)
      (by exact_mod_cast hR : (1 : ℝ) ≤ E.totalWindowRadius)
    push_cast at h
    nlinarith

/-- The node degree bound holds for every constant at least 920. -/
theorem has_node_degree_bound : d.HasNodeDegreeBound 2000 := by
  intro k E p hc hp
  have hpe := (has_node_telescoping_degree_bound d E p (PrimeLocalPointFamily.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  have hg := terminal_node_degree_ge_sum d E (PrimeLocalPointFamily.triv A)
  simp only [primeValuationLogSum, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.adjusted_subspace_degree_trivial, d.adjusted_filtration_degree_trivial, Finset.sum_neg_distrib] at hpe hg
  have hn : 0 ≤ ht p * radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 := mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
    have hl : Real.log (2 * E.totalWindowRadius) ≤ Real.log (2 * E.H * E.totalWindowRadius) := Real.log_le_log (by positivity) (by nlinarith)
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * E.H  * E.totalWindowRadius) := Real.log_nonneg (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 200 * E.totalWindowRadius ^ 2),
      (by positivity : 0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius))]

theorem abs_two_term_dot_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  calc |a * b + c * e| ≤ |a| * |b| + |c| * |e| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * H * N := by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]


theorem log_abs_node_eval_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hu : |E.u v p| ≤ 2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) :=
    abs_two_term_dot_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0) (by rw [Int.abs_eq_natAbs]; omega)
      (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1) (by rw [Int.abs_eq_natAbs]; omega)
  have hu' : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hu
  have hpos : 0 < |(E.u v p : ℝ)| := abs_pos.mpr (by exact_mod_cast NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v)
  have hN : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by exact_mod_cast NodeDegreeTelescoping.one_le_max_natAbs_of_coprime hc
  have hH : (0 : ℝ) < E.H := by nlinarith
  exact (Real.log_le_log hpos hu').trans_eq ((Real.log_mul (by positivity) (by positivity)).trans (add_comm _ _))

theorem exists_common_divisor_bound_of_nodes (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  have h0 : E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 ≠ 0 := fun h0 => by
    apply E.pairwise_distinct_directions hvw
    rw [E.cast v, E.cast w]
    simp only [Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0
  refine ⟨_, h0, ?_, fun m h h' => NodeDegreeTelescoping.dvd_node_cross_det_of_dvd_evals hc h h'⟩
  have hD : |E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0| ≤ 2 * (E.H : ℤ) * E.H := by
    simpa [sub_eq_add_neg] using abs_two_term_dot_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0) (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 1)
      ((abs_neg _).trans_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1)) (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 0)
  have hD' : |((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by
    exact_mod_cast hD
  calc _ ≤ Real.log ((2 * (E.H : ℝ)) ^ 2) := Real.log_le_log (abs_pos.mpr (by exact_mod_cast h0)) (by nlinarith)
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

/-- Node evaluations admit disjoint sets of prime divisors with controlled losses in logarithmic mass and filtration pairing. -/
theorem exists_disjoint_node_prime_sets (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ primeValuationLogSum (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) y z ≤
        A.valuationFiltrationPairingSum (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := NodeDegreeTelescoping.exists_transport_subgradient (u := fun v => E.u v p)
    (fun v => NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) (mul_nonneg (by norm_num) (log_two_mul_nat_nonneg E.H))
    (exists_common_divisor_bound_of_nodes E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs := fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs hs
    rw [Finset.sum_union hPQ] at this
    unfold primeValuationLogSum
    linarith
  · rw [ArithmeticShukta.valuation_pairing_eq_sum_of_prime_cover (NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) y z _ hs, Finset.sum_union hPQ]
    have hQ' := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs (A.primeValuationFiltrationPairing ℓ (E.u v p) y z)).trans
      (NodeDegreeTelescoping.abs_prime_pairing_le_norm_mul ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hQ'
    have hnn : 0 ≤ radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    linarith [mul_le_mul_of_nonneg_right hQ hnn]

theorem total_node_radius_eq_card_mul {R : ℕ} (hR : ∀ v, E.R v = R) : E.totalWindowRadius = k * R := by
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, hR]

theorem centered_node_norm_le_weighted_sum (hp : E.IsOffDivisor (intPairToRatPair p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
      (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * ln v := by
  have hTotalRadiusCastEqSum : (E.totalWindowRadius : ℝ) = ∑ v, (E.R v : ℝ) := by simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).slopeMoment ∧ (E.R v : ℝ) - (E.z v).slopeMoment ≤ 2 * R := fun v => by
    have := abs_le.mp (NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (E.int v))
    rw [hR v] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have hb := abs_le.mp (NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp))
  have hX : t * (E.totalWindowRadius - (E.evaluationFiber (intPairToRatPair p)).slopeMoment) - ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v ≤
      ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * ln v := by
    rw [NodeDegreeTelescoping.generated_fiber_mean_eq_sum E hp, hTotalRadiusCastEqSum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (h v) (ha v).1]
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  rw [ValuedFiltration.centered_norm_sq_eq_sub_mean_sq ((RankedSubspaceSystem.total_valuation_eq_total_mass (M := A.M)).trans A.mass) (E.evaluationFiber (intPairToRatPair p))]
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith [hb.1] : (0 : ℝ) ≤ E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment),
    mul_le_mul (by linarith [hb.2] : (E.totalWindowRadius : ℝ) + (E.evaluationFiber (intPairToRatPair p)).slopeMoment ≤ 2 * E.totalWindowRadius) hY (Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)) (by positivity),
    (by rw [show (E.totalWindowRadius : ℝ) = k * R by exact_mod_cast total_node_radius_eq_card_mul E hR]; ring : (2 * (E.totalWindowRadius : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v)]

/-- The sum of the explicit node pairing errors is bounded by the node pairing budget when the constant is at least 920. -/
theorem node_pairing_errors_le_budget (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ nodePairingErrorBudget 2000 k R H := by
  unfold nodePairingErrorBudget
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := log_two_mul_nat_nonneg H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
  · have hScaleProductBound : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have hSizeComparedToOne : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_mul_pos_right hpos
    have hsplit : Real.log (2 * H * ((k : ℝ) * R)) ≤ Real.log (2 * H) + Real.log (2 * ((k : ℝ) * R)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_log (by positivity) (by linarith : (k : ℝ) * R ≤ 2 * ((k : ℝ) * R))]
    rw [show (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hsplit (sq_nonneg ((k : ℝ) * R)), mul_le_mul_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ k ^ 2 * R ^ 2 by positivity] : ((k : ℝ) * R) ^ 2 ≤ (k : ℝ) ^ 3 * R ^ 2) hL,
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)) : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))),
      (by positivity : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H))]


/-- The integrated pairing estimates for integral nodes hold with any constant at least 920. -/
theorem has_integral_node_pairing_bounds : d.HasIntegralNodePairingBounds 2000 := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, hPrimeSupportCondition⟩ := exists_disjoint_node_prime_sets E hc hp
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_two_mul_nat_nonneg E.H
  have hEqualRadiusTotal : E.totalWindowRadius = k * R := total_node_radius_eq_card_mul E hR
  have hAggregateEquality : (E.totalWindowRadius : ℝ) = k * R := by exact_mod_cast hEqualRadiusTotal
  have hpe := has_node_telescoping_degree_bound d E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((hPrimeSupportCondition v).1 ℓ h1)
  have hg := terminal_node_degree_ge_sum d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hnn : ∀ v, radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ≤ R * (k * R) := fun v => by
    rw [← hAggregateEquality]
    exact mul_le_mul (hR v ▸ NodeDegreeTelescoping.centered_norm_le_norm (E.int v))
      (NodeDegreeTelescoping.centered_norm_le_norm (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp)) dist_nonneg (Nat.cast_nonneg _)
  have hPairingComparison : ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) ≤
      ∑ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    calc _ ≤ ∑ v, (A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => by
            linarith [(hPrimeSupportCondition v).2.2 (E.evaluationFiber (intPairToRatPair p)) (E.z v),
              mul_le_mul_of_nonneg_left (hnn v) (by positivity : (0 : ℝ) ≤ k * (2 * Real.log (2 * (E.H : ℝ))))]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := node_pairing_errors_le_budget k R E.H (fun h => IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E (hEqualRadiusTotal ▸ h))
  have hSummationOrLowerBound : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
    mul_nonneg (sq_nonneg _) (by exact_mod_cast Real.log_natCast_nonneg (2 * (k * R)))
  have hTermwiseComparison : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (E.H : ℝ) * ((k : ℝ) * R)) :=
    mul_nonneg (sq_nonneg _) (by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (k * R)))
  rw [hAggregateEquality] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := centered_node_norm_le_weighted_sum E hp hR (ht p) (ln := fun v => primeValuationLogSum (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by linarith [(hPrimeSupportCondition v).2.1, le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0])
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAggregateEquality] at mid
    linarith [hpe.1]
  · have h1 := (le_abs_self _).trans (ArithmeticShukta.abs_valuation_pairing_le_log_mul_norm (NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v) (E.evaluationFiber (intPairToRatPair p)) (E.z v))
    have h2 := log_abs_node_eval_le_height_add E hc hp v
    have hCardNatPos : 0 ≤ radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 hCardNatPos
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have hTerminalRelation : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by norm_num) k) (by positivity)
    have hIntegralExchangeOrNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralNodeFamily.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v₀
    have hp2 : p.2 ≠ 0 := fun h => by simp [h] at hlt
    have hProjectiveHeightEstimate : ht p = Real.log |(p.2 : ℝ)| := NodeDegreeTelescoping.projective_height_eq_log_snd hlt
    have hLogAbsRatioEqSub : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := centered_node_norm_le_weighted_sum E hp hR (ht  p)
      (ln := fun v => primeValuationLogSum (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have := (hPrimeSupportCondition v).2.1
        by_cases h : v = v₀
        · subst h
          simp only [ne_eq, not_true_eq_false, ite_true, ite_false]
          linarith [show Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| by rw [hu0]]
        · simp only [ne_eq, h, not_false_eq_true, ite_true, ite_false]
          linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0])
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAggregateEquality] at mid
    have hDistinguishedNodeEstimate := hpe.2 v₀ hv₀ hlt
    have hb : d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) E.totalWindowRadius (E.R v₀) (p.2 / p.1) =
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [hEqualRadiusTotal, hR v₀]
    rw [hb] at hDistinguishedNodeEstimate
    rw [Finset.sum_filter]
    linarith

/-- The explicit errors in the four-node estimate are bounded by 777 times the cubed total radius times its logarithm. -/
theorem abc_node_errors_le_cubic_budget {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + mulLogTwiceNat (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
        3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hOneLeTripleRadius : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hOneLeFourthRadius : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have hQuantityNonneg : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    simpa using log_double_product_le_twice (H := 1) (m := n) le_rfl (by linarith)
  have m1 := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have hAuxiliaryIdentity := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have hSummationBound := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have hTotalRadiusLogNonneg : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have firstCoordinate := mul_le_mul hL (show (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 by nlinarith) (by positivity) hTotalRadiusLogNonneg
  have hResidueModulusGeTwo := mul_le_mul hL (show ((R₁ : ℝ) * n) ≤ n ^ 2 by nlinarith) (by positivity) hTotalRadiusLogNonneg
  have hUpperEstimate : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * mulLogTwiceNat (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have hLogarithmicErrorBound : 160 * (R₀ : ℝ) ^ 2 * X + 3 * mulLogTwiceNat (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at hAuxiliaryIdentity; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX hQuantityNonneg (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hLogarithmicErrorBound (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have fourVertexTensor := mul_le_mul_of_nonneg_right (show (n : ℝ) ^ 2 * 4 ≤ n ^ 3 by nlinarith) hTotalRadiusLogNonneg
  push_cast at m1 hSummationBound
  nlinarith

/-- The ABC node pairing estimate holds with any constant at least 777. -/
theorem has_abc_node_pairing_bound : d.HasAbcNodePairingBound 2000 := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : AbcNodePairings.AbcNodeConfiguration a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have hAggregateEquality := h.totalWindowRadius
  have hTripleTotalRadiusEq := h.triple_total_radius_eq
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hFirstConstraint : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (by exact_mod_cast (show 0 < a by omega)), one_mul]; exact_mod_cast (show a ≤ c by omega)
  have hNormNonneg : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have hPowerRowDegreeBound := RationalDegreeComparisons.power_row_defect_le_filtration_mean d (hfin 0) hNormNonneg hca
  rw [show Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) by push_cast; rw [abs_of_nonneg (by positivity)]] at hPowerRowDegreeBound
  have hb := h.filteredCoefficientSubmodule d hPowerRowDegreeBound
  have hab' := h.strictThresholdStep d (has_node_telescoping_degree_bound d)
  have hg := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum h.recoverAtThreePoints d ν (show 2 * h.recoverAtThreePoints.totalWindowRadius ≤ 2 * E.totalWindowRadius by rw [hTripleTotalRadiusEq, hAggregateEquality]; omega)
  have h3 : ∑ v, -d.localPointAdjustedFiltrationDegree ν (h.recoverAtThreePoints.z v) = -(d.localPointAdjustedFiltrationDegree ν (E.z 0) + d.localPointAdjustedFiltrationDegree ν (E.z 1) + d.localPointAdjustedFiltrationDegree ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [show h.recoverAtThreePoints.H = 1 from rfl, h3] at hg
  have hm := abc_node_errors_le_cubic_budget hR₀ hR₁ hAggregateEquality
  have hL : 0 ≤ (E.totalWindowRadius : ℝ) ^ 3 * Real.log (2 * E.totalWindowRadius) := mul_nonneg (by positivity) (log_two_mul_nat_nonneg _)
  push_cast at hg
  nlinarith [Real.log_natCast_nonneg c, mul_nonneg (sq_nonneg (R₁ : ℝ)) (Real.log_natCast_nonneg c)]

theorem bump_error_le_optimized_bound {β B a r ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 2 = B * √B) (hB0 : 0 ≤ B) (ha : 0 < a)
    (hr : 0 ≤ r) (hϱ : a * ϱ = a * r + 1) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * r ^ 2 + ε + B * a * t ≤ 3 * β * a * r + 3 * β + 9 * β ^ 2 * ε := by
  have hϱ0 : 0 < ϱ := by nlinarith
  have hΛ0 : 0 < Λ := hΛ ▸ by positivity
  have hΛϱ : Λ * ϱ = 2 * β * a := by rw [hΛ]; field_simp
  have hs := Real.sq_sqrt (div_nonneg hε hΛ0.le)
  have hs0 := Real.sqrt_nonneg (ε / Λ)
  generalize √(ε / Λ) = s at hs hs0 ht
  have hεs : ε * ϱ = 2 * β * a * s ^ 2 := by rw [← hΛϱ, hs]; field_simp
  have h2 : a * β ^ 2 * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have h3 : t ≤ √B * (2 * a / Λ + 8 * s) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rwa [mul_pow, Real.sq_sqrt hB0])
  have h4 : B * a * t ≤ a * β ^ 2 * (2 * a / Λ + 8 * s) := by
    rw [hB]; nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0 ha.le)]
  have h6 : 8 * a * β ^ 2 * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    nlinarith [(by positivity : 0 ≤ β * a * (ϱ - 4 * β * s) ^ 2)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by nlinarith : r ≤ ϱ) 2) hΛ0.le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : (1 : ℝ) ≤ β ^ 2) hε,
    (by linear_combination ϱ / 2 * hΛϱ : Λ / 2 * ϱ ^ 2 = β * a * ϱ),
    (by linear_combination 3 * β * hϱ : 3 * β * a * ϱ = 3 * β * a * r + 3 * β)]

theorem log_grid_size_le_log_block_budget {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have h1 : 1 ≤ R * B := by nlinarith
  have hx : 1 ≤ R * B * a := by nlinarith
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * B * a ^ 2 by positivity)
  have h2 : 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 6 * (R * B * a ^ 2) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R * B * a ^ 2)
  have h4 : 6 * (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 4 := by nlinarith
  exact (Real.log_le_log (by positivity) (by nlinarith : _ ≤ (2 + R * B * a) ^ 4)).trans_eq (by simp [Real.log_pow])

/-- The blockwise adjusted degree estimate holds with any constant above the explicit grid error threshold. -/
theorem has_blockwise_adjusted_degree_bound {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.HasBlockwiseAdjustedDegreeBound C := by
  intro B I g ν c a hI hfix hsize y R hy hint
  have : NeZero B := ⟨by rintro rfl; exact (c default).elim0⟩
  have hn := (BlockwiseDegreeEstimates.centered_norm_renaming_eq g⁻¹ y).trans_le (NodeDegreeTelescoping.centered_norm_le_norm hint)
  rw [← BlockwiseDegreeEstimates.adjusted_degree_move_act_eq d ν g⁻¹ hy, ← BlockwiseDegreeEstimates.centered_norm_renaming_eq g⁻¹ y]
  set ν' := BlockwiseDegreeEstimates.move ν g⁻¹
  have hs : ∀ i, BlockwiseDegreeEstimates.size ν' c i ≤ a := fun i => (BlockwiseDegreeEstimates.prime_block_size_move_eq _ _ _ i).trans_le (hsize i)
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hβ2 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (B : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hβ3 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = B * √B := by
    rw [hβ2, Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  have hβ1 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hB (by norm_num)
  have hβB : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le hB (by norm_num)
  have hBβ : (B : ℝ) ≤ (B : ℝ) ^ (3 / 2 : ℝ) := Real.self_le_rpow_of_one_le hB (by norm_num)
  have h0 := BlockwiseDegreeEstimates.neg_adjusted_degree_le_block_size d ν' c hs Finset.univ (hy.actOnFiltration g⁻¹)
  rw [BlockwiseDegreeEstimates.selected_local_points_univ] at h0
  have ha0 : 0 ≤ a := (BlockwiseDegreeEstimates.prime_block_size_nonneg ν' c 0).trans (hs 0)
  have hL : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    (Real.log_two_gt_d9.le.trans' (by norm_num)).trans (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity)))
  rw [← hβ2] at hBβ ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  set L := Real.log (2 + R * B * a)
  set r := radialNorm (A.toFilteredSubspaceSystem.actOnFiltration g⁻¹ y).centerBySlopeMoment with hrd
  have hr0 : 0 ≤ r := dist_nonneg
  have hC' := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ β ^ 2 * R * L)
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simpa [le_antisymm (by simpa using hn) hr0] using h0
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rcases le_or_gt a 1 with ha1 | ha1
  · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul ha1 hn hr0 zero_le_one) B.cast_nonneg,
      mul_le_mul_of_nonneg_right hBβ R.cast_nonneg,
      mul_le_mul_of_nonneg_left (show 1 ≤ C * L by nlinarith) (by positivity : 0 ≤ β ^ 2 * R),
      (by positivity : 0 ≤ 5 * β * a * r)]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have hN : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have hN0 : 0 < N := Nat.ceil_pos.2 (by positivity)
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, a * ϱ = a * r + 1 := ⟨r + 1 / a, by field_simp⟩
  have hϱ0 : 0 < ϱ := by nlinarith
  have hε : 0 < 195 * R * L := by positivity
  have e : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  obtain ⟨t, ht, hc⟩ := BlockwiseDegreeEstimates.profileQuantile_bounded_on_Ioc d ν' c hI (fun ℓ hℓ h hh => by
      simp only [ν', BlockwiseDegreeEstimates.move]
      conv_rhs => rw [← hfix ℓ hℓ h hh]
      simp [smul_smul, mul_assoc]) hs
    (has_grid_box_defect_lower_bound d le_rfl) (inv_pos.2 (Nat.cast_pos.2 hN0)) (by positivity : 0 < 2 * β * a / ϱ) hε (r := R * N)
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.mul_pos hR hN0))) (by
      rw [e, div_inv_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (log_grid_size_le_log_block_budget hR1 hB ha1.le : Real.log (2 * R * N) ≤ 4 * L) R.cast_nonneg,
        mul_le_mul_of_nonneg_left (show 2 * β * a / ϱ * (N : ℝ)⁻¹ ≤ 1 by
          rw [← div_eq_mul_inv, div_le_one (by positivity), div_le_iff₀ hϱ0]
          linarith [mul_le_mul_of_nonneg_right hN hϱ0.le, mul_le_mul_of_nonneg_right hβB ha0,
            (by positivity : 0 ≤ B * a * a * r), (by linear_combination 2 * B * a * hϱ : 2 * B * a ^ 2 * ϱ = 2 * B * a * (a * r + 1))]) R.cast_nonneg,
        mul_le_mul_of_nonneg_left hL R.cast_nonneg])
    ⟨hy.actOnFiltration g⁻¹, by
      rw [e]
      obtain ⟨h1, h2, h3⟩ := hint
      refine BlockwiseDegreeEstimates.bounded_grid_of_renaming_action g⁻¹ ⟨fun x => ?_, h2, fun x hx => ?_⟩
      · rw [div_inv_eq_mul]
        refine le_antisymm ((h1 x).trans_le (y.anti ?_)) (y.anti ?_)
        · rw [inv_mul_le_iff₀ (by positivity)]
          exact_mod_cast Int.ceil_le.2 (by push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Int.le_ceil x) (by positivity))
        · rw [le_inv_mul_iff₀ (by positivity)]; exact (mul_comm _ x).trans_le (Int.le_ceil _)
      · rw [h1 x, ← le_bot_iff, ← h3]
        exact y.anti (by exact_mod_cast Int.lt_ceil.2 (by exact_mod_cast hx : ((R : ℤ) : ℝ) < x))⟩
  rw [← hrd] at hc
  linarith [bump_error_le_optimized_bound hβ1 hβ3 (by positivity) (by positivity) hr0 hϱ hε.le rfl ht, mul_le_mul_of_nonneg_left (show 1 ≤ 2 * R * L by nlinarith) (sq_nonneg β), (by positivity : 0 ≤ β * a * r),
    le_self_pow₀ hβ1 two_ne_zero]

/-- Proves that every ShuktaDegree on an ArithmeticShukta satisfies all axioms of the degree-2000 bound. -/
theorem shuktaDegree_satisfies_bound_2000 : ∀ (A : Shukta.ArithmeticShukta) (d : Shukta.ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000 := fun _ d =>
  { nonneg := by norm_num
    discretized_realization_degree_bound := has_discretized_degree_bound d
    box := has_grid_box_defect_lower_bound d (by norm_num)
    blockwise_adjusted_degree_bound := has_blockwise_adjusted_degree_bound d (by norm_num)
    node_degree_bound := has_node_degree_bound d
    integral_node_pairing_bounds := has_integral_node_pairing_bounds d
    goodReduction := has_weighted_node_reduction_errors d
    node := fun E p hp => ⟨ArithmeticShukta.generated_output_of_nonzero_parameter E.toDivisorFiltrationData E.fin (NodeReductionEstimates.cast_coprime_pair_ne_zero ℚ hp),
      NodeReductionEstimates.node_degree_and_reduction_le_budget d E (by norm_num : (0 : ℝ) ≤ 90) (has_node_matrix_defect_bound d) (by norm_num) hp⟩
    valuation_node_pairing_bound := fun E h₀ => ⟨FiniteJetPairings.originEvaluationDefectSum E, FiniteJetPairings.origin_eval_defect_sum_nonneg E,
      FiniteJetPairings.sum_origin_defects_le_node_budget d E (has_node_matrix_defect_bound d) (by norm_num) h₀,
      fun _ ℓ _ _ hu hoff fin hz => FiniteJetPairings.finite_jet_pairing_ge_profile_term d E ℓ h₀ hu hoff fin hz⟩
    abc_node_pairing_bound := has_abc_node_pairing_bound d }

end UniformDegreeEstimates
open SubspaceSystem.Sub RankedSubspaceSystem ArithmeticShukta ClosedSubspaceSystem PolynomialFiltrations

theorem cast_int_matrix_from_cols (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    castIntMatrix R (Matrix.fromCols a b) = Matrix.fromCols (castIntMatrix R a) (castIntMatrix R b) := Matrix.fromCols_map ..

theorem left_block_projection_eq_selector (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : leftBlockProjectionMatrix ι κ = coordinateSelectorMatrix ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [leftBlockProjectionMatrix, coordinateSelectorMatrix]

theorem cast_left_projection_eq_from_cols (P : Nat.Primes) (κ : Type) [DecidableEq κ] :
    castIntMatrix (primeFieldAlgClosure P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
  ext; simp only [castIntMatrix, Matrix.map_apply, Matrix.smul_apply]; simp

theorem local_base_shift_one_eq_prime_image {A : ArithmeticShukta} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  rw [A.local_scalar_map_eq_valuation_shift P _ (isSaturated_base_pow_and_rank ..).1.1 _ (by exact_mod_cast P.2.ne_zero), padicValInt.self P.2.one_lt]
  norm_num

theorem rel_le_base_shift_one_ne_top (T : ClosedSubspaceSystem) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.approx_tensor_pow 1 (T.o.pow ι)) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [(isSaturated_base_pow_and_rank ..).1.rel_shift_closed_eq zero_le_one]; exact ENNReal.ofReal_ne_top) (T.rel_le_rel_of_left_le hB _)

theorem local_map_rank_le_residue_image_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) ≤ RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) := by
  set T := (A.pl P).T
  set u := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
  have key := (A.reduction_map_le_and_defect_le P u (S.degree_direct_sum_of_generated ⊤)).2
  have h1 : (S.degree_direct_sum_of_generated ⊤).map (castIntMatrix ℚ u) = ⊤ := by
    refine top_le_iff.1 (subspace_le_iff_coe_le.2 fun z _ => mem_subspace_map.2 ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), mem_subspace_direct_sum.2 ⟨S.1.zero_mem, by simp⟩, ?_⟩)
    rw [cast_int_matrix_from_cols, generated_action_fromCols_apply]
    funext k
    simp only [Pi.add_apply, generated_subspace_action_apply, castIntMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    simp [P.2.ne_zero]
  rw [h1, red_top_eq_top, local_subspace_map_top, A.reduction_preserves_direct_sum, red_top_eq_top, cast_int_matrix_from_cols,
    cast_left_projection_eq_from_cols, matrix_map_direct_sum_fromCols, subspace_map_zero, sup_bot_eq,
    A.localization_preserves_direct_sum, local_subspace_map_top, matrix_map_direct_sum_fromCols, ← local_base_shift_one_eq_prime_image] at key
  set Y := (A.localSubspaceOrderHom P S).map t
  set π := T.approx_tensor_pow 1 (T.o.pow κ)
  have hsum : T.rel (T.o.pow κ) π = T.rel (T.o.pow κ) (Y ⊔ π) + T.rel Y π := by
    rw [T.rel_add le_sup_right (sup_le (SaturationCalculus.map_le_base_pow_of_le t (A.local_image_pure_and_rank_eq P S).1.2.1) (T.shift_le_self_of_nonneg 1 zero_le_one _ (isSaturated_base_pow_and_rank ..).1.1)), T.rel_sup_right_eq]
  have f2 : T.rel (T.o.pow κ) π ≠ ⊤ := rel_le_base_shift_one_ne_top T le_rfl
  have hR : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) π := by
    rw [← ENNReal.toReal_eq_toReal_iff' (relative_rank_ne_top _ _) f2]
    exact (by rw [← red_top_eq_top P (A := A) (ι := κ), A.reduction_preserves_rank, ← (A.local_image_pure_and_rank_eq P ⊤).2, local_subspace_map_top] : subspaceRank (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.endomorphismRank (T.o.pow κ))
  refine ENNReal.toReal_mono (relative_rank_ne_top _ _) ((ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top f2 (hsum ▸ le_self_add))).1 ?_)
  rw [← hsum, ← hR, (A.res P).M.rel_add bot_le le_top]
  gcongr

theorem base_shift_le_matrix_pullback {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t := by
  rw [local_base_shift_one_eq_prime_image, local_base_shift_one_eq_prime_image, ← subspace_map_le_iff_le_pullback, subspace_map_map_eq_mul,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.one_mul t, ← Matrix.smul_mul, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (SaturationCalculus.map_le_base_pow_of_le t le_rfl)

theorem local_rank_eq_image_add_shift_pullback {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.IsSaturatedSubspace X)
    (t : Matrix κ ι ℤ) (hπ : T.approx_tensor_pow 1 (T.o.pow ι) ≤ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) :
    T.endomorphismRank X = T.endomorphismRank (X.map t) + T.endomorphismRank (X ⊓ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) := by
  show ENNReal.toReal _ = ENNReal.toReal _ + ENNReal.toReal _
  rw [← ENNReal.toReal_add (rel_le_base_shift_one_ne_top T (SaturationCalculus.map_le_base_pow_of_le t hX.2.1)) (rel_le_base_shift_one_ne_top T (inf_le_left.trans hX.2.1)),
    ← T.rel_eq_rel_inf_right X, T.rel_add (inf_le_inf_left X hπ) inf_le_left, T.rel_eq_rel_inf_right X, T.rel_matrix_map_eq_comap]
  congr 2
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 inf_le_left])

theorem local_shift_pullback_rank_le {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank (A.localSubspaceOrderHom P S ⊓ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t) ≤
      RankedSubspaceSystem.subspaceRank (M := (A.res P).M) (A.red P S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) t) ⊥) := by
  set T := (A.pl P).T
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))
  set K := integerMatrixKernelPart u' (S.degree_direct_sum_of_generated ⊤) with hK
  refine (ENNReal.toReal_mono (rel_le_base_shift_one_ne_top T (SaturationCalculus.map_le_base_pow_of_le _ (A.local_image_pure_and_rank_eq P K).1.2.1)) (T.rel_le_rel_of_left_le ?_ _)).trans
    ((local_map_rank_le_residue_image_rank P (leftBlockProjectionMatrix ι κ) K).trans ((strictMono_subspace_rank (M := (A.res P).M)).monotone ?_))
  · letI : Module ℤ T.W := T.mod
    rw [hK, loc_int_kernel_part_eq, A.localization_preserves_direct_sum, local_subspace_map_top, subspace_le_iff_coe_le]
    intro x hx
    have hxt := mem_subspace_pullback.1 (subspace_le_iff_coe_le.1 inf_le_right hx)
    rw [local_base_shift_one_eq_prime_image, mem_subspace_map] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    have h0 : Sum.elim x (-y) ∈ (pullbackTensorValuation u' (⊥ : T.Sub κ)).1 := by
      rw [mem_subspace_pullback, generated_action_fromCols_apply]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [map_neg, hyx, add_neg_cancel]
      exact Submodule.zero_mem _
    refine mem_subspace_map.2 ⟨Sum.elim x (-y), ?_, by rw [left_block_projection_eq_selector, selector_matrix_action_apply]; rfl⟩
    rw [coe_subspace_inf]
    exact ⟨mem_subspace_direct_sum.2 ⟨subspace_le_iff_coe_le.1 inf_le_left hx, Submodule.neg_mem _ hy⟩, h0⟩
  have hK' := red_inf_comap_le P u' (S.degree_direct_sum_of_generated ⊤) ⊥
  rw [A.reduction_preserves_direct_sum, red_top_eq_top, red_bot_eq_bot] at hK'
  refine (subspace_map_mono _ hK').trans (subspace_le_iff_coe_le.2 fun x hx => ?_)
  obtain ⟨z, hz, rfl⟩ := mem_subspace_map.1 hx
  have hz2 := mem_subspace_pullback.1 (subspace_le_iff_coe_le.1 inf_le_right hz)
  rw [cast_int_matrix_from_cols, generated_action_fromCols_apply, cast_left_projection_eq_from_cols,
    generated_subspace_action_zero_apply, add_zero] at hz2
  rw [coe_subspace_inf, show generated_subspace_action (A.res P).M.W (castIntMatrix (primeFieldAlgClosure P) (leftBlockProjectionMatrix ι κ)) z = fun i => z (.inl i) by
    funext i; simp [generated_subspace_action_apply, castIntMatrix, leftBlockProjectionMatrix]]
  exact ⟨(mem_subspace_direct_sum.1 (subspace_le_iff_coe_le.1 inf_le_left hz)).1, mem_subspace_pullback.2 hz2⟩

/-- Identifies the residue matrix image rank with the local endomorphism rank of the integral matrix image. -/
theorem residue_image_rank_eq_local_map_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) = (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) := by
  refine le_antisymm ?_ (local_map_rank_le_residue_image_rank P t S)
  linarith [rank_eq_matrix_image_add_kernel (M := (A.res P).M) (castIntMatrix _ t) (A.red P S), local_rank_eq_image_add_shift_pullback (A.local_image_pure_and_rank_eq P S).1 t (base_shift_le_matrix_pullback P t),
    local_shift_pullback_rank_le P t S, A.reduction_preserves_rank P S, (A.local_image_pure_and_rank_eq P S).2]

namespace ExactJoinEmbeddings

theorem isLUB_range_pointwise_sup {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  refine ⟨?_, fun U hU => sup_le (hA.2 ?_) (hB.2 ?_)⟩ <;> rintro _ ⟨i, rfl⟩
  exacts [sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩), le_sup_left.trans (hU ⟨i, rfl⟩), le_sup_right.trans (hU ⟨i, rfl⟩)]

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem filtration_shift_rel_eq_mean_sub (a b : ValuedFiltration 𝔏) (r : ℝ) : ValuedFiltration.local_scalar_map_eq_valuation_shift a b r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  simp only [ValuedFiltration.slope_moment_eq_integral_strict_center]
  rw [← integral_sub (ValuedFiltration.integrable_val_step_sub_strict_baseline _) (ValuedFiltration.integrable_val_step_sub_strict_baseline _)]
  unfold ValuedFiltration.local_scalar_map_eq_valuation_shift
  congr 1
  funext c
  rw [ContinuousValuedLattice.rel_eq_val_sup_sub]
  exact (sub_sub_sub_cancel_right (G := ℝ) _ _ _).symm

theorem local_shift_rel_eq_mean_sub_of_join {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift (v.filtrationLift a) (v.filtrationLift b) r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  have hb' : (Set.range (b.translateLevels r).step).Finite := hb.subset fun _ ⟨c, h⟩ => ⟨c - r, h⟩
  have h1 := v.finite_range_lift_spec (a ⊔ b.translateLevels r) ((ha.image2 (· ⊔ ·) hb').subset fun _ ⟨c, h⟩ => ⟨_, ⟨c, rfl⟩, _, ⟨c, rfl⟩, h⟩)
  rw [show (fun β : ℝ => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom ((a ⊔ b.translateLevels r).step β))) = fun β => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (a.step β)) ⊔ v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom ((b.translateLevels r).step β)) from
    funext fun β => (congrArg (v.T.approx_tensor_pow (-β)) (hex β (β - r))).trans (shift_sup_closed _ (v.pure _).1 (v.pure _).1)] at h1
  unfold ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift
  rw [show ShiftedValuedLattice.shift r (v.filtrationLift b).pt = (v.filtrationLift (b.translateLevels r)).pt from Subtype.ext (by
      rw [v.filtration_lift_translate]
      show ((v.T.toShiftedLatticeSystem.shift r Unit) (v.filtrationLift b).pt).1 = _
      rw [v.T.shift_eq_lattice_shift_neg (-r) (v.filtrationLift b).pt, neg_neg]),
    ContinuousValuedLattice.rel_eq_val_sup_sub, show (v.filtrationLift a).pt ⊔ (v.filtrationLift (b.translateLevels r)).pt = (v.filtrationLift (a ⊔ b.translateLevels r)).pt from
      Subtype.ext (h1.unique (isLUB_range_pointwise_sup (v.finite_range_lift_spec a ha) (v.finite_range_lift_spec _ hb'))).symm]
  exact congrArg₂ (· - ·) (v.degree_defect_lift_eq_mean _) (v.degree_defect_lift_eq_mean _)

/-- Exactness of local joins on two finite step ranges makes their place embedding preserve distance. -/
theorem dist_place_points_eq_of_step_joins {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) :
    dist (v.filtrationLift a) (v.filtrationLift b) = dist a b := by
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ValuedFiltration.dist_eq_sqrt_integrated_shift_loss]
  simp_rw [local_shift_rel_eq_mean_sub_of_join v ha hb hex, local_shift_rel_eq_mean_sub_of_join v hb ha fun c c' => by rw [sup_comm, hex, sup_comm], filtration_shift_rel_eq_mean_sub]

end ExactJoinEmbeddings

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Forms the coordinate box of filtration steps indexed by a descending sequence of consecutive levels. -/
def filtrationFrameSubspace (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  PolynomialFiltrations.coordinateProduct fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem mem_filtration_frame_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (filtrationFrameSubspace z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  mem_coordinate_product_iff _ _

theorem action_linear_mul_matrix_apply (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    generated_subspace_action M.W (PolynomialFiltrations.linearPolynomialMulMatrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [generated_subspace_action_apply]
  simp only [linearPolynomialMulMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1 <;> split_ifs with h
  · exact (Finset.sum_eq_single ⟨i - 1, by omega⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext (by simp; omega))) (by simp)).trans (if_pos (by simp; omega))
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  · exact (Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext (by simp; omega))) (by simp)).trans (if_pos rfl)
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem add_const_mem_unit_subspace {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem mem_step_of_level_le (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  subspace_le_iff_coe_le.1 (z.anti h) hu

theorem frame_le_pullback_linear_mul (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    filtrationFrameSubspace z c e ≤ SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (filtrationFrameSubspace z c (e + 1)) := by
  refine subspace_le_iff_coe_le.2 fun x hx => mem_subspace_pullback.2 (mem_filtration_frame_iff.2 fun i => ?_)
  rw [mem_filtration_frame_iff] at hx
  rw [action_linear_mul_matrix_apply]
  apply add_const_mem_unit_subspace <;> split_ifs with h <;> try exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ α (mem_step_of_level_le z (by simp [Nat.cast_pred h] <;> linarith) (hx ⟨i - 1, by omega⟩))
  · exact Submodule.smul_mem _ β (hx ⟨i, h⟩)

theorem frame_pullback_mul_X_eq (z : M.F) (c : ℤ) (e : ℕ) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (1 : K) 0 e) (filtrationFrameSubspace z (c + 1) (e + 1)) = filtrationFrameSubspace z c e := by
  refine le_antisymm (subspace_le_iff_coe_le.2 fun x hx => mem_filtration_frame_iff.2 fun j => ?_)
    (subspace_le_iff_coe_le.2 fun x hx => mem_subspace_pullback.2 (mem_filtration_frame_iff.2 fun i => ?_))
  · simpa [action_linear_mul_matrix_apply] using mem_filtration_frame_iff.1 (mem_subspace_pullback.1 hx) ⟨j + 1, by omega⟩
  · rw [mem_filtration_frame_iff] at hx
    rw [action_linear_mul_matrix_apply]
    apply add_const_mem_unit_subspace <;> split_ifs with h <;> try exact Submodule.zero_mem _
    · convert Submodule.smul_mem _ (1 : K) (hx ⟨i - 1, by omega⟩) using 3
      push_cast [Nat.cast_pred h]
      ring
    · rw [zero_smul]; exact Submodule.zero_mem _

theorem frame_pullback_linear_of_const_ne_zero (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (filtrationFrameSubspace z c (e + 1)) = filtrationFrameSubspace z c e := by
  refine le_antisymm (subspace_le_iff_coe_le.2 fun x hx => mem_filtration_frame_iff.2 fun j => ?_) (frame_le_pullback_linear_mul z c e α β)
  have hx := mem_filtration_frame_iff.1 (mem_subspace_pullback.1 hx)
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => simpa [action_linear_mul_matrix_apply, hj, Pi.smul_def, smul_smul, hβ] using Submodule.smul_mem _ β⁻¹ (hx ⟨0, by omega⟩)
  | succ j ih =>
    simpa [action_linear_mul_matrix_apply, hj, Pi.smul_def, Pi.sub_def, smul_smul, hβ] using Submodule.smul_mem _ β⁻¹ (Submodule.sub_mem _ (hx ⟨j + 1, by omega⟩)
      (Submodule.smul_mem _ α (mem_step_of_level_le z (by simp; linarith) (ih (by omega))) : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈ _))

/-- Transports pullback by a linear multiplication matrix through an invertible symmetric power coordinate change. -/
theorem pullback_linear_map_symm_power {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g (e + 1)) D) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g e)
        (SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, subspace_pullback_pullback_eq_mul,
    subspace_pullback_pullback_eq_mul, GradedSaturation.substitution_mul_linear_matrix]

end ShuktaAnalysis
end
end
end
