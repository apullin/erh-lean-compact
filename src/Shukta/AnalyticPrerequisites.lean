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


/-- Asserts that a digit pattern is local and uniform and disagrees with the given integer residue pattern on a set of measure at most tau. -/
def IsApproximateUniformResiduePattern {m : ℕ} [NeZero m] (τ : ℝ) (E : DigitSampleSpace → ZMod m) (V : DigitSampleSpace → ℤ) : Prop :=
  IsLocallyUniform E ∧ uniformEventProb (fun ω => E ω ≠ reduceIntVariable m V ω) ≤ τ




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
  ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsApproximateUniformResiduePattern τ E (liftModularBasisVector X) → dist (w.A.reduceFiltration P x) (w.specialFiberDigitFiltration P n a E) ≤ e

/-- Packages equivariant centered approximate lifts of modular digit data with stabilizer and weighted reduction guarantees. -/
structure DigitPatternLiftFamily (ω : PrimeWeightDistribution) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (DigitSampleSpace → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, IsLocallyUniform X → (Y X).slopeMoment = 0
  fix : ∀ X, IsLocallyUniform X → IsFixedOverVariable X (Y X)
  approx : ∀ X, IsLocallyUniform X → w.HasNearbyRationalFiltration (Y X) R B e
  names : ∀ X, IsLocallyUniform X → w.HasApproximateDigitReductions ω n a X (Y X) e τ ε

end ShuktaAnalyticData

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations

/-- Bundles arithmetic Shukta existence with exact local joins, degree existence, uniform degree estimates, and explicit digit interval criteria. -/
structure ShuktaAnalysisPrerequisites : Prop where
  arith : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A
  degree : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)
  degree_bounds_at_two_thousand : ∀ (A : ArithmeticShukta) (d : ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria


end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

theorem realization_estimate_parameter_eq_three : standardGaussianFourthMoment = 3 := by
  unfold standardGaussianFourthMoment
  show ∫ z, z ^ (2 * 2) ∂ProbabilityTheory.gaussianReal 0 1 = 3
  rw [standard_gaussian_even_moment]
  norm_num [Nat.doubleFactorial]

theorem discretized_degree_constant_le_2000 : (3 + 4 * √standardGaussianFourthMoment) * Real.pi ≤ 2000 := by
  rw [realization_estimate_parameter_eq_three]
  have hs : √(3 : ℝ) ≤ 2 := by
    have h0 := Real.sqrt_nonneg (3 : ℝ)
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith
  have hp := Real.pi_le_four
  have hp0 := Real.pi_pos
  nlinarith

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem deg_unit_top_eq_zero : d.deg (⊤ : A.M.Sub Unit) = 0 := by
  have := d.adjusted_subspace_degree_top (PrimeLocalPointFamily.triv A) (ι := Unit); rwa [d.adjusted_subspace_degree_trivial] at this

theorem deg_unit_bot_eq_zero : d.deg (⊥ : A.M.Sub Unit) = 0 := by
  have := d.adjusted_subspace_degree_bot (PrimeLocalPointFamily.triv A) (ι := Unit); rwa [d.adjusted_subspace_degree_trivial] at this

/-- A clipped discretization has top and bottom tails and reads the original step at the rounded grid point in between. -/
theorem step_discretize_then_clip (y : A.M.F) {δ : ℝ} (θ : ℝ) (h : 0 < δ) (a : ℝ≥0) (b : ℝ) :
    ((y.discretizeLevels δ θ h).truncateRange a).step b =
      if b ≤ -(a : ℝ) then ⊤ else if b ≤ a then y.step (θ + δ * ⌈(b - θ) / δ⌉) else ⊥ := rfl

theorem abs_grid_rounding_error_le {δ : ℝ} (θ b : ℝ) (h : 0 < δ) : |θ + δ * ⌈(b - θ) / δ⌉ - b| ≤ δ := by
  have ht : δ * ((b - θ) / δ) = b - θ := by field_simp
  have h1 : δ * ((b - θ) / δ) ≤ δ * ⌈(b - θ) / δ⌉ :=
    mul_le_mul_of_nonneg_left (Int.le_ceil _) h.le
  have h2 : δ * (⌈(b - θ) / δ⌉ : ℝ) ≤ δ * ((b - θ) / δ + 1) :=
    mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le h.le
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
    · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        Finset.mem_Icc]
      right; right
      refine ⟨⌈(b - θ) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
      · have : -(a : ℝ) - θ ≤ b - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
      · have : b - θ ≤ (a : ℝ) - θ := by linarith
        exact div_le_div_of_nonneg_right this h.le
    · simp
  · intro b
    rw [step_discretize_then_clip]
    split_ifs
    · exact isGeneratedSubspace_of_mem_gen (top_mem_generating_filtration_steps A)
    · exact isGeneratedSubspace_of_mem_gen ⟨x, _, hx, rfl⟩
    · exact isGeneratedSubspace_of_mem_gen (bot_mem_generating_filtration_steps A)

/-- The negative degree of a bounded discretized realization step is bounded by a Cauchy profile at the enlarged slope scale. -/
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
    have := gaussian_entropy_le_cauchy_envelope hσ h (abs_grid_rounding_error_le θ b h)
    linarith
  · rw [deg_unit_bot_eq_zero]; linarith

/-- Any constant above the integrated Cauchy estimate gives the discretized realization degree bound. -/
theorem has_discretized_degree_bound {C : ℝ} (hC : (3 + 4 * √standardGaussianFourthMoment) * Real.pi ≤ C) : d.HasDiscretizedRealizationDegreeBound C := by
  intro x δ θ h a hx
  have hfin := discretized_realization_is_fg (A := A) hx θ h a
  refine ⟨hfin, ?_⟩
  have hσ : 0 ≤ x.norm := by rw [← (A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]; exact dist_nonneg
  have hs : 0 < x.norm + δ := by linarith
  have hint := d.integrable_degree_of_generated_filtration hfin
  have hb := (integrable_scaled_cauchy_kernel hs).const_mul (3 + 4 * √standardGaussianFourthMoment)
  have hK : 0 ≤ 3 + 4 * √standardGaussianFourthMoment := by positivity
  have key : d.D (((A.F x).discretizeLevels δ θ h).truncateRange a) ≤ (3 + 4 * √standardGaussianFourthMoment) * ((x.norm + δ) * Real.pi) := by
    rw [ShuktaDegree.D, ← integral_neg, ← integral_scaled_cauchy_kernel hs, ← integral_const_mul]
    exact integral_mono hint.neg hb fun b => neg_deg_grid_step_le_cauchy d hx θ h a b
  rw [(A.toFilteredSubspaceSystem.realization_mean_zero_and_norm hx).2]
  have : (3 + 4 * √standardGaussianFourthMoment) * Real.pi * (x.norm + δ) ≤ C * (x.norm + δ) :=
    mul_le_mul_of_nonneg_right hC hs.le
  nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

/-- The grid box defect lower bound holds with any constant at least 96. -/
theorem has_grid_box_defect_lower_bound {C : ℝ} (hC : 96 ≤ C) : d.HasGridBoxDefectLowerBound C := by
  intro y z δ R hδ hR hLeftFiltrationGenerated hRightFiltrationGenerated hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.IsGeneratedSubspace S → A.IsGeneratedSubspace S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.relTendsto_sup_left hS hS'
    simpa using this
  have hm := d.grid_box_integral_lower_bound hδ hR hLeftFiltrationGenerated hRightFiltrationGenerated hy hz (fun S => d.deg S) (deg_unit_bot_eq_zero d) (deg_unit_top_eq_zero d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold ShuktaDegree.boxDegreeDefect ShuktaDegree.D
  nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

theorem log_nat_triple_mul_nonneg (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem sq_mul_log_twice_nat_mul_nonneg (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_nat_triple_mul_nonneg 2 H m

theorem node_degree_estimate_of_uniform_bound {k : ℕ} (E : IntegralNodeFamily A k) (hR : 1 ≤ E.totalWindowRadius) {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E e) (IntegralNodeDegreeEstimates.sourceDirectSum E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
  have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he s
  have h0 := d.nonpos _ (ArithmeticShukta.node_subspace_is_generated E.toDivisorFiltrationData E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

/-- The adelic node matrix defect estimate holds with any constant at least 90. -/
theorem has_node_matrix_defect_bound {C : ℝ} (hC : 90 ≤ C) : d.HasNodeDegreeAndReductionBounds C := by
  intro k E e he hR
  have hm := sq_mul_log_twice_nat_mul_nonneg E.H E.totalWindowRadius
  refine ⟨?_, fun P => A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E e) (IntegralNodeDegreeEstimates.sourceDirectSum E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => IntegralNodeDegreeEstimates.node_reduction_rank_gain_le_defect E d h e⟩
  · have h := IntegralNodeDegreeEstimates.node_degree_ge_with_local_defects E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := node_degree_estimate_of_uniform_bound d E hR he s
    nlinarith

/-- The weighted node reduction error estimates hold for every constant at least 90. -/
theorem has_weighted_node_reduction_errors {C : ℝ} (hC : 90 ≤ C) : d.HasWeightedNodeReductionErrors C := by
  intro k E
  refine ⟨IntegralNodeDegreeEstimates.squaredNormExcess E, IntegralNodeDegreeEstimates.squared_norm_excess_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => IntegralNodeDegreeEstimates.reduced_output_norm_sq_eq_add_rank_gain E h hp hp', fun p hp => IntegralNodeDegreeEstimates.reduced_output_dist_sq_le_rank_gain E h hp⟩⟩
  have hm := sq_mul_log_twice_nat_mul_nonneg E.H E.totalWindowRadius
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · have : ∀ P ∈ s, IntegralNodeDegreeEstimates.squaredNormExcess E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := IntegralNodeDegreeEstimates.norm_excess_sq_le_twice_add E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.totalWindowRadius := hR
    calc ∑ P ∈ s, IntegralNodeDegreeEstimates.squaredNormExcess E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.totalWindowRadius),
            A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E (j + 1)) (IntegralNodeDegreeEstimates.sourceDirectSum E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (IntegralNodeDegreeEstimates.norm_excess_sq_le_twice_add E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.totalWindowRadius), ∑ P ∈ s,
            A.localMatrixDefectReal P (IntegralNodeDegreeEstimates.nodeGraphMatrix E (j + 1)) (IntegralNodeDegreeEstimates.sourceDirectSum E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.totalWindowRadius), (∑ v, d.D (E.z v) + 90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.totalWindowRadius + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact node_degree_estimate_of_uniform_bound d E hR1 hj' s
      _ = 2 * E.totalWindowRadius * (∑ v, d.D (E.z v) + 90 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.totalWindowRadius * (∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem sq_mul_log_two_mul_nonneg (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

/-- The node telescoping degree estimate holds for every constant at least 200. -/
theorem has_node_telescoping_degree_bound {C : ℝ} (hC : 200 ≤ C) : d.HasNodeTelescopingDegreeBound C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.totalWindowRadius) ≤ C * E.totalWindowRadius ^ 2 * Real.log (2 * E.totalWindowRadius) := by
    have := sq_mul_log_two_mul_nonneg E.totalWindowRadius
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_height_term d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold primeValuationLogSum
    linarith
  · have h := NodeDegreeTelescoping.comparison_bound_of_compatibility d E ν hc hp hd hν
      (fun j => d.rationalRowRestrictedDefect (integerStepDirectSum (E.z v₀) (E.R v₀)) (rationalPowerRowMatrix (p.2 / p.1) (E.R v₀))
          ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) -
        RankedSubspaceSystem.subspaceRank ((E.evaluationFiber (intPairToRatPair p)).step (E.totalWindowRadius - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => NodeDegreeTelescoping.node_eval_defect_le_with_row_term d E hp hv₀ hlt hj)
    have hs := NodeDegreeTelescoping.sum_row_defect_eq_filtration_defect d (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold primeValuationLogSum
    nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem log_two_mul_nat_nonneg (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem projective_height_nonneg (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_double_product_le_twice {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_two_mul_le_log_height_product {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

/-- The terminal section degree is bounded below by the sum of negative adjusted node filtration degrees minus an explicit logarithmic error. -/
theorem terminal_node_degree_ge_sum {k : ℕ} (E : IntegralNodeFamily A k) (ν : PrimeLocalPointFamily A) :
    ∑ v, -d.localPointAdjustedFiltrationDegree ν (E.z v) - 360 * E.totalWindowRadius ^ 2 * (2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  have h := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum E d ν (le_refl (2 * E.totalWindowRadius))
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
    have hl := log_double_product_le_twice hH hR1
    push_cast at h
    nlinarith

/-- The node degree bound holds for every constant at least 920. -/
theorem has_node_degree_bound {C : ℝ} (hC : 920 ≤ C) : d.HasNodeDegreeBound C := by
  intro k E p hc hp
  have hpe := (has_node_telescoping_degree_bound d (le_refl 200) E p (PrimeLocalPointFamily.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [primeValuationLogSum, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.adjusted_subspace_degree_trivial, d.adjusted_filtration_degree_trivial] at hpe
  have hg := terminal_node_degree_ge_sum d E (PrimeLocalPointFamily.triv A)
  simp only [d.adjusted_subspace_degree_trivial, d.adjusted_filtration_degree_trivial, Finset.sum_neg_distrib] at hg
  have hProjectiveHeightEstimate := projective_height_nonneg p
  have hn : 0 ≤ ht p * radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 := mul_nonneg hProjectiveHeightEstimate (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.totalWindowRadius := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
    have hl := log_two_mul_le_log_height_product hH hR1
    have hPositiveLimitOrScale : 0 ≤ Real.log (2 * E.H  * E.totalWindowRadius) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.totalWindowRadius : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.totalWindowRadius) ≤ 200 * E.totalWindowRadius ^ 2 * Real.log (2 * E.H * E.totalWindowRadius) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.totalWindowRadius ^ 2)
      linarith
    have h2 : 920 * ((E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) ≤ C * ((E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalWindowRadius)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

theorem abs_two_term_dot_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have h0 : 0 ≤ H := le_trans (abs_nonneg _) ha
  calc |a * b + c * e| ≤ |a * b| + |c * e| := abs_add_le _ _
    _ = |a| * |b| + |c| * |e| := by rw [abs_mul, abs_mul]
    _ ≤ H * N + H * N := add_le_add (mul_le_mul ha hb (abs_nonneg _) h0) (mul_le_mul hc he (abs_nonneg _) h0)
    _ = 2 * H * N := by ring

variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem abs_pair_coords_le_max_natAbs (p : ℤ × ℤ) :
    |p.1| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) ∧ |p.2| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := by
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _

theorem log_abs_node_eval_le_height_add (hc : IsCoprime p.1 p.2) (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN1 : 1 ≤ max p.1.natAbs p.2.natAbs := NodeDegreeTelescoping.one_le_max_natAbs_of_coprime hc
  have hu := abs_two_term_dot_le (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0) (abs_pair_coords_le_max_natAbs p).1
    (IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1) (abs_pair_coords_le_max_natAbs p).2
  have hu' : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by
    have : |E.u v p| ≤ 2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := hu
    have h2 : ((|E.u v p| : ℤ) : ℝ) ≤ ((2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr this
    simp only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h2
    exact h2
  have hpos : 0 < |(E.u v p : ℝ)| := abs_pos.mpr (by exact_mod_cast NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v)
  have hN : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by exact_mod_cast hN1
  have hH : (0 : ℝ) < E.H := by
    rcases (Nat.cast_nonneg (α := ℝ) E.H).lt_or_eq with h | h
    · exact h
    · rw [← h] at hu'; linarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ)) :=
        Real.log_le_log hpos hu'
    _ = Real.log (2 * E.H) + ht p := Real.log_mul (by positivity) (by positivity)
    _ = ht p + Real.log (2 * E.H) := by ring

theorem exists_common_divisor_bound_of_nodes (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  refine ⟨E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0, ?_, ?_, fun m h h' => NodeDegreeTelescoping.dvd_node_cross_det_of_dvd_evals hc h h'⟩
  · intro h0
    apply E.pairwise_distinct_directions hvw
    rw [E.cast v, E.cast w]
    simp only [Matrix.map_apply]
    have : ((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 : ℤ) : ℚ) = ((E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℚ) := by
      rw [sub_eq_zero] at h0; rw [h0]
    push_cast at this
    exact this
  · have ha := IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 0
    have hb := IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 1
    have hc' := IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E v 0 1
    have hd := IntegralNodeDegreeEstimates.node_matrix_entry_abs_le_height E w 0 0
    have hD : |E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0| ≤ 2 * (E.H : ℤ) * E.H := by
      have := abs_two_term_dot_le ha hb (c := -E.integralNodeMatrices v 0 1) (e := E.integralNodeMatrices w 0 0) (by rwa [abs_neg]) hd
      simpa [sub_eq_add_neg] using this
    have hD' : |((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by
      have h2 := (Int.cast_le (R := ℝ)).mpr hD
      rw [Int.cast_abs] at h2
      have e : (((2 * (E.H : ℤ) * E.H : ℤ)) : ℝ) = 2 * (E.H : ℝ) * E.H := by push_cast; ring
      rw [e] at h2
      exact h2
    rcases (abs_nonneg ((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℝ)).lt_or_eq with h | h
    · calc Real.log |((E.integralNodeMatrices v 0 0 * E.integralNodeMatrices w 0 1 - E.integralNodeMatrices v 0 1 * E.integralNodeMatrices w 0 0 : ℤ) : ℝ)|
          ≤ Real.log ((2 * (E.H : ℝ)) ^ 2) := Real.log_le_log h (by nlinarith [Nat.cast_nonneg (α := ℝ) E.H])
        _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num
    · rw [← h, Real.log_zero]
      exact mul_nonneg (by norm_num) (log_two_mul_nat_nonneg E.H)

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

variable {A : ArithmeticShukta} {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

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
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := NodeDegreeTelescoping.sum_prime_val_log_eq_log_abs hs
    rw [Finset.sum_union hPQ] at this
    unfold primeValuationLogSum
    linarith
  · rw [ArithmeticShukta.valuation_pairing_eq_sum_of_prime_cover hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.primeValuationFiltrationPairing ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := NodeDegreeTelescoping.abs_prime_pairing_le_norm_mul ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.primeValuationFiltrationPairing ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem total_node_radius_eq_card_mul {R : ℕ} (hR : ∀ v, E.R v = R) : E.totalWindowRadius = k * R := by
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, hR]

theorem centered_node_norm_le_weighted_sum (hp : E.IsOffDivisor (intPairToRatPair p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radialNorm (E.evaluationFiber (intPairToRatPair p)) ^ 2 - E.totalWindowRadius ^ 2) +
      (E.totalWindowRadius + (E.evaluationFiber (intPairToRatPair p)).slopeMoment) * ∑ v, (E.R v - (E.z v).slopeMoment) * ln v := by
  have hCenteredNormEstimate := ValuedFiltration.centered_norm_sq_eq_sub_mean_sq ((RankedSubspaceSystem.total_valuation_eq_total_mass (M := A.M)).trans A.mass) (E.evaluationFiber (intPairToRatPair p))
  have hIntegratedFormula := NodeDegreeTelescoping.generated_fiber_mean_eq_sum E hp
  have hAggregateEquality : (E.totalWindowRadius : ℝ) = k * R := by exact_mod_cast total_node_radius_eq_card_mul E hR
  have hTotalRadiusCastEqSum : (E.totalWindowRadius : ℝ) = ∑ v, (E.R v : ℝ) := by simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).slopeMoment ∧ (E.R v : ℝ) - (E.z v).slopeMoment ≤ 2 * R := by
    intro v
    have := NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.totalWindowRadius : ℝ) + (E.evaluationFiber (intPairToRatPair p)).slopeMoment ∧ (E.totalWindowRadius : ℝ) + (E.evaluationFiber (intPairToRatPair p)).slopeMoment ≤ 2 * E.totalWindowRadius := by
    have := NodeDegreeTelescoping.abs_mean_le_of_integral_cutoff (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) = E.totalWindowRadius - (E.evaluationFiber (intPairToRatPair p)).slopeMoment := by
    rw [Finset.sum_sub_distrib, hIntegratedFormula, hTotalRadiusCastEqSum]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * (t - δ v) =
      t * (E.totalWindowRadius - (E.evaluationFiber (intPairToRatPair p)).slopeMoment) - ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have hYStrict : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY hYStrict (by positivity)
  have hFirstDerivedBound : (2 * (E.totalWindowRadius : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [hAggregateEquality]; ring
  rw [hCenteredNormEstimate]
  nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

/-- The sum of the explicit node pairing errors is bounded by the node pairing budget when the constant is at least 920. -/
theorem node_pairing_errors_le_budget {C : ℝ} (hC : 920 ≤ C) (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ nodePairingErrorBudget C k R H := by
  unfold nodePairingErrorBudget
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := log_two_mul_nat_nonneg H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · have hReindexedWeightCondition : (k : ℝ) * R = 0 := by exact_mod_cast h0
    have h3 : (k : ℝ) ^ 3 * R ^ 2 = k     * ((k : ℝ) * R) ^ 2 := by ring
    have hz : (k : ℝ) ^ 3 * R ^ 2 = 0     := by rw [h3, hReindexedWeightCondition]; ring
    have e : C * (k : ℝ) ^ 3 * R ^ 2 *    Real.log (2 * H) = C * ((k : ℝ) ^ 3 * R ^ 2) * Real.log (2 * H) := by ring
    rw [e, hz, hReindexedWeightCondition]
    simp
  · have hScaleProductBound : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have hSizeComparedToOne : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero fun    h => by simp [h] at hpos
      exact_mod_cast this
    have hSummationOrLowerBound : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hsplit : Real.log (2 * H * ((k : ℝ)    * R)) = Real.log (2 * H) + Real.log ((k : ℝ) * R) :=
      Real.log_mul (by positivity) (by positivity)
    have hle : Real.log ((k : ℝ) * R) ≤ Real.log (2 * ((k : ℝ) * R)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hCastUpper : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
      have : ((k : ℝ) * R) ^ 2 = k ^ 2 * R ^    2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hL
      have : (0 : ℝ) ≤ k ^ 2 * R ^ 2 := by positivity
      nlinarith
    have hIntegralExchangeOrNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by positivity
    have hTermwiseComparison : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R)) ≤
        ((k : ℝ) * R) ^ 2 * Real.log (2 * H)    + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left hle     (by positivity : (0 : ℝ) ≤ ((k : ℝ) * R) ^ 2)
      linarith
    have e1 : 920 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ C * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) :=
      mul_le_mul_of_nonneg_right hC hIntegralExchangeOrNonneg
    have e2 : 920 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) ≤
        C * (((k : ℝ) * R) ^ 2 * Real.log (2    * ((k : ℝ) * R))) := mul_le_mul_of_nonneg_right hC hSummationOrLowerBound
    have hFirstDerivedBound : (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) := by ring
    rw [hFirstDerivedBound]
    nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem nat_cast_le_cube (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_two_mul_nat_product_nonneg (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_two_mul_nat_triple_nonneg (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

/-- The integrated pairing estimates for integral nodes hold with any constant at least 920. -/
theorem has_integral_node_pairing_bounds {C : ℝ} (hC : 920 ≤ C) : d.HasIntegralNodePairingBounds C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, hPrimeSupportCondition⟩ := exists_disjoint_node_prime_sets E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((hPrimeSupportCondition v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_two_mul_nat_nonneg E.H
  have hEqualRadiusTotal : E.totalWindowRadius = k * R := total_node_radius_eq_card_mul E hR
  have hAggregateEquality : (E.totalWindowRadius : ℝ) = k * R := by exact_mod_cast hEqualRadiusTotal
  have hpe := has_node_telescoping_degree_bound d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := terminal_node_degree_ge_sum d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ≤ E.totalWindowRadius := NodeDegreeTelescoping.centered_norm_le_norm (NodeDegreeTelescoping.convolution_fiber_has_integral_cutoff E hp)
  have hLiftWitness : ∀ v, radialNorm (E.z v).centerBySlopeMoment ≤ R := fun v => by
    have := NodeDegreeTelescoping.centered_norm_le_norm (E.int v); rwa [hR v] at this
  have hnn : ∀ v, radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment ≤ R * (k * R) := fun v => by
    rw [← hAggregateEquality]; exact mul_le_mul (hLiftWitness v) hfc dist_nonneg (Nat.cast_nonneg _)
  have hPairingComparison : ∑ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) ≤
      ∑ v, A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.primeValuationFiltrationPairing ℓ (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) ≤
        A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (hPrimeSupportCondition v).2.2 (E.evaluationFiber (intPairToRatPair p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := node_pairing_errors_le_budget hC k R E.H (fun h => by rw [← hEqualRadiusTotal] at h; exact IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E h)
  have hSummationOrLowerBound := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_mul_nat_product_nonneg k R)
  have hTermwiseComparison := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_mul_nat_triple_nonneg E.H k R)
  rw [hAggregateEquality] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := centered_node_norm_le_weighted_sum E hp hR (ht p) (ln := fun v => primeValuationLogSum (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (hPrimeSupportCondition v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAggregateEquality] at mid
    linarith [hpe.1]
  · have hu := NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v
    have h1 := ArithmeticShukta.abs_valuation_pairing_le_log_mul_norm hu (E.evaluationFiber (intPairToRatPair p)) (E.z v)
    have h2 := log_abs_node_eval_le_height_add E hc hp v
    have hCardNatPos : 0 ≤ radialNorm (E.z v).centerBySlopeMoment * radialNorm (E.evaluationFiber (intPairToRatPair p)).centerBySlopeMoment := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 hCardNatPos
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have hTerminalRelation : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (nat_cast_le_cube k) (by positivity)
    have h7 := le_abs_self (A.valuationFiltrationPairingSum (E.u v p) (E.evaluationFiber (intPairToRatPair p)) (E.z v))
    have hIntegralExchangeOrNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralNodeFamily.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ NodeDegreeTelescoping.node_int_eval_ne_zero_of_off_nodes E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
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
        have h1 := (hPrimeSupportCondition v).2.1
        by_cases statusFlagWeight : v = v₀
        · subst statusFlagWeight
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have hNormalizationStep : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, statusFlagWeight, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) *
        (primeValuationLogSum (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).slopeMoment) * primeValuationLogSum (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).slopeMoment) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hAggregateEquality] at mid
    have hDistinguishedNodeEstimate := hpe.2 v₀ hv₀ hlt
    have hb : d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) E.totalWindowRadius (E.R v₀) (p.2 / p.1) =
        d.powerRowFiltrationDefect (E.evaluationFiber (intPairToRatPair p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [hEqualRadiusTotal, hR v₀]
    rw [hb] at hDistinguishedNodeEstimate
    rw [Finset.sum_filter]
    linarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

/-- The combined node degree and reduction estimate holds at every constant above the explicit threshold. -/
theorem has_node_degree_and_reduction_bound {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.HasNodeDegreeAndReductionBound C := by
  intro k E p hp
  obtain ⟨hD, hRequiredEstimate⟩ := NodeReductionEstimates.node_degree_and_reduction_le_budget d E (by norm_num : (0 : ℝ) ≤ 90)
    (has_node_matrix_defect_bound d le_rfl) hC hp
  exact ⟨ArithmeticShukta.generated_output_of_nonzero_parameter E.toDivisorFiltrationData E.fin (NodeReductionEstimates.cast_coprime_pair_ne_zero ℚ hp), hD, hRequiredEstimate⟩

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

/-- The valuation node pairing estimate holds above the sum of the reduction and origin defect constants. -/
theorem has_valuation_node_pairing_bound {C : ℝ} (hC : 90 + 96 ≤ C) : d.HasValuationNodePairingBound C := by
  intro k E h₀
  refine ⟨FiniteJetPairings.originEvaluationDefectSum E, FiniteJetPairings.origin_eval_defect_sum_nonneg E,
    fun s => FiniteJetPairings.sum_origin_defects_le_node_budget d E (has_node_matrix_defect_bound d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact FiniteJetPairings.finite_jet_pairing_ge_profile_term d E ℓ h₀ hu hoff fin hz

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

/-- The explicit errors in the four-node estimate are bounded by 777 times the cubed total radius times its logarithm. -/
theorem abc_node_errors_le_cubic_budget {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + mulLogTwiceNat (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
        3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have hTensorPowerThreshold : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hTensorPowerThreshold
  have hOneLeTripleRadius : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hOneLeFourthRadius : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hLowerEstimate : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have hQuantityNonneg : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_double_product_le_twice (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have hAuxiliaryIdentity := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have hSummationBound := AbcNodePairings.mul_log_twice_nat_le_quadratic (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have hTotalRadiusLogNonneg : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans hLowerEstimate hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have firstCoordinate : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hTotalRadiusLogNonneg
    linarith
  have hResidueModulusGeTwo : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hTotalRadiusLogNonneg
    linarith
  have hUpperEstimate : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * mulLogTwiceNat (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have hLogarithmicErrorBound : 160 * (R₀ : ℝ) ^ 2 * X + 3 * mulLogTwiceNat (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at hAuxiliaryIdentity; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX hQuantityNonneg (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hLogarithmicErrorBound (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have fourVertexTensor : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hTotalRadiusLogNonneg
    linarith
  push_cast at m1 hSummationBound
  nlinarith

/-- The ABC node pairing estimate holds with any constant at least 777. -/
theorem has_abc_node_pairing_bound {C : ℝ} (hC : 777 ≤ C) : d.HasAbcNodePairingBound C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : AbcNodePairings.AbcNodeConfiguration a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have hAggregateEquality := h.totalWindowRadius
  have hTripleTotalRadiusEq := h.triple_total_radius_eq
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hFirstConstraint : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have hNormNonneg : PolynomialFiltrations.IsBoundedIntegralFiltration (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have hPowerRowDegreeBound := RationalDegreeComparisons.power_row_defect_le_filtration_mean d (hfin 0) hNormNonneg hca
  have log_node_abs_le_sq : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [log_node_abs_le_sq] at hPowerRowDegreeBound
  have hb := h.filteredCoefficientSubmodule d hPowerRowDegreeBound
  have hab' := h.strictThresholdStep d (has_node_telescoping_degree_bound d (le_refl 200))
  have hg := IntegralNodeDegreeEstimates.adjusted_node_degree_ge_filtration_sum h.recoverAtThreePoints d ν (show 2 * h.recoverAtThreePoints.totalWindowRadius ≤ 2 * E.totalWindowRadius by rw [hTripleTotalRadiusEq, hAggregateEquality]; omega)
  have hH : h.recoverAtThreePoints.H = 1 := rfl
  have h3 : ∑ v, -d.localPointAdjustedFiltrationDegree ν (h.recoverAtThreePoints.z v) = -(d.localPointAdjustedFiltrationDegree ν (E.z 0) + d.localPointAdjustedFiltrationDegree ν (E.z 1) + d.localPointAdjustedFiltrationDegree ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := abc_node_errors_le_cubic_budget hR₀ hR₁ hAggregateEquality
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have hFourthLogErrorLe : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.totalWindowRadius : ℝ) ^ 3 * Real.log (2 * E.totalWindowRadius) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.totalWindowRadius : ℝ)) = ((2 * E.totalWindowRadius : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have hLimitSubsetOrScaledLe := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates

theorem bump_error_le_optimized_bound {β B a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 2 = B * √B) (hB0 : 0 ≤ B) (ha : 0 < a)
    (hShiftNonneg : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hStrictNondegeneracy : 0 < β := by linarith
  have hPenaltyNonneg : 0 < Λ := by rw [hΛ]; positivity
  have hPenaltyMulRadiusEq : Λ * ϱ = 2 * β * a := by rw [hΛ]; field_simp
  have hs0 : 0 ≤ √(ε / Λ) := Real.sqrt_nonneg _
  have hComplexSumBound : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (div_nonneg hε hPenaltyNonneg.le)
  have hErrorSqRelation : ε = Λ * √(ε / Λ) ^ 2 := by rw [hComplexSumBound]; field_simp
  generalize √(ε / Λ) = s at hs0 hErrorSqRelation ht
  have hw0 : 0 ≤ 2 * a / Λ + 8 * s := by positivity
  have hProximityUpperBound : t ≤ √B * (2 * a / Λ + 8 * s) := by
    have h1 : t ^ 2 ≤ (√B * (2 * a / Λ + 8 * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB0]; exact ht
    have h2 : 0 ≤ √B * (2 * a / Λ + 8 * s) := mul_nonneg (Real.sqrt_nonneg _) hw0
    nlinarith
  have hBlockDistanceContributionLe : B * a * t ≤ a * β ^ 2 * (2 * a / Λ + 8 * s) := by
    have := mul_le_mul_of_nonneg_left hProximityUpperBound (by positivity : (0 : ℝ) ≤ B * a)
    rw [hB]
    calc B * a * t ≤ B * a * (√B * (2 * a / Λ + 8 * s)) := this
      _ = a * (B * √B) * (2 * a / Λ + 8 * s) := by ring
  have hScaledProductEstimate : a * β ^ 2 * (2 * a / Λ) = β * a * ϱ := by
    rw [hΛ]; field_simp
  have hε' : 8 * β ^ 2 * ε * ϱ = 16 * β ^ 3 * a * s ^ 2 := by
    calc 8 * β ^ 2 * ε * ϱ = 8 * β ^ 2 * s ^ 2 * (Λ * ϱ) := by rw [hErrorSqRelation]; ring
      _ = 16 * β ^ 3 * a * s ^ 2 := by rw [hPenaltyMulRadiusEq]; ring
  have hNormOrOrbitWitness : 8 * a * β ^ 2 * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    have hsq : 0 ≤ β * a * (ϱ - 4 * β * s) ^ 2 := by positivity
    have h3 : 8 * a * β ^ 2 * s * ϱ ≤ (β * a * ϱ + 8 * β ^ 2 * ε) * ϱ := by nlinarith
    exact le_of_mul_le_mul_right h3 hShiftNonneg
  have hMidpointCalculation : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    calc Λ / 2 * ϱ ^ 2 = (Λ * ϱ) * ϱ / 2 := by ring
      _ = β * a * ϱ := by rw [hPenaltyMulRadiusEq]; ring
  have hErrorUpper : ε ≤ β ^ 2 * ε := by
    have : (1 : ℝ) ≤ β ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem log_grid_size_le_log_block_budget {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have hx : 1 ≤ R * B * a := by
    have : 1 ≤ R * B := by nlinarith
    nlinarith
  have hCellCircuitBounds : 1 ≤ B * a ^ 2 := by nlinarith
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * B * a ^ 2 by positivity)
  have hc1 : (1 : ℝ) ≤ ⌈2 * B * a ^ 2⌉₊ := by
    have : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h1 : 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 6 * (R * B * a ^ 2) := by nlinarith
  have h2 : R * B * a ^ 2 ≤ (R * B * a) ^ 2 := by
    have : 1 ≤ R * B := by nlinarith
    have h0 : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  have h3 : 6 * (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 4 := by
    have e1 : (R * B * a) ^ 2 ≤ (2 + R * B * a) ^ 2 := by nlinarith
    have e2 : (9 : ℝ) ≤ (2 + R * B * a) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < 2 * R * ⌈2 * B * a ^ 2⌉₊ := by positivity
  calc Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ Real.log ((2 + R * B * a) ^ 4) :=
        Real.log_le_log hpos (by nlinarith)
    _ = 4 * Real.log (2 + R * B * a) := by rw [Real.log_pow]; norm_num

/-- The three-quarter and three-half powers of the block count satisfy the identities and bounds used in the penalty estimate. -/
theorem block_three_quarters_power_bounds {B : ℝ} (hB : 1 ≤ B) :
    ((B ^ (3 / 4 : ℝ)) ^ 2 = B ^ (3 / 2 : ℝ)) ∧ (B ^ (3 / 2 : ℝ) = B * √B) ∧ 1 ≤ B ^ (3 / 4 : ℝ) ∧
      B ^ (3 / 4 : ℝ) ≤ B ∧ B ≤ B ^ (3 / 2 : ℝ) := by
  have hB0 : 0 ≤ B := by linarith
  refine ⟨?_, ?_, Real.one_le_rpow hB (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  · calc B ^ (3 / 4 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B := Real.rpow_one B
  · calc B = B ^ (1 : ℝ) := (Real.rpow_one B).symm
      _ ≤ B ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.UniformDegreeEstimates
open Shukta Shukta.ArithmeticShukta MetricCone

variable {A : ArithmeticShukta} (d : ShuktaDegree A)

theorem bounded_inv_nat_grid_of_cutoff {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : PolynomialFiltrations.IsBoundedIntegralFiltration y R) : IsBoundedGridFiltration y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have hRoundedScaleBound : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left hRoundedScaleBound (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

/-- A finitely generated filtration on every reciprocal integer grid satisfies the blockwise adjusted degree bound with an explicit logarithmic remainder. -/
theorem neg_adjusted_degree_le_block_bound {B : ℕ} [NeZero B] {I : Fin B → Finset RichIndex}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : PrimeLocalPointFamily A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, BlockwiseDegreeEstimates.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hReindexedFiltrationControl : ∀ N : ℕ, 0 < N → IsBoundedGridFiltration y (N : ℝ)⁻¹ R)
    (hCenteredNormEstimate : radialNorm y.centerBySlopeMoment ≤ R) :
    -d.localPointAdjustedFiltrationDegree ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radialNorm y.centerBySlopeMoment +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨hExponentOrBudgetBound, hBlockPowerEqMulSqrt, hOneLeScale, hScaleLeBlockCount, hBlockCountLePowerOrEq⟩ := block_three_quarters_power_bounds hB1
  have ha0 : 0 ≤ a := le_trans (BlockwiseDegreeEstimates.prime_block_size_nonneg ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have hCardNatPos : 0 ≤ radialNorm y.centerBySlopeMoment := dist_nonneg
  have hZeroCondition : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogLowerBound : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have hLowerEstimate : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans hLowerEstimate hLogLowerBound
  have hScaledPairingBound : -d.localPointAdjustedFiltrationDegree ν y ≤ B * a * radialNorm y.centerBySlopeMoment := by
    have := BlockwiseDegreeEstimates.neg_adjusted_degree_le_block_size d ν c size_le Finset.univ hLeftFiltrationGenerated
    rwa [BlockwiseDegreeEstimates.selected_local_points_univ] at this
  have hSummationOrLowerBound : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radialNorm y.centerBySlopeMoment := by positivity
  have hGrowthOrNonneg : (0 : ℝ) ≤ C := by linarith
  by_cases hScaledProfileCases : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * radialNorm y.centerBySlopeMoment ≤ B * R := by
      rcases hScaledProfileCases with h | h
      · have : a * radialNorm y.centerBySlopeMoment ≤ 1 * R := mul_le_mul h hCenteredNormEstimate hCardNatPos (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : radialNorm y.centerBySlopeMoment ≤ 0 := by rw [h] at hCenteredNormEstimate; simpa using hCenteredNormEstimate
        have : radialNorm y.centerBySlopeMoment = 0 := le_antisymm this hCardNatPos
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right hBlockCountLePowerOrEq hZeroCondition
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) hGrowthOrNonneg
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at hScaledProfileCases
    obtain ⟨hFirstConstraint, hRadiusNeZero⟩ := hScaledProfileCases
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hRadiusNeZero
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with hDualFrequencyDef
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with hDiscretizationSizeDef
    have hGridSizeLowerBound : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with hScaleLowerBoundDef
    have hδ : 0 < δ := inv_pos.mpr hN'
    have hGridRadiusRescale : ((R * N : ℕ) : ℝ) * δ = R := by rw [hScaleLowerBoundDef]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hRadiusNeZero hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := radialNorm y.centerBySlopeMoment + 1 / a with hEnlargedRadiusDef
    have hShiftNonneg : 0 < ϱ := by positivity
    have hScaleProductGeOne : 1 ≤ a * ϱ := by
      rw [hEnlargedRadiusDef, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le hCardNatPos
      linarith
    set Λ := 2 * β * a / ϱ with hPenaltyParameterDef
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with hApproximationErrorDef
    have hLogScaleBound : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ BlockwiseDegreeEstimates.IsScaledIntegral A δ (((R * N : ℕ) : ℝ) * δ) := ⟨hLeftFiltrationGenerated, by rw [hGridRadiusRescale]; exact hReindexedFiltrationControl N hN⟩
    obtain ⟨t, ht, hComparisonUpperBound⟩ := BlockwiseDegreeEstimates.profileQuantile_bounded_on_Ioc d ν c hI fixed size_le (has_grid_box_defect_lower_bound d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have hSquaredScaleEstimate : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [hExponentOrBudgetBound, hBlockPowerEqMulSqrt]
    have hch := bump_error_le_optimized_bound hOneLeScale hSquaredScaleEstimate (Nat.cast_nonneg B) ha hShiftNonneg hε.le rfl ht
    have hCenteredNormSqLeRadiusSq : radialNorm y.centerBySlopeMoment ^ 2 ≤ ϱ ^ 2 := by
      have : radialNorm y.centerBySlopeMoment ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [hEnlargedRadiusDef]; linarith
      exact pow_le_pow_left₀ hCardNatPos this 2
    have hQuadraticPenaltyLe : Λ / 2 * radialNorm y.centerBySlopeMoment ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left hCenteredNormSqLeRadiusSq (by positivity)
    have idempotent_sub_one_mem_prime_pow : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [hScaleLowerBoundDef, div_inv_eq_mul]
      have hm := log_grid_size_le_log_block_budget hR1 hB1 hFirstConstraint.le
      have hPenaltyMulMeshLeOne : Λ * δ ≤ 1 := by
        rw [hPenaltyParameterDef, hScaleLowerBoundDef, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right hScaleLeBlockCount ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left hScaleProductGeOne (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right hGridSizeLowerBound hShiftNonneg.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [hApproximationErrorDef, hGridRadiusRescale, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left hPenaltyMulMeshLeOne (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.localPointAdjustedFiltrationDegree ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have hShiftNonnegAlt : 3 * β * a * ϱ = 3 * β * a * radialNorm y.centerBySlopeMoment + 3 * β := by
      rw [hEnlargedRadiusDef]; field_simp
    have hLinearScaleLeQuadratic : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left hOneLeScale (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have hFirstDerivedBound : β ^ 2 = β * β := sq β
      linarith [e1, e2, hFirstDerivedBound]
    have hStrictNondegeneracy : 0 ≤ β ^ 2 := sq_nonneg β
    have hArithmeticRewrite : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left idempotent_sub_one_mem_prime_pow (by positivity)
    have hfin : -d.localPointAdjustedFiltrationDegree ν y ≤ 3 * β * a * radialNorm y.centerBySlopeMoment + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [hExponentOrBudgetBound] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * radialNorm y.centerBySlopeMoment ≤ 5 * β * a * radialNorm y.centerBySlopeMoment := by
      have : 0 ≤ β * a * radialNorm y.centerBySlopeMoment := by positivity
      linarith
    have hTerminalRelation : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

/-- The blockwise adjusted degree estimate holds with any constant above the explicit grid error threshold. -/
theorem has_blockwise_adjusted_degree_bound {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.HasBlockwiseAdjustedDegreeBound C := by
  intro B I g ν c a hI hfix hsize y R hLeftFiltrationGenerated hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have hTransportedSupportFixed : ∀ ℓ ∈ (BlockwiseDegreeEstimates.move ν g⁻¹).supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))),
      h • (BlockwiseDegreeEstimates.move ν g⁻¹).n ℓ = (BlockwiseDegreeEstimates.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, BlockwiseDegreeEstimates.size (BlockwiseDegreeEstimates.move ν g⁻¹) c i ≤ a := fun i => by
    rw [BlockwiseDegreeEstimates.prime_block_size_move_eq]; exact hsize i
  have key := neg_adjusted_degree_le_block_bound d hI (BlockwiseDegreeEstimates.move ν g⁻¹) c hTransportedSupportFixed hsize' hC
    (y := A.toFilteredSubspaceSystem.actOnFiltration g⁻¹ y) (hLeftFiltrationGenerated.actOnFiltration g⁻¹)
    (fun N hN => BlockwiseDegreeEstimates.bounded_grid_of_renaming_action g⁻¹ (bounded_inv_nat_grid_of_cutoff hN hy))
    (by rw [BlockwiseDegreeEstimates.centered_norm_renaming_eq]; exact NodeDegreeTelescoping.centered_norm_le_norm hy)
  rw [BlockwiseDegreeEstimates.adjusted_degree_move_act_eq d ν g⁻¹ hLeftFiltrationGenerated, BlockwiseDegreeEstimates.centered_norm_renaming_eq] at key
  exact key

end ShuktaAnalysis.UniformDegreeEstimates
end
end
end

section
@[expose] public section

namespace ShuktaAnalysis.UniformDegreeEstimates

/-- Proves that every ShuktaDegree on an ArithmeticShukta satisfies all axioms of the degree-2000 bound. -/
theorem shuktaDegree_satisfies_bound_2000 : ∀ (A : Shukta.ArithmeticShukta) (d : Shukta.ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000 := fun _ d =>
  { nonneg := by norm_num
    discretized_realization_degree_bound := has_discretized_degree_bound d discretized_degree_constant_le_2000
    box := has_grid_box_defect_lower_bound d (by norm_num)
    blockwise_adjusted_degree_bound := has_blockwise_adjusted_degree_bound d (by norm_num)
    node_degree_bound :=    has_node_degree_bound d (by norm_num)
    integral_node_pairing_bounds :=    has_integral_node_pairing_bounds d (by norm_num)
    goodReduction := has_weighted_node_reduction_errors d (by norm_num)
    node := has_node_degree_and_reduction_bound d (by norm_num)
    valuation_node_pairing_bound := has_valuation_node_pairing_bound d (by norm_num)
    abc_node_pairing_bound := has_abc_node_pairing_bound d (by norm_num) }

end ShuktaAnalysis.UniformDegreeEstimates
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone DigitFiltrations

theorem cast_int_matrix_from_cols (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    castIntMatrix R (Matrix.fromCols a b) = Matrix.fromCols (castIntMatrix R a) (castIntMatrix R b) := by
  ext i j
  cases j <;> rfl

theorem left_block_projection_eq_selector (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : leftBlockProjectionMatrix ι κ = coordinateSelectorMatrix ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [leftBlockProjectionMatrix, coordinateSelectorMatrix]

theorem cast_left_projection_eq_from_cols (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    castIntMatrix R (leftBlockProjectionMatrix ι κ) = coordinateSelectorMatrix R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [castIntMatrix, leftBlockProjectionMatrix, coordinateSelectorMatrix]

theorem local_base_shift_one_eq_prime_image {A : ArithmeticShukta} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (ClosedSubspaceSystem.isSaturated_base_pow_and_rank (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.local_scalar_map_eq_valuation_shift P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem rel_le_base_shift_one_ne_top (T : ClosedSubspaceSystem) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.approx_tensor_pow 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (ClosedSubspaceSystem.isSaturated_base_pow_and_rank (T := T) (ι := ι)).1.rel_shift_closed_eq (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.rel_le_rel_of_left_le hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

/-- Bounds the local image rank by the rank of the corresponding residue matrix image. -/
theorem local_map_rank_le_residue_image_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) ≤ RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.degree_direct_sum_of_generated ⊤ with hS₂
  have hDenomFactorization : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (ClosedSubspaceSystem.isSaturated_base_pow_and_rank (T := T) (ι := κ)).1.1
  have hImageSetIdentity : S₂.map (castIntMatrix ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro z _
    rw [SubspaceSystem.Sub.mem_subspace_map]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [SubspaceSystem.Sub.mem_subspace_direct_sum]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [cast_int_matrix_from_cols, generated_action_fromCols_apply]
      funext k
      simp only [Pi.add_apply, generated_subspace_action_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [castIntMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ hDenomFactorization, _root_.one_smul]
      · intro b _ hb
        simp only [castIntMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have hPrimeMultipleReducesToZero : castIntMatrix (primeFieldAlgClosure P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [castIntMatrix, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have integerNodeProjectiveConv : (A.red P S₂).map (castIntMatrix (primeFieldAlgClosure P) u) = (A.red P S).map (castIntMatrix (primeFieldAlgClosure P) t) := by
    rw [hS₂, A.reduction_preserves_direct_sum, ArithmeticShukta.red_top_eq_top, hu, cast_int_matrix_from_cols, hPrimeMultipleReducesToZero, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols,
      SubspaceSystem.Sub.subspace_map_zero, sup_bot_eq]
  have hAugmentedLocalImage : (A.localSubspaceOrderHom P S₂).map u = (A.localSubspaceOrderHom P S).map t ⊔ T.approx_tensor_pow 1 (T.o.pow κ) := by
    rw [hS₂, A.localization_preserves_direct_sum, ArithmeticShukta.local_subspace_map_top, hu, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, local_base_shift_one_eq_prime_image]
  have key := (A.reduction_map_le_and_defect_le P u S₂).2
  rw [hImageSetIdentity, ArithmeticShukta.red_top_eq_top, ArithmeticShukta.local_subspace_map_top, integerNodeProjectiveConv, hAugmentedLocalImage] at key
  set Y := (A.localSubspaceOrderHom P S).map t with hPlaceScaleFamilyDef
  set Z := (A.red P S).map (castIntMatrix (primeFieldAlgClosure P) t) with hComparisonObjectDef
  set targetLevelOneLattice := T.approx_tensor_pow 1 (T.o.pow κ) with hTargetShiftDef
  have hY : Y ≤ T.o.pow κ := SaturationCalculus.map_le_base_pow_of_le t (A.local_image_pure_and_rank_eq P S).1.2.1
  have hπ : targetLevelOneLattice ≤ T.o.pow κ := T.shift_le_self_of_nonneg 1 zero_le_one _ hmem
  have hSummationOrLowerBound : T.rel (T.o.pow κ) targetLevelOneLattice = T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) + T.rel Y targetLevelOneLattice := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.rel_sup_right_eq]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) targetLevelOneLattice ≠ ⊤ := rel_le_base_shift_one_ne_top T (le_refl (T.o.pow κ))
  have hRestrictedRelation : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) targetLevelOneLattice := by
    have e1 : RankedSubspaceSystem.subspaceRank (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.endomorphismRank (T.o.pow κ) := by
      rw [← ArithmeticShukta.red_top_eq_top P (A := A) (ι := κ), A.reduction_preserves_rank, ← (A.local_image_pure_and_rank_eq P ⊤).2, ArithmeticShukta.local_subspace_map_top]
    have f1 := RankedSubspaceSystem.relative_rank_ne_top (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) ≠ ⊤ := ne_top_of_le_ne_top f2 (hSummationOrLowerBound ▸ le_self_add)
  have hle : T.rel Y targetLevelOneLattice ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) + T.rel Y targetLevelOneLattice ≤ T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) + T.rel Y targetLevelOneLattice = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← hSummationOrLowerBound, ← hRestrictedRelation, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ targetLevelOneLattice) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) hle

theorem base_shift_le_matrix_pullback {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t := by
  rw [local_base_shift_one_eq_prime_image, local_base_shift_one_eq_prime_image, ← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_map_map_eq_mul]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ (SaturationCalculus.map_le_base_pow_of_le t le_rfl)

/-- The rank of a saturated local subspace splits into its image rank and the rank of its intersection with the shifted-base pullback. -/
theorem local_rank_eq_image_add_shift_pullback {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.IsSaturatedSubspace X)
    (t : Matrix κ ι ℤ) (hπ : T.approx_tensor_pow 1 (T.o.pow ι) ≤ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) :
    T.endomorphismRank X = T.endomorphismRank (X.map t) + T.endomorphismRank (X ⊓ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) := by
  set sourceBaseShift := T.approx_tensor_pow 1 (T.o.pow ι) with hSourceShiftDef
  set targetBaseShift := T.approx_tensor_pow 1 (T.o.pow κ) with hTargetBaseShiftDef
  set W := X ⊓ targetBaseShift.pullbackTensorValuation t with hW
  have h1 : X ⊓ sourceBaseShift ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X sourceBaseShift = T.rel (X.map t) targetBaseShift + T.rel W sourceBaseShift := by
    rw [← T.rel_eq_rel_inf_right X sourceBaseShift, T.rel_add h1 h2, T.rel_eq_rel_inf_right X, T.rel_matrix_map_eq_comap]
    congr 1
    apply T.rel_eq_of_inf_eq
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X sourceBaseShift ≠ ⊤ := rel_le_base_shift_one_ne_top T hX.2.1
  have ha : T.rel (X.map t) targetBaseShift ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W sourceBaseShift ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X sourceBaseShift).toReal = (T.rel (X.map t) targetBaseShift).toReal + (T.rel W sourceBaseShift).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

/-- Bounds the local rank of the intersection with the shifted-base pullback by a rank in the residue system. -/
theorem local_shift_pullback_rank_le {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.endomorphismRank (A.localSubspaceOrderHom P S ⊓ ((A.pl P).T.approx_tensor_pow 1 ((A.pl P).T.o.pow κ)).pullbackTensorValuation t) ≤
      RankedSubspaceSystem.subspaceRank (M := (A.res P).M) (A.red P S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.degree_direct_sum_of_generated ⊤ ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ u') ⊥ with hK
  have hA := local_map_rank_le_residue_image_rank P (leftBlockProjectionMatrix ι κ) K
  have hLocalKernelFormula : A.localSubspaceOrderHom P K = (A.localSubspaceOrderHom P S).degree_direct_sum_of_generated (T.o.pow κ) ⊓ SubspaceSystem.Sub.pullbackTensorValuation u' ⊥ := by
    rw [hK, show S.degree_direct_sum_of_generated ⊤ ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ u') ⊥ = ArithmeticShukta.integerMatrixKernelPart u' (S.degree_direct_sum_of_generated ⊤) from rfl,
      ArithmeticShukta.loc_int_kernel_part_eq P u' _, A.localization_preserves_direct_sum, ArithmeticShukta.local_subspace_map_top]
  have h1 : A.localSubspaceOrderHom P S ⊓ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t ≤ (A.localSubspaceOrderHom P K).map (leftBlockProjectionMatrix ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [hLocalKernelFormula, SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    have hMemLocalSubspaceImage : x ∈ (A.localSubspaceOrderHom P S).1 := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 inf_le_left hx
    have hxt : x ∈ ((T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t).1 := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 inf_le_right hx
    rw [SubspaceSystem.Sub.mem_subspace_pullback, local_base_shift_one_eq_prime_image, SubspaceSystem.Sub.mem_subspace_map] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [SubspaceSystem.Sub.mem_subspace_map]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.localSubspaceOrderHom P S).degree_direct_sum_of_generated (T.o.pow κ)).1 := by
        rw [SubspaceSystem.Sub.mem_subspace_direct_sum]
        exact ⟨hMemLocalSubspaceImage, hy⟩
      have hComparisonInequality : Sum.elim x y ∈ (SubspaceSystem.Sub.pullbackTensorValuation u' (⊥ : T.Sub κ)).1 := by
        rw [SubspaceSystem.Sub.mem_subspace_pullback, generated_action_fromCols_apply]
        show generated_subspace_action T.W t x + generated_subspace_action T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [generated_subspace_action_neg_apply, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [SubspaceSystem.Sub.coe_subspace_inf]
      exact ⟨hm1, hComparisonInequality⟩
    · rw [left_block_projection_eq_selector, selector_matrix_action_apply]
      rfl
  have h2 : (A.red P K).map (castIntMatrix (primeFieldAlgClosure P) (leftBlockProjectionMatrix ι κ)) ≤
      A.red P S ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) t) ⊥ := by
    have hK' := ArithmeticShukta.red_inf_comap_le P u' (S.degree_direct_sum_of_generated ⊤) ⊥
    rw [A.reduction_preserves_direct_sum, ArithmeticShukta.red_top_eq_top, ArithmeticShukta.red_bot_eq_bot] at hK'
    refine (SubspaceSystem.Sub.subspace_map_mono _ hK').trans ?_
    rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    rw [SubspaceSystem.Sub.mem_subspace_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hCriticalValueCondition : z ∈ ((A.red P S).degree_direct_sum_of_generated ⊤).1 := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 inf_le_left hz
    have hz2 : z ∈ (SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) u') ⊥).1 := SubspaceSystem.Sub.subspace_le_iff_coe_le.1 inf_le_right hz
    rw [SubspaceSystem.Sub.coe_subspace_inf]
    rw [SubspaceSystem.Sub.mem_subspace_direct_sum] at hCriticalValueCondition
    rw [SubspaceSystem.Sub.mem_subspace_pullback, cast_int_matrix_from_cols, generated_action_fromCols_apply] at hz2
    have hpr : generated_subspace_action (A.res P).M.W (castIntMatrix (primeFieldAlgClosure P) (leftBlockProjectionMatrix ι κ)) z = fun i => z (.inl i) := by
      rw [cast_left_projection_eq_from_cols, selector_matrix_action_apply]
    rw [hpr]
    have h0 : castIntMatrix (primeFieldAlgClosure P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [castIntMatrix, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, generated_subspace_action_zero_apply, add_zero] at hz2
    have hComparisonInequality : (fun i => z (.inl i)) ∈ (SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix (primeFieldAlgClosure P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [SubspaceSystem.Sub.mem_subspace_pullback]
      exact hz2
    exact ⟨hCriticalValueCondition.1, hComparisonInequality⟩
  have hW : T.endomorphismRank (A.localSubspaceOrderHom P S ⊓ (T.approx_tensor_pow 1 (T.o.pow κ)).pullbackTensorValuation t) ≤ T.endomorphismRank ((A.localSubspaceOrderHom P K).map (leftBlockProjectionMatrix ι κ)) :=
    ENNReal.toReal_mono (rel_le_base_shift_one_ne_top T (SaturationCalculus.map_le_base_pow_of_le _ (A.local_image_pure_and_rank_eq P K).1.2.1))
      (T.rel_le_rel_of_left_le h1 _)
  exact hW.trans (hA.trans ((RankedSubspaceSystem.strictMono_subspace_rank (M := (A.res P).M)).monotone h2))

/-- Identifies the residue matrix image rank with the local endomorphism rank of the integral matrix image. -/
theorem residue_image_rank_eq_local_map_rank {A : ArithmeticShukta} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    RankedSubspaceSystem.subspaceRank (M := (A.res P).M) ((A.red P S).map (castIntMatrix _ t)) = (A.pl P).T.endomorphismRank ((A.localSubspaceOrderHom P S).map t) := by
  apply le_antisymm
  · have hsplit := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := (A.res P).M) (castIntMatrix (primeFieldAlgClosure P) t) (A.red P S)
    have hrk := local_rank_eq_image_add_shift_pullback (A.local_image_pure_and_rank_eq P S).1 t (base_shift_le_matrix_pullback P t)
    have hk := local_shift_pullback_rank_le P t S
    have hlg : RankedSubspaceSystem.subspaceRank (M := (A.res P).M) (A.red P S) = (A.pl P).T.endomorphismRank (A.localSubspaceOrderHom P S) := by
      rw [A.reduction_preserves_rank, (A.local_image_pure_and_rank_eq P S).2]
    linarith
  · exact local_map_rank_le_residue_image_rank P t S

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.ExactJoinEmbeddings
open Shukta MeasureTheory

theorem isLUB_range_pointwise_sup {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem finite_step_range_sup {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem finite_range_step_translate {b : ValuedFiltration 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.translateLevels r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

/-- The local point of a join of finite-step filtrations equals the join of the local points when the local map preserves their step joins. -/
theorem place_point_sup_eq_of_step_joins {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) :
    (v.filtrationLift (a ⊔ b)).pt.1 = (v.filtrationLift a).pt.1 ⊔ (v.filtrationLift b).pt.1 := by
  have key : (fun β : ℝ => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom ((a ⊔ b).step β))) =
      fun β => v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (a.step β)) ⊔ v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (b.step β)) := by
    funext β
    show v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (a.step β ⊔ b.step β)) = _
    rw [hex, ClosedSubspaceSystem.shift_sup_closed (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.finite_range_lift_spec (a ⊔ b) (finite_step_range_sup ha hb)
  rw [key] at h1
  exact h1.unique (isLUB_range_pointwise_sup (v.finite_range_lift_spec a ha) (v.finite_range_lift_spec b hb))

theorem filtration_shift_rel_eq_mean_sub (a b : ValuedFiltration 𝔏) (r : ℝ) : ValuedFiltration.local_scalar_map_eq_valuation_shift a b r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  rw [ValuedFiltration.slope_moment_eq_integral_strict_center, ValuedFiltration.slope_moment_eq_integral_strict_center,
    ← integral_sub (ValuedFiltration.integrable_val_step_sub_strict_baseline _) (ValuedFiltration.integrable_val_step_sub_strict_baseline _)]
  unfold ValuedFiltration.local_scalar_map_eq_valuation_shift
  congr 1
  funext c
  have e1 : (a ⊔ b.translateLevels r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.translateLevels r).step c = b.step (c - r) := rfl
  rw [ContinuousValuedLattice.rel_eq_val_sup_sub, e1, e2]
  ring

/-- The relative rank of two local filtration points after a shift is a difference of means when local joins are exact on steps. -/
theorem local_shift_rel_eq_mean_sub_of_join {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift (v.filtrationLift a) (v.filtrationLift b) r = (a ⊔ b.translateLevels r).slopeMoment - (b.translateLevels r).slopeMoment := by
  have hSubgradBound : ShiftedValuedLattice.shift r (v.filtrationLift b).pt = (v.filtrationLift (b.translateLevels r)).pt := by
    apply Subtype.ext
    rw [v.filtration_lift_translate]
    show ((v.T.toShiftedLatticeSystem.shift r Unit) (v.filtrationLift b).pt).1 = _
    rw [v.T.shift_eq_lattice_shift_neg (-r) (v.filtrationLift b).pt, neg_neg]
  have hex' : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ (b.translateLevels r).step c') =
      v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom ((b.translateLevels r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.filtrationLift a).pt ⊔ (v.filtrationLift (b.translateLevels r)).pt = (v.filtrationLift (a ⊔ b.translateLevels r)).pt := by
    apply Subtype.ext
    rw [place_point_sup_eq_of_step_joins v ha (finite_range_step_translate hb r) hex']
    rfl
  unfold ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift
  rw [hSubgradBound, ContinuousValuedLattice.rel_eq_val_sup_sub, hj]
  show v.integerMatrixDegreeDefect (v.filtrationLift (a ⊔ b.translateLevels r)) - v.integerMatrixDegreeDefect (v.filtrationLift (b.translateLevels r)) = _
  rw [v.degree_defect_lift_eq_mean, v.degree_defect_lift_eq_mean]

/-- Exactness of local joins on two finite step ranges makes their place embedding preserve distance. -/
theorem dist_place_points_eq_of_step_joins {a b : ValuedFiltration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.localSubspaceOrderHom (a.step c ⊔ b.step c') = v.localSubspaceOrderHom (a.step c) ⊔ v.localSubspaceOrderHom (b.step c')) :
    dist (v.filtrationLift a) (v.filtrationLift b) = dist a b := by
  have hex' : ∀ c c', v.localSubspaceOrderHom (b.step c ⊔ a.step c') = v.localSubspaceOrderHom (b.step c) ⊔ v.localSubspaceOrderHom (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ValuedFiltration.dist_eq_sqrt_integrated_shift_loss]
  simp_rw [local_shift_rel_eq_mean_sub_of_join v ha hb hex, local_shift_rel_eq_mean_sub_of_join v hb ha hex', filtration_shift_rel_eq_mean_sub]

end ShuktaAnalysis.ExactJoinEmbeddings
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis
open Shukta

section Frame
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Forms the coordinate box of filtration steps indexed by a descending sequence of consecutive levels. -/
def filtrationFrameSubspace (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  PolynomialFiltrations.coordinateProduct fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem mem_filtration_frame_iff {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (filtrationFrameSubspace z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  PolynomialFiltrations.mem_coordinate_product_iff _ _

theorem action_linear_mul_matrix_apply (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    generated_subspace_action M.W (PolynomialFiltrations.linearPolynomialMulMatrix α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [generated_subspace_action_apply]
  simp only [PolynomialFiltrations.linearPolynomialMulMatrix, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section IsFiniteStepPresentation
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem add_const_mem_unit_subspace {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem smul_const_mem_unit_subspace {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem sub_const_mem_unit_subspace {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem zero_fun_mem_unit_subspace (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem mem_step_of_level_le (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  SubspaceSystem.Sub.subspace_le_iff_coe_le.1 (z.anti h) hu

theorem frame_le_pullback_linear_mul (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    filtrationFrameSubspace z c e ≤ SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (filtrationFrameSubspace z c (e + 1)) := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  rw [mem_filtration_frame_iff] at hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback, mem_filtration_frame_iff]
  intro i
  rw [action_linear_mul_matrix_apply]
  apply add_const_mem_unit_subspace
  · split_ifs with h
    · apply smul_const_mem_unit_subspace
      refine mem_step_of_level_le z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact zero_fun_mem_unit_subspace _
  · split_ifs with h
    · exact smul_const_mem_unit_subspace β (hx ⟨i, h⟩)
    · exact zero_fun_mem_unit_subspace _

theorem frame_pullback_mul_X_eq (z : M.F) (c : ℤ) (e : ℕ) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (1 : K) 0 e) (filtrationFrameSubspace z (c + 1) (e + 1)) = filtrationFrameSubspace z c e := by
  apply le_antisymm
  · rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    rw [SubspaceSystem.Sub.mem_subspace_pullback, mem_filtration_frame_iff] at hx
    rw [mem_filtration_frame_iff]
    intro j
    have statusFlagWeight : generated_subspace_action M.W (PolynomialFiltrations.linearPolynomialMulMatrix (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [action_linear_mul_matrix_apply, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [statusFlagWeight] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
    intro x hx
    rw [mem_filtration_frame_iff] at hx
    rw [SubspaceSystem.Sub.mem_subspace_pullback, mem_filtration_frame_iff]
    intro i
    rw [action_linear_mul_matrix_apply]
    apply add_const_mem_unit_subspace
    · split_ifs with h
      · apply smul_const_mem_unit_subspace
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact zero_fun_mem_unit_subspace _
    · split_ifs with h
      · rw [zero_smul]; exact zero_fun_mem_unit_subspace _
      · exact zero_fun_mem_unit_subspace _

end IsFiniteStepPresentation

section IsOffDivisor
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem frame_pullback_linear_of_const_ne_zero (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (filtrationFrameSubspace z c (e + 1)) = filtrationFrameSubspace z c e := by
  refine le_antisymm ?_ (frame_le_pullback_linear_mul z c e α β)
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le]
  intro x hx
  rw [SubspaceSystem.Sub.mem_subspace_pullback, mem_filtration_frame_iff] at hx
  rw [mem_filtration_frame_iff]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [action_linear_mul_matrix_apply, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := smul_const_mem_unit_subspace β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [action_linear_mul_matrix_apply, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have hSmulComponentMem : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply smul_const_mem_unit_subspace
        refine mem_step_of_level_le z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := sub_const_mem_unit_subspace h1 hSmulComponentMem
        have hSecondDerivedBound : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [hSecondDerivedBound]
        exact h4
      have h5 := smul_const_mem_unit_subspace β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end IsOffDivisor

section Transport
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Transports pullback by a linear multiplication matrix through an invertible symmetric power coordinate change. -/
theorem pullback_linear_map_symm_power {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix α β e) (SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g (e + 1)) D) =
      SubspaceSystem.Sub.map (PolynomialFiltrations.homogeneousSubstitutionMatrix g e)
        (SubspaceSystem.Sub.pullbackTensorValuation (PolynomialFiltrations.linearPolynomialMulMatrix (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [PolynomialFiltrations.GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, PolynomialFiltrations.GeneratedPolynomialSpaces.binary_basis_map_eq_comap_inv hg, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
    SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, PolynomialFiltrations.GradedSaturation.substitution_mul_linear_matrix]

end Transport

end ShuktaAnalysis
end
end
end
