module

public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Assembly.TruncationAndStability
public import Amplification.Windows.TrimmedWeights
public import DigitFiltration.Windows.AnalyticSetup
public import ShuktaDegree.Nodes.TelescopingBudgets
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import PolynomialFiltration.GeneratedPairings
public import PolynomialFiltration.DivisorGeneration
public import ShuktaDegree.LatticeDegrees
public import Amplification.Windows.InterpolationScales
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import TensorValuation.Graph.IntegralRestrictions
public import Valuation.Local.Saturation
public import RankedSubspace.ConstraintRealization
public import PolynomialFiltration.CompletedActions
public import Filtration.Valued.ConvolutionMetric
public import DigitFiltration.Equivariance.PrimePowerActions
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Replication.IndependentCones
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PrimeEstimate.TiledWindowSums
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Assembly.SplitErrorBounds
public import Amplification.Theta.PairedProfileSymmetry
public import DigitFiltration.Windows.StandardFrames
public import DigitFiltration.Fourier.PrimeFieldFibers
public import DigitFiltration.Shears.CarrylessComparison
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Assembly.WeightedProfileSums
public import Amplification.Theta.QuadraticContraction
public import PrimeEstimate.QuarticSmoothing

/-! Defines the square-root modulus bootstrap and iterated trimming and constructs snapped exponential grids and tiled windows from smoothed tent bumps. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

theorem is_bounded_decreasing_single_level {γ : ℝ → ℝ≥0} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile γ) := by
  obtain ⟨B, hB⟩ := hWeightUniformlyBounded
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> unfold singleLevelDigitProfile <;> split_ifs <;>
    first | exact measurable_const | simp_all

theorem ShuktaAnalyticData.special_fiber_digit_level_one (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform E) :
    w.specialFiberDigitFiltration P 1 (singleLevelDigitProfile γ) E = w.specialFiberSingleDigitFiltration P γ (zmodBaseDigit (P : ℕ) 0 ∘ E) := by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration ShuktaAnalyticData.specialFiberSingleDigitFiltration
  rw [dif_pos hP, Cone.assemble_eq_single_digit_of_tail_zero (w.sys P hP) (is_bounded_decreasing_single_level hDigitWeightMeasurable hWeightUniformlyBounded) (by simp [singleLevelDigitProfile]) le_rfl hE]
  simp [singleLevelDigitProfile]

theorem ShuktaAnalyticData.multi_channel_digit_unit (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : w.assembleDigitBox P n a E = w.specialFiberDigitFiltration P n (a ()) (E ()) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [Finset.univ_unique]
  exact finset_box_fold_singleton _ _

theorem ShuktaAnalyticData.multi_channel_digit_sum_unit (w : ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = w.specialFiberDigitFiltration P n (a (.inl ())) (E (.inl ())) ⊞₂ w.specialFiberDigitFiltration P n (a (.inr ())) (E (.inr ())) := by
  unfold ShuktaAnalyticData.assembleDigitBox
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact FiniteDigitModels.convolution_pair_of_ne (by simp) _

section
open Shukta.DigitFiltrations.DigitProbabilityLemmas
variable {Γ : Type} [Fintype Γ]

theorem partition_norm_bound_of_entropy {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : IsLocallyUniform fun o (_ : Unit) => E o :=
  locally_uniform_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem uniform_sum_elim_unit_pair {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := locally_uniform_comp_equiv h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl



/-- Bounds the radial norm of a unit-bounded single-digit special-fiber filtration by sqrt(log P). -/
theorem ShuktaAnalyticData.radial_norm_single_digit_le (w : ShuktaAnalyticData) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (hDigitWeightMeasurable : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : DigitSampleSpace → ZMod (P : ℕ)} (he : IsLocallyUniform e) :
    radialNorm (w.specialFiberSingleDigitFiltration P γ e) ≤ Real.sqrt (Real.log P) := by
  have hEndpointWeightFormula : IsDigitWeight (P : ℕ) (restrictToDigitInterval P γ) := by
    have := Cone.DigitProfileTruncation.is_digit_weight_restrict_profile (p := (P : ℕ)) (is_bounded_decreasing_single_level hDigitWeightMeasurable ⟨1, hγ⟩) 0
    simpa [singleLevelDigitProfile] using this
  have hDecompositionEq : ∀ μ, (restrictToDigitInterval P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold restrictToDigitInterval
    by_cases hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
  rw [((w.core P).core_map_preserves_pairing_norm ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e)).2]
  have hip := (w.digits P).cone_pairing_eq_joint_moment hEndpointWeightFormula hEndpointWeightFormula he
  have hsq : radialNorm ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) ^ 2 = conePairing ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) ((w.digits P).specialFiberSingleDigitFiltration (restrictToDigitInterval P γ) e) := by
    unfold conePairing
    rw [dist_self]
    ring
  obtain ⟨hfin, -, hTotalValuationComparison⟩ := (w.digits P).digit_measure_finite_support_mass
  have hle : ∫ μ, ((restrictToDigitInterval P γ μ : ℝ) * (restrictToDigitInterval P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← hTotalValuationComparison]
    have : ∫ μ, ((restrictToDigitInterval P γ μ : ℝ) * (restrictToDigitInterval P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := hDecompositionEq μ
          have h0 : (0 : ℝ) ≤ restrictToDigitInterval P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (radial_norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end

namespace ThreeNodeBump
theorem partition_norm_bound_of_entropy {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : IsLocallyUniform Z) : IsLocallyUniform fun o (_ : Unit) => Z o :=
  ShuktaAnalysis.partition_norm_bound_of_entropy h









theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    HasBoundedPrimeDigitProfiles ω S 1 fun P (_ : Unit) => singleLevelDigitProfile (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using log_node_abs_le_sq P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact is_bounded_decreasing_single_level (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [singleLevelDigitProfile, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [singleLevelDigitProfile, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end ThreeNodeBump

namespace ShiftedLatticeFiltration

/-- Specifies a measurable profile bounded by min(1, x) and supported on [1/l, 2]. -/
def IsNormalizedBumpProfile (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem IsNormalizedBumpProfile.dampedDigitWeight {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k : ℕ) : IsNormalizedBumpProfile l (dampedDigitWeight k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_trimmed_weight k hm, fun x => (trimmed_weight_le k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (trimmed_weight_le k e x)).trans (hx x hx0), fun x hSideCondition => hs x ?_⟩
  intro h0
  apply hSideCondition
  exact le_antisymm ((trimmed_weight_le k e x).trans h0.le) (by positivity)

theorem IsNormalizedBumpProfile.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : IsNormalizedBumpProfile l e) (k n : ℕ) :
    IsNormalizedBumpProfile l ((ShuktaAnalysis.dampedDigitWeight k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.dampedDigitWeight k)



/-- Computes the scaled L1 mass l * integral e(x) dx of a normalized profile. -/
def scaledProfileMass (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem scaled_profile_mass_nonneg {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ scaledProfileMass l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem scaled_profile_mass_le_two_mul {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : IsNormalizedBumpProfile l e) : scaledProfileMass l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, hFactorLowerBound⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, hFactorLowerBound⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold scaledProfileMass
  nlinarith [hle, hint]


theorem admissible_rescaled_profile_family {ω : PrimeWeightDistribution} {S l : ℝ} (hS : 1 ≤ S) (hDigitLogNonneg : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : IsNormalizedBumpProfile l e) :
    HasBoundedPrimeDigitProfiles ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLevelDigitProfile fun μ => e (μ / l)) :=
  ThreeNodeBump.admissible_prime_weight_family (γ := fun _ μ => e (μ / l)) hS hS hDigitLogNonneg fun _ _ =>
    ⟨he.1.comp (measurable_id.div_const l), fun _ => by exact_mod_cast he.2.1 _⟩


end ShiftedLatticeFiltration

/-- Returns the number of bootstrap trimming iterations ceil(4 * L). -/
def bootstrapIterCount (L : ℝ) : ℕ := ⌈4 * L⌉₊

/-- Returns the trimming arity 20 * ceil(4 * L) used in the modulus bootstrap. -/
def bootstrapTrimArity (L : ℝ) : ℕ := 20 * bootstrapIterCount L

/-- Applies the digit-weight trimming operator ceil(4 * L) times to an initial profile. -/
def iteratedTrimProfile (L : ℝ) (e₀ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (dampedDigitWeight (bootstrapTrimArity L))^[bootstrapIterCount L] e₀











theorem single_level_profile_sub_const (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => singleLevelDigitProfile g i μ - θ) = singleLevelDigitProfile fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h]

theorem smul_single_level_profile (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • singleLevelDigitProfile g = singleLevelDigitProfile (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h]

theorem inv_eta_mul_scaled_tent_toNNReal {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * normalizedWindowTent η x).toNNReal = (normalizedWindowTent η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp




namespace ThreeNodeBump

/-- Defines the 2x2 integer upper-triangular shear matrix !![1, -v; 0, 1]. -/
def negShearIntMatrix (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

/-- Verifies determinant, pairwise separation, height, and off-node properties for the three bump matrices. -/
theorem three_node_shear_matrix_props :
    (∀ v : Fin 3, (negShearIntMatrix (standardTripleLabels v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => negShearIntMatrix (standardTripleLabels v) 0 0 * negShearIntMatrix (standardTripleLabels v') 0 1 -
        negShearIntMatrix (standardTripleLabels v) 0 1 * negShearIntMatrix (standardTripleLabels v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, intMatrixMaxAbs (negShearIntMatrix (standardTripleLabels v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, negShearIntMatrix (standardTripleLabels v) 0 0 * ((6, 1) : ℤ × ℤ).1 + negShearIntMatrix (standardTripleLabels v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [negShearIntMatrix, standardTripleLabels, Matrix.det_fin_two]
  · intro v v' hChannelOrSizeRelation
    fin_cases v <;> fin_cases v' <;> simp_all [negShearIntMatrix, standardTripleLabels]
  · intro v
    unfold intMatrixMaxAbs
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [negShearIntMatrix, standardTripleLabels]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [negShearIntMatrix, standardTripleLabels]
  · unfold ht
    norm_num

theorem uniform_add_const_mul {R : Type} [CommRing R] [Fintype R] {A B : DigitSampleSpace → R} (h : IsLocallyUniform (commonRefinement A B))
    (c : R) : IsLocallyUniform fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : IsLocallyUniform fun ω => e (commonRefinement A B ω) := h.comp (equal_fiber_sizes_of_equiv e)
  exact IsLocallyUniform.joint_uniform_fst (E' := B) (by simpa [e, commonRefinement] using h2)

open Classical in
theorem projective_conv_three_nodes_eq {A : ArithmeticShukta} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (primeFieldAlgClosure P) → (A.res P).M.F)
    (hz : ∀ v, z ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = y v) :
    projectiveConv (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) z
        (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) =
      integerNodeProjectiveConv (P : ℕ) (fun i => ((standardTripleLabels i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [InvariantSplitWitness.node_conv_eq_fourier_kernel (w := fun x => z (primePointEmbedding (P : ℕ) x)) (fun i => by rw [InvariantSplitWitness.prime_point_embedding_int_node]; exact hz i) 6,
    ← Shukta.DigitFiltrationSynthesis.ProjectiveFiberConvolution.projective_conv_prime_embed_eq_real, InvariantSplitWitness.prime_point_embedding_int_node]
  congr 1
  ext x
  simp [InvariantSplitWitness.standardTriple, InvariantSplitWitness.prime_point_embedding_int_node]

end ThreeNodeBump

namespace ThreeNodeBudget


theorem sqrt_log_degree_radius_le {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (hLogScaleComparison : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have hZeroTermFiniteOrScalePos : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr hZeroTermFiniteOrScalePos
  have hOneLeSqrtL : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have hSqrtLLeL : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hLogArgumentExpansion : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have hLogSqrtLLeL : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeSqrtL hS)
  have hTorsionOrPointwiseSum : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul hZeroTermFiniteOrScalePos.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

/-- Bounds the rescaled three-node degree budget by l * L^(c0 + 40). -/
theorem rescaled_three_node_budget_le {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (hLogLLeL : Real.log l ≤ L)
    (hZeroCondition : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hl0.le), inv_mul_le_iff₀ hl0]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hT : l * R + 3 ≤ 42 * (l * L) := by nlinarith
  have hlog : Real.log (2 * 6 * (3 * (l * R + 3))) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) (show 2 * 6 * (3 * (l * R + 3)) ≤ L ^ 11 * l * L by
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 11) (mul_pos hl0 hL0).le, mul_pos hl0 hL0])
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by positivity) hl0.ne', Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hX : 4000 * (3 * (l * R + 3)) ^ 2 * Real.log (2 * 6 * (3 * (l * R + 3))) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) :=
    mul_le_mul (by have := pow_le_pow_left₀ (by positivity) (show 3 * (l * R + 3) ≤ 126 * (l * L) by linarith) 2; linarith) hlog
      (Real.log_nonneg (by nlinarith)) (by positivity)
  have hM : 1 ≤ L ^ c₀ := one_le_pow₀ (by linarith)
  have h3 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
  have key : 3 * L ^ c₀ + 825552000 * L ^ 3 ≤ L ^ c₀ * L ^ 37 * L ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 37) (by positivity : (0 : ℝ) ≤ L ^ c₀ * L ^ 3),
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ L ^ c₀), mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ L ^ 3)]
  calc _ ≤ 3 * (l * (l * L ^ c₀)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = l * l * (3 * L ^ c₀ + 825552000 * L ^ 3) := by ring
    _ ≤ l * l * (L ^ c₀ * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = l * (l * L ^ (c₀ + 40)) := by ring

theorem rescaled_three_node_radius_le {S L l R : ℝ} (hS : 100 ≤ S) (hDualCompSum : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have hPositiveLimitOrScale : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hPositiveLimitOrScale.le), inv_mul_le_iff₀ hPositiveLimitOrScale]
  push_cast
  have hGridSumRangeUpper : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have hPowerBudgetComparison : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) hPositiveLimitOrScale.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left hPowerBudgetComparison hPositiveLimitOrScale.le
  nlinarith


end ThreeNodeBudget

section
attribute [-instance] Shukta.PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes
end

/-- Defines the unit-scale asymmetric tent function max(min(1 + eta/2 - x, 2x - 2 + eta/2), 0) / eta. -/
def unitWindowTent (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η



/-- Interleaves two copies of Fin (2^r) into Fin (2^(r+1)) as even and odd indices. -/
def finPowTwoInterleaveEquiv (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem fin_pow_two_interleave_inl (r : ℕ) (β : Fin (2 ^ r)) : ((finPowTwoInterleaveEquiv r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem fin_pow_two_interleave_inr (r : ℕ) (β : Fin (2 ^ r)) :
    ((finPowTwoInterleaveEquiv r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl


section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem HasBoundedPrimeDigitProfiles.split {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasBoundedPrimeDigitProfiles ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).min_threshold θ, ((ha.1 P hP).1 α).sub_threshold θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem HasBoundedPrimeDigitProfiles.swap {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (a P) (a' P)) :
    HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem HasBoundedPrimeDigitProfiles.restrict_to_left_inputs {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : HasBoundedPrimeDigitProfiles ω S n fun P => Sum.elim (a P) (a' P)) :
    HasBoundedPrimeDigitProfiles ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith


end Shapes


end ShuktaAnalysis

namespace ShuktaAnalysis

/-- Converts the asymmetric tent bump function into an NNReal-valued digit profile. -/
def nnrealTentBump (η : ℝ) : ℝ → ℝ≥0 := fun x => (asymmetricTentBump η x).toNNReal

namespace TentKernelVerify

theorem asymmetric_tent_bump_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ asymmetricTentBump η x := by
  unfold asymmetricTentBump
  exact div_nonneg (le_max_left _ _) hη.le

theorem asymmetric_tent_bump_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : asymmetricTentBump η x ≤ 1 / 2 := by
  unfold asymmetricTentBump
  rw [div_le_iff₀ hη, max_le_iff, min_le_iff]
  exact ⟨by linarith, by rcases le_total x 1 with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)]⟩

theorem asymmetric_tent_bump_pos_mem_Ioo {η x : ℝ} (hη : 0 < η) (h : 0 < asymmetricTentBump η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold asymmetricTentBump at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem quarter_le_asymmetric_tent_bump {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ asymmetricTentBump η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold asymmetricTentBump
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem asymmetric_tent_bump_lipschitz {η : ℝ} (hη : 0 < η) (x y : ℝ) : |asymmetricTentBump η x - asymmetricTentBump η y| ≤ 2 / η * |x - y| := by
  unfold asymmetricTentBump
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem coe_trimmed_weight_eq_max (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (dampedDigitWeight k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold dampedDigitWeight
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem coe_trimmed_weight_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (dampedDigitWeight k f μ : ℝ) ≤ f μ := by
  rw [coe_trimmed_weight_eq_max]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem sub_div_le_trimmed_weight (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ dampedDigitWeight k f μ := by
  rw [coe_trimmed_weight_eq_max]
  exact le_max_left _ _

theorem trimmed_weight_lipschitz (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(dampedDigitWeight k f x : ℝ) - dampedDigitWeight k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [coe_trimmed_weight_eq_max, coe_trimmed_weight_eq_max]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurable_trimmed_weight (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (dampedDigitWeight k f) := by
  unfold dampedDigitWeight
  fun_prop

theorem measurable_iter_trimmed_weight (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((dampedDigitWeight k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_trimmed_weight k ih

theorem iter_trimmed_weight_le (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((dampedDigitWeight k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (coe_trimmed_weight_le k _ μ).trans ih

theorem sub_iter_mul_div_le_iter_trimmed (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (dampedDigitWeight k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := sub_div_le_trimmed_weight k ((dampedDigitWeight k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem iter_trimmed_weight_lipschitz (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((dampedDigitWeight k)^[n] f x : ℝ) - (dampedDigitWeight k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := trimmed_weight_lipschitz k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem coe_nnreal_tent_bump {η : ℝ} (hη : 0 < η) (x : ℝ) : (nnrealTentBump η x : ℝ) = asymmetricTentBump η x :=
  Real.coe_toNNReal _ (asymmetric_tent_bump_nonneg hη x)

end TentKernelVerify

open TentKernelVerify

theorem measurable_nnreal_tent_bump (η : ℝ) : Measurable (nnrealTentBump η) := by
  have h : Continuous fun x : ℝ => asymmetricTentBump η x := by
    unfold asymmetricTentBump
    fun_prop
  exact h.measurable.real_toNNReal


theorem nnreal_tent_bump_le_one {η : ℝ} (hη : 0 < η) (x : ℝ) : nnrealTentBump η x ≤ 1 := by
  have h : (nnrealTentBump η x : ℝ) ≤ 1 := by rw [coe_nnreal_tent_bump hη]; linarith [asymmetric_tent_bump_le_half hη x]
  exact_mod_cast h

theorem nnreal_tent_bump_le_self {η : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (nnrealTentBump η x : ℝ) ≤ x := by
  rw [coe_nnreal_tent_bump hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (asymmetric_tent_bump_le_half hη x).trans h
  · exact (not_lt.mp fun h' => by linarith [(asymmetric_tent_bump_pos_mem_Ioo hη h').1]).trans hx

theorem nnreal_tent_bump_support_subset {η l : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : nnrealTentBump η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  obtain ⟨h1, h2⟩ := asymmetric_tent_bump_pos_mem_Ioo hη (not_le.mp fun hle => hx (Real.toNNReal_eq_zero.mpr hle))
  refine ⟨?_, by linarith⟩
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ x)]

theorem measurable_iterated_trim_tent (η L : ℝ) : Measurable (iteratedTrimProfile L (nnrealTentBump η)) :=
  measurable_iter_trimmed_weight _ _ (measurable_nnreal_tent_bump η)

/-- Proves that the iterated trimmed tent bump satisfies all tiled-window kernel axioms. -/
theorem is_tiled_kernel_iter_trim_tent {η L : ℝ} (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hL : 1 ≤ L) :
    IsTiledWindowKernel η fun x => (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) := by
  have hScaledWidthPowerLeLo : (bootstrapIterCount L : ℝ) * (1 / (bootstrapTrimArity L : ℝ)) = 1 / 20 := by
    have : (bootstrapIterCount L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    unfold bootstrapTrimArity
    push_cast
    field_simp
  have hle : ∀ x, (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) ≤ asymmetricTentBump η x := fun x =>
    (iter_trimmed_weight_le (bootstrapTrimArity L) (bootstrapIterCount L) (nnrealTentBump η) x).trans_eq (coe_nnreal_tent_bump hη x)
  refine ⟨fun x hx => asymmetric_tent_bump_pos_mem_Ioo hη ((asymmetric_tent_bump_nonneg hη x).lt_of_ne fun h =>
    hx (le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _))), fun x => NNReal.coe_nonneg _,
    fun x => (hle x).trans (asymmetric_tent_bump_le_half hη x), ?_, ?_⟩
  · intro x y
    have h := iter_trimmed_weight_lipschitz (bootstrapTrimArity L) (bootstrapIterCount L) (f := nnrealTentBump η) (C := 2 / η)
      (by positivity) (fun x y => by rw [coe_nnreal_tent_bump hη, coe_nnreal_tent_bump hη]; exact asymmetric_tent_bump_lipschitz hη x y) x y
    rw [hScaledWidthPowerLeLo] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := sub_iter_mul_div_le_iter_trimmed (bootstrapTrimArity L) (bootstrapIterCount L) (nnrealTentBump η) x
    rw [coe_nnreal_tent_bump hη] at h
    have hq := quarter_le_asymmetric_tent_bump hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (bootstrapIterCount L : ℝ) * (max x 0 / bootstrapTrimArity L) = x / 20 := by
      rw [hm, show (bootstrapIterCount L : ℝ) * (x / bootstrapTrimArity L) = x * ((bootstrapIterCount L : ℝ) * (1 / bootstrapTrimArity L)) by ring,
        hScaledWidthPowerLeLo]
      ring
    rw [he] at h
    show 1 / 8 ≤ (iteratedTrimProfile L (nnrealTentBump η) x : ℝ)
    have h' : asymmetricTentBump η x - x / 20 ≤ (iteratedTrimProfile L (nnrealTentBump η) x : ℝ) := h
    linarith

end ShuktaAnalysis

namespace ShuktaAnalysis.SplitWindowArithmetic
open ShuktaAnalysis

theorem piecewise_value_apply_mem {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold tiledWindowProfile
  split_ifs
  · exact discrete_window_mem_Icc (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem tiled_window_eq_zero_of_outside {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) ≤ μ) :
    tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold tiledWindowProfile
  simp only [hμ0, ↓reduceIte]
  apply discrete_window_eq_zero_outside (is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  refine absurd hmem.2 (not_lt.mpr (Int.le_floor.mpr ?_))
  push_cast
  rw [le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
  exact hμ

theorem integral_tent_tiled_window_bounds {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) h₀) * h₀) with ht
  have hPositiveOrNonneg : 0 ≤ t := by positivity
  set φ := tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, tiledWindowProfile, not_lt.mpr h0, ↓reduceIte, le_refl]
      · exact (tiled_window_eq_zero_of_outside hℓ hh hβ (not_lt.mp fun hc => hμ ⟨h0, hc.le⟩)).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [hPositiveOrNonneg]

theorem is_bounded_decreasing_tent_window {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((singleLevelDigitProfile (fun μ => (tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := piecewise_value_apply_mem (β := β) hℓ hh hh' j₁ j₂
  refine ⟨is_bounded_decreasing_single_level (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _).real_toNNReal
    ⟨1, fun μ => Real.toNNReal_le_one.mpr (hmem μ).2⟩, fun n μ => ?_⟩
  unfold singleLevelDigitProfile
  split_ifs
  · exact_mod_cast Real.toNNReal_le_one.mpr (hmem μ).2
  · simp



theorem split_single_level_eq_ramp_slice {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((singleLevelDigitProfile (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [singleLevelDigitProfile, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', basePoint, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [singleLevelDigitProfile, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end ShuktaAnalysis.SplitWindowArithmetic

namespace ShuktaAnalysis.GridWindowSetup
open Shukta Shukta.DigitFiltrations MetricCone

def edgeLocalRealization (g : IsScaledIntegral) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

/-- Tiled smoothed window supported between scales m*wd and m^2*wd with step m^-40. -/
def gridMainWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  tiledWindowProfile (fun x => (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.gridEndpoint L / 2) (edgeLocalRealization g L m (m * wd)) (edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd))

theorem grid_main_window_eq_zero_of_nonpos (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    gridMainWindow g L m ℓ wd μ = 0 := by
  simp [gridMainWindow, tiledWindowProfile, not_lt.mpr hμ]




theorem edge_index_bound {g : IsScaledIntegral} {L m : ℕ} {x : ℝ} (hm : 2 ≤ (m : ℝ)) (hx : g.gridEndpoint L ≤ x) :
    0 ≤ edgeLocalRealization g L m x ∧ g.gridEndpoint L / 2 * Real.exp (((edgeLocalRealization g L m x : ℝ) +
      kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 3 * x := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have h0 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have h1 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have e1 := (le_div_iff₀ h0).mp (Int.floor_le (Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹))
  have e2 := (lt_div_iff₀ h0).mp (by linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)] :
    (⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℝ) - 1 < 1 / 20 / ((m : ℝ) ^ 40)⁻¹)
  refine ⟨Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)) h0.le), ?_⟩
  calc _ ≤ g.gridEndpoint L / 2 * Real.exp (Real.log (x / (g.gridEndpoint L / 2)) + 1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold edgeLocalRealization kernelSupportRadius; linarith)) (by linarith)
    _ = x * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    _ ≤ 3 * x := by nlinarith [Real.exp_one_lt_d9]

/-- Bounds the floor-log endpoint indices and upper support scale of the grid main window. -/
theorem grid_window_index_bounds {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    0 ≤ edgeLocalRealization g L m (m * wd) ∧ edgeLocalRealization g L m (m * wd) ≤ edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) ∧
      g.gridEndpoint L / 2 * Real.exp (((edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have hm : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw : g.gridEndpoint L ≤ wd := le_trans (le_mul_of_one_le_right hj.le (one_le_pow₀ (by linarith))) hR.half_width_le_window_log_width
  have h1 : g.gridEndpoint L ≤ m * wd := by nlinarith
  have h2 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by nlinarith
  have h3 := (edge_index_bound hm (h1.trans h2)).2
  refine ⟨(edge_index_bound hm h1).1, Int.floor_le_floor (div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith)
    (by linarith)) (div_le_div_of_nonneg_right h2 (by linarith))) (by positivity)), by linarith⟩

theorem isBoundedDecreasing_singleLevel_ramp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (basePoint A α (φ μ)).toNNReal) :=
  is_bounded_decreasing_single_level (TiledWindowSupport.measurable_comp_linearSliceRamp A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using TiledWindowSupport.ramp_slice_le_one A α (φ μ)⟩

theorem grid_main_window_nonneg (g : IsScaledIntegral) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ gridMainWindow g L m ℓ wd μ := by
  have he := is_tiled_kernel_iter_trim_tent (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold gridMainWindow tiledWindowProfile
  split_ifs
  · exact TiledWindowSupport.discrete_window_nonneg he (by norm_num) _ _ _
  · exact le_rfl

/-- Verifies that each split ramp of the grid-scale tiled window defines a bounded decreasing single-level digit profile. -/
theorem isBoundedDecreasing_split_grid_window (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) :=
  isBoundedDecreasing_singleLevel_ramp _ _ (TiledWindowSupport.measurable_tiled_window _ _ _ _ _ _)

theorem split_grid_window_profile_le_one (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((singleLevelDigitProfile (fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold singleLevelDigitProfile
  split_ifs <;> simp [TiledWindowSupport.ramp_slice_le_one]

theorem exists_pos_support_grid_main_window (g : IsScaledIntegral) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, gridMainWindow g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := is_tiled_kernel_iter_trim_tent (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.gridEndpoint L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; exact half_pos (mul_pos g.base_scale_pos (Real.exp_pos _))
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = edgeLocalRealization g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = edgeLocalRealization g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold gridMainWindow tiledWindowProfile at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (TiledWindowSupport.tiled_window_eq_zero_of_outside he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := (by exact_mod_cast h1 : (j₁ : ℝ) - ρ ≤ ⌊x⌋).trans (Int.floor_le x)
    have hx2 : x ≤ (j₂ : ℝ) + ρ := (Int.lt_floor_add_one x).le.trans (by exact_mod_cast Int.add_one_le_iff.mpr h2)
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have log_node_abs_le_sq : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [log_node_abs_le_sq, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨by gcongr, by gcongr⟩
  · exact absurd rfl hμ

theorem measurable_step_profile (g : IsScaledIntegral) (i₀ i₁ i : ℕ) : Measurable (g.intervalBlockDigitProfile i₀ i₁ i) := by
  unfold IsScaledIntegral.intervalBlockDigitProfile
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold IsScaledIntegral.encodedInput; exact measurableSet_Ioc)
  · exact measurable_const

theorem step_profile_le_upper_idx (g : IsScaledIntegral) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.intervalBlockDigitProfile i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold IsScaledIntegral.intervalBlockDigitProfile
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.encodedInput j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem step_profile_ne_zero_imp (g : IsScaledIntegral) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.intervalBlockDigitProfile i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold IsScaledIntegral.intervalBlockDigitProfile at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, hIndicatorTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero hIndicatorTermNeZero
    unfold IsScaledIntegral.encodedInput at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.base_scale_pos
    have hη := g.log_step_pos
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

/-- Bounds the cone distance between a split grid-window profile and a step profile by their logarithmic L2 integral. -/
theorem cone_dist_split_window_le_integral (p : ℕ) [Fact p.Prime] (g : IsScaledIntegral) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.submoduleDimensionGap p 1 (singleLevelDigitProfile fun μ => (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ)).toNNReal) (g.intervalBlockDigitProfile i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (basePoint (2 ^ h) α (gridMainWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := exists_pos_support_grid_main_window g L m wd hm hℓ
  have key := profile_error_le_sum_log_integrals p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo g.base_scale_pos) (isBoundedDecreasing_split_grid_window g L m h ℓ wd α).1 (fun i => measurable_step_profile g i₀ i₁ i)
    (fun i μ => ⟨(split_grid_window_profile_le_one g L m h ℓ wd α i μ).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
      (step_profile_le_upper_idx g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [singleLevelDigitProfile, ite_true, Real.coe_toNNReal _ (StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one _ _ _).1]
  · intro i μ hSideCondition
    rcases hSideCondition with hSideCondition | hSideCondition
    · unfold singleLevelDigitProfile at hSideCondition
      split_ifs at hSideCondition with hGradedIndep
      · have hφ : gridMainWindow g L m ℓ wd μ ≠ 0 := fun h0 => hSideCondition (by simp [h0, TiledWindowSupport.ramp_slice_zero])
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl hSideCondition
    · obtain ⟨_, h1, h2⟩ := step_profile_ne_zero_imp g i₀ i₁ i μ hSideCondition
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end ShuktaAnalysis.GridWindowSetup

namespace ShuktaAnalysis

/-- Real-valued version of the iterated smoothed bump kernel at scale L and width eta. -/
abbrev iteratedBumpReal (L η : ℝ) : ℝ → ℝ := fun x => (iteratedTrimProfile L (nnrealTentBump η) x : ℝ)

/-- Integer log-grid index corresponding to scale x relative to half the base cutoff. -/
def gridWindowIndex (g : IsScaledIntegral) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

/-- Tiled smoothed window on the exponential grid with step m^-40 and iterated bump kernel. -/
def gridTiledWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  tiledWindowProfile (iteratedBumpReal (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.gridEndpoint L / 2) j₁ j₂

/-- Grid-tiled smoothed window spanning scales from the base cutoff to m*wd. -/
def lowerGridWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  gridTiledWindow g L m ℓ 0 (gridWindowIndex g L m (m * wd))

/-- Grid-tiled smoothed window spanning scales from m*wd to m^2*wd. -/
def upperGridWindow (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  gridTiledWindow g L m ℓ (gridWindowIndex g L m (m * wd)) (gridWindowIndex g L m ((m : ℝ) ^ 2 * wd))

/-- Predicate asserting that snapped exponential grid endpoints approximate the lower and upper grid windows in logarithmic L2. -/
def SnappedGridWindowSpec (g : IsScaledIntegral) (L m h : ℕ) (ℓ wd : ℝ) (iA tileEnd : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tileEnd α * g.η) ∧
    g.β * Real.exp (tileEnd α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (basePoint (2 ^ h) α (upperGridWindow g L m ℓ wd μ) - g.intervalBlockDigitProfile (iA α) (tileEnd α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), upperGridWindow g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tileEnd α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.gridEndpoint L / 3 → lowerGridWindow g L m ℓ wd μ = 0

open Shukta Shukta.DigitFiltrations MetricCone
open ShuktaAnalysis.GridWindowSetup


end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RemainderBoxDecomposition
open ShuktaAnalysis.StepBoxUnion

theorem blockWeightCoeff_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B := by
  have := Real.log_nonneg (x := 1 + 1 / (B : ℝ)) (by simp)
  unfold boxStep boxIntercept
  positivity

theorem blockWeightCoeff_nonneg_and_le {B : ℕ} (hB : 2 ≤ B) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by positivity)
  unfold boxStep boxIntercept
  calc _ ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr; linarith
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem blockStepCount_le_mul_sq_mul_log {m B : ℕ} {ℓ : ℝ} (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hℓ : 200 ≤ ℓ) (h : Real.log m ≤ ℓ) :
    (B : ℝ) ≤ m ∧ (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ ∧
      Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B * core_existence_of_weak_reduction B ≤ 910 * ℓ := by
  obtain ⟨hB, hb⟩ := Finset.mem_Icc.mp hB
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBm : (B : ℝ) ≤ m := by unfold stepBandLimit at hb; exact_mod_cast (by omega : B ≤ m)
  have hl := (Real.log_le_log (by linarith) hBm).trans h
  have hL : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ B + 4) (n := 4)])
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4))
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by gcongr
  have hN : (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
    unfold core_existence_of_weak_reduction
    linarith [mul_le_mul_of_nonneg_left hℓ (sq_nonneg (B : ℝ)), mul_le_mul hB' hB' (by norm_num) (by linarith)]
  have hW := blockWeightCoeff_nonneg_and_le hB
  refine ⟨hBm, hN, ?_⟩
  calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
    _ = 910 * ℓ := by field_simp; ring

theorem blockCutoffScale_mem_Icc_bounds {m B : ℕ} {wd r : ℝ} (hB : B ∈ Finset.Icc 2 (stepBandLimit m))
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hw : 0 < wd) :
    wd ≤ bandNormalizedScale m wd r B ∧ bandNormalizedScale m wd r B ≤ 3 * m * wd / B := by
  obtain ⟨hB, h⟩ := Finset.mem_Icc.mp hB
  obtain ⟨hr1, hr2⟩ := hr
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : 4 * ((B : ℝ) + 1) ≤ (boxScale (stepBandLimit m) : ℝ) := by unfold boxScale stepBandLimit at *; norm_cast; omega
  have h2 : (boxScale (stepBandLimit m) : ℝ) ≤ m := by unfold boxScale stepBandLimit at *; norm_cast; omega
  have hg1 : 1 ≤ boxIntercept B := by
    unfold boxIntercept; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : boxIntercept B ≤ 7 / 3 := by
    unfold boxIntercept; rw [div_le_iff₀ (by positivity)]; linarith
  unfold bandNormalizedScale
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 2 * (B : ℝ) ≤ boxIntercept B * (boxScale (stepBandLimit m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ _ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this hw.le]
  · have : boxIntercept B * (boxScale (stepBandLimit m) : ℝ) * r ≤ 6 * m := by
      calc _ ≤ 7 / 3 * (m : ℝ) * 2 := by gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ wd * (B : ℝ))]

theorem sum_inv_Icc_two_le_one_add_log {M m : ℕ} (h : M ≤ m) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log m := by
  have h' := harmonic_le_one_add_log m
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h'
  refine le_trans ?_ h'
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num) h) (fun _ _ _ => by positivity)

/-- Bounds the weighted sums of block capacities and cutoff scales over all dyadic blocks. -/
theorem sum_blockWeight_mul_cutoff_bounds {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hTransportedMembership : 0 < wd)
    (hℓ : 200 ≤ ℓ) (log_node_abs_le_sq : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (stepBandLimit m), Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        (core_existence_of_weak_reduction B : ℝ) ≤ 910 * ℓ * m) := by
  have hcg : stepBandLimit m ≤ m := by unfold stepBandLimit; omega
  have hwn := fun B (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) => (blockStepCount_le_mul_sq_mul_log hB hℓ log_node_abs_le_sq).2.2
  refine ⟨?_, (Finset.sum_le_sum hwn).trans ?_⟩
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (stepBandLimit m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum fun B hB => ?_
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          rw [← Finset.mul_sum]
          gcongr
          linarith [sum_inv_Icc_two_le_one_add_log hcg]
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
    obtain ⟨hlo, hhi⟩ := blockCutoffScale_mem_Icc_bounds hB hr hTransportedMembership
    calc _ ≤ 910 * ℓ * (3 * m * wd / B) := mul_le_mul (hwn B hB) hhi (by linarith) (by positivity)
      _ = _ := by ring
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : stepBandLimit m + 1 - 2 ≤ m)


theorem two_le_maxBlockIndex_of_large {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ stepBandLimit m := by
  have : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold stepBandLimit
  omega

theorem remainderBoxProfile_le_totalCap {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : bandLogReductionSum m k wd r μ i ≤ profileHeightBound (stepBandLimit m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [remainderBoxProfile_eq_zero_of_le hTransportedMembership hr hk hμ i]
    unfold profileHeightBound
    positivity
  · exact (remainderBoxProfile_le_targetProfile m k hTransportedMembership hr μ i).trans (box_profile_le_height_bound (two_le_maxBlockIndex_of_large hm)
      (div_nonneg ((by positivity : (0 : ℝ) ≤ r * wd / (2 * k)).trans (not_le.1 hμ).le) (by positivity)) i)

theorem cutoffKernel_le_one_of_pos {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : triangularSlopeExpression k lam μ ≤ 1 := by
  unfold triangularSlopeExpression
  have h3 := mul_div_assoc (2 : ℝ) μ lam
  rcases le_or_gt 0 μ with h | h
  · linarith [min_le_left 1 (μ * k / lam), (by positivity : 0 ≤ μ / lam)]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [min_le_right 1 (μ * k / lam), (div_le_div_iff_of_pos_right hl).2 (by nlinarith : μ * k ≤ μ)]

theorem blockCutoffScale_pos_of_one_le {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (hTransportedMembership : 0 < wd) (hr : 0 < r) : 0 < bandNormalizedScale m wd r B := by
  unfold bandNormalizedScale boxIntercept boxScale
  positivity

theorem isBoundedDecreasing_remainderProfile {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hTransportedMembership : 0 < wd) (hr : 0 < r) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ => (bandLogReductionSum m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (measurable_remainderBoxProfile m k wd r i).real_toNNReal,
    ⟨(profileHeightBound (stepBandLimit m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (remainderBoxProfile_le_totalCap hm hk hTransportedMembership hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (antitone_remainderBoxProfile m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (bandLogReductionSum m k wd r μ i).toNNReal = 0
  rw [Real.toNNReal_eq_zero]
  unfold bandLogReductionSum
  refine (Finset.sum_eq_zero fun B hB => ?_).le
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le (cutoffKernel_le_one_of_pos hk (blockCutoffScale_pos_of_one_le (m := m) (B := B) (by omega) hTransportedMembership hr) μ)
    (B := B + 5) (by omega) (core_existence_of_weak_reduction B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

/-- Expresses the remainder box profile as a weighted sum of cutoff step digit profiles. -/
theorem sum_stepDigitProfile_eq_remainder {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (stepBandLimit m), (Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal •
      geometricIteration (triangularSlopeExpression k (bandNormalizedScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (core_existence_of_weak_reduction B)) i μ : ℝ) =
      bandLogReductionSum m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_theta_iterate_apply]
  unfold bandLogReductionSum
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (blockWeightCoeff_nonneg B)]
  push_cast
  ring



theorem linearSliceRamp_toNNReal_eq_min (A α : ℕ) (x : ℝ) :
    (basePoint A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [basePoint, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem le_rpow_quarter_of_pow_four_le {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  exact (pow_le_pow_iff_left₀ (n := 4) hx (Real.rpow_nonneg hS _) (by norm_num)).mp (by rw [h4]; exact h)

theorem dyadicExp_le_two_add_twelve_mul_log {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (log_node_abs_le_sq : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have := Real.log_le_log (by positivity) hA
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  push_cast at this
  nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_nonneg hm]

end RemainderBoxDecomposition
end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RemainderBoxDecomposition
open ShuktaAnalysis.StepBoxUnion



/-- Verifies all per-block parameter bounds needed to assemble the remainder profile valuation table entry. -/
theorem block_cutoff_parameters_admissible {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (hDimensionLeSixRadius : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hWidthGeOne : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (hLogMultiplicityUpper : Real.log m ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m)
    (hLogPowSuccThreeLeM : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (stepBandLimit m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (hMPowFourLeS : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (hIndexPos : (0 : ℝ) < k) (hStepScalePowLeWidth : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((core_existence_of_weak_reduction B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ bandNormalizedScale m wd r B / k ∧ bandNormalizedScale m wd r B ^ c ≤ Y ∧ bandNormalizedScale m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (core_existence_of_weak_reduction B : ℝ) / S) ≤ 1 / 2 ∧
      (core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨h2, hb⟩ := Finset.mem_Icc.mp hB
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast h2
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hw : 0 < wd := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  obtain ⟨hBm, hN, hR⟩ := blockStepCount_le_mul_sq_mul_log hB hℓ hLogMultiplicityUpper
  have hW := blockWeightCoeff_nonneg_and_le h2
  obtain ⟨hl, hu⟩ := blockCutoffScale_mem_Icc_bounds hB hr hw
  rw [Real.coe_toNNReal _ (blockWeightCoeff_nonneg B)]
  have hs : bandNormalizedScale m wd r B ≤ 2 * m * wd :=
    hu.trans (by rw [div_le_iff₀ (by linarith)]; linarith [mul_le_mul_of_nonneg_left (by linarith : 3 / 2 ≤ (B : ℝ)) (by positivity : (0 : ℝ) ≤ m * wd)])
  have hc : (core_existence_of_weak_reduction B : ℝ) ≤ 91 * (m ^ 2 * ℓ) := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hBm 2) hℓ0]
  have F1 := mul_le_mul_of_nonneg_left hLogBoundLeMesh (pow_nonneg hm0 2)
  have F2 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) (pow_nonneg hm0 3)
  have F3 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) (pow_nonneg hm0 2)
  have F4 := mul_le_mul_of_nonneg_left (by linarith : (18200 : ℝ) ≤ m) hm0
  have F5 := mul_le_mul_of_nonneg_left hWidthGeOne (pow_nonneg hm0 2)
  have hX2 : bandNormalizedScale m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ m ^ 2) hw.le]
  rw [pow_add] at hLogPowSuccThreeLeM
  refine ⟨by omega, by unfold stepBandLimit at hb; omega, by linarith, by rw [le_div_iff₀ hIndexPos]; linarith,
    (pow_le_pow_left₀ (by linarith) (by linarith [mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))]) c).trans hXY,
    (pow_le_pow_left₀ (by linarith) hX2 3).trans ((pow_le_pow_right₀ (by linarith) (by norm_num)).trans hG),
    hW.trans ((div_le_self (by norm_num) (one_le_pow₀ (by linarith))).trans (by linarith)),
    by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul hc hs (by linarith) (by positivity)) (by positivity : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c),
    mul_le_mul_of_nonneg_left hLogPowSuccThreeLeM (by positivity : (0 : ℝ) ≤ 364 * m ^ 4 * wd),
    mul_le_mul_of_nonneg_left (one_le_pow₀ hWidthGeOne : (1 : ℝ) ≤ wd ^ 3) (by positivity : (0 : ℝ) ≤ m ^ 8 * wd),
    mul_le_mul_of_nonneg_left (by linarith : 91 / 64 ≤ (m : ℝ) ^ 3) (by positivity : (0 : ℝ) ≤ m ^ 5 * wd)]

end RemainderBoxDecomposition
end ShuktaAnalysis

namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport

theorem IsScaledIntegral.beta_lt_of_mem_scaleBin (g : IsScaledIntegral) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.encodedInput i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.log_step_pos.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp h0)
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem IsScaledIntegral.le_beta_mul_exp_of_mem_scaleBin (g : IsScaledIntegral) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.encodedInput i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.log_step_pos.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.base_scale_pos.le
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace EquivariantLimitData
variable {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L)

theorem truncatedLimitProfile_le_one (j d : ℕ) (μ : ℝ) : t.prefixRankDropProfile j d μ ≤ 1 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.encodedInput i
  · obtain ⟨i₀, hi₀, hMemGridCell⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, hMemGridCell]
      · exact zero_le_one
    · intro b _ hSideCondition
      have hb : μ ∉ g.encodedInput b := fun h => hSideCondition (StepGadgetThresholdLemmas.scaleBin_index_eq_of_mem h hMemGridCell)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem stepHeight_le_totalLevels (i : ℕ) : t.binomialLayer i ≤ t.n := by
  unfold EquivariantLimitData.binomialLayer EquivariantLimitData.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem isBoundedDecreasing_truncatedLimit (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : IsBoundedDecreasingDigitProfile n (t.prefixRankDropProfile j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.truncatedLimitProfile_le_one j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold EquivariantLimitData.prefixRankDropProfile
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.binomialLayer i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold IsScaledIntegral.encodedInput; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold EquivariantLimitData.prefixRankDropProfile
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.binomialLayer i
    · have h2 : d < t.binomialLayer i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [EquivariantLimitData.prefixRankDropProfile, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.binomialLayer i := by have := t.stepHeight_le_totalLevels i; omega
    simp [this]

end EquivariantLimitData

theorem band_capacity_le_mesh {m : ℕ} (hm : 4 ≤ m) : boxScale (stepBandLimit m) ≤ m := by
  unfold boxScale stepBandLimit
  omega

theorem remainderBoxProfile_eq_zero_of_ge {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (hTransportedMembership : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : bandLogReductionSum m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact remainderBoxProfile_eq_zero_of_le hTransportedMembership hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr hTransportedMembership)
    have hw : (boxScale (stepBandLimit m) : ℝ) ≤ m := by exact_mod_cast band_capacity_le_mesh hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have hProductDimensionBound : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hShiftNonnegative : (boxScale (stepBandLimit m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := box_profile_eq_zero_of_index_ge hμ0 hShiftNonnegative
    have h1 := remainderBoxProfile_le_targetProfile m k hTransportedMembership hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (remainderBoxProfile_nonneg m k wd r μ i)

theorem isBoundedDecreasing_sliced_remainder {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (hTransportedMembership : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    IsBoundedDecreasingDigitProfile (2 * m) fun i μ => (basePoint A a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal := by
  have hSampleInhabitation : 0 < profileHeightBound (stepBandLimit m) := DepthRiemannSums.profile_height_bound_pos (by unfold stepBandLimit; omega)
  apply bounded_profile_of_real_slices (g := fun μ i => basePoint A a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))) (C := 1)
  · intro i
    exact measurable_comp_linearSliceRamp A a ((measurable_remainderBoxProfile m k wd r i).div_const _)
  · intro i μ
    exact ramp_slice_le_one A a _
  · intro μ i
    have h := antitone_remainderBoxProfile m k wd r μ (Nat.le_succ i)
    have h' : bandLogReductionSum m k wd r μ (i + 1) / profileHeightBound (stepBandLimit m) ≤
        bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m) := div_le_div_of_nonneg_right h hSampleInhabitation.le
    unfold basePoint
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [remainderBoxProfile_eq_zero_of_ge (by omega) hTransportedMembership hr hk hi, zero_div, ramp_slice_zero]

theorem isBoundedDecreasing_singleLevel_ramp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    IsBoundedDecreasingDigitProfile 1 (singleLevelDigitProfile fun μ => (basePoint A α (φ μ)).toNNReal) :=
  is_bounded_decreasing_single_level (measurable_comp_linearSliceRamp A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using ramp_slice_le_one A α (φ μ)⟩

end ShuktaAnalysis

namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.TiledWindowSupport

/-- Combines the sliced remainder, single-level window ramp, and lower limit digit profiles with unit truncation. -/
def combinedTiledProfile {g : IsScaledIntegral} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((basePoint A a (bandLogReductionSum m k wd r μ d / profileHeightBound (stepBandLimit m))).toNNReal +
    singleLevelDigitProfile (fun ν => (basePoint A (A - 1 - α) (prefixWindow ν)).toNNReal) d μ + t.prefixRankDropProfile L d μ)

theorem linearSliceRamp_at_zero (A α : ℕ) : basePoint A α 0 = 0 := ramp_slice_zero A α

theorem measurable_primeWindowRamp (g : IsScaledIntegral) (L m : ℕ) (ℓ wd : ℝ) : Measurable (lowerGridWindow g L m ℓ wd) :=
  measurable_tiled_window _ _ _ _ _ _

theorem isAdmissibleKernel_primeWindow {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : IsTiledWindowKernel (1 / 20) (iteratedBumpReal (200 * ℓ) (1 / 20)) :=
  is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) (by linarith)

theorem inv_pow_forty_pos_and_le {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hPowerOrMembershipBound : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hPowerOrMembershipBound

theorem primeWindowRamp_mem_Icc_zero_one {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ lowerGridWindow g L m ℓ wd μ ∧ lowerGridWindow g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := inv_pow_forty_pos_and_le hm
  unfold lowerGridWindow gridTiledWindow tiledWindowProfile
  split_ifs
  · exact Set.mem_Icc.mp (discrete_window_mem_Icc (isAdmissibleKernel_primeWindow hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem primeWindowRamp_eq_zero_of_gt {g : IsScaledIntegral} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : lowerGridWindow g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := inv_pow_forty_pos_and_le hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 hTransportedMembership
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.gridEndpoint L / 2 := half_pos (mul_pos g.base_scale_pos (Real.exp_pos _))
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hMeshPow40Pos : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have profile_gap_bounds : Real.log (μ / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have log_node_abs_le_sq : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have hLowerEstimate := Real.log_two_gt_d9
  have hProductEstimate := mul_lt_mul_of_pos_right (lt_trans hLowerEstimate log_node_abs_le_sq) hP
  have hρ : (kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold kernelSupportRadius
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold lowerGridWindow gridTiledWindow tiledWindowProfile gridWindowIndex
  rw [if_pos hμ0]
  refine discrete_window_eq_zero_outside (isAdmissibleKernel_primeWindow hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have hRightSideCondition := (Set.mem_Ico.mp ht).2
  have hfl : ((kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, profile_gap_bounds]
    push_cast
    linarith
  have hAdditivityLaw := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.gridEndpoint L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at hAdditivityLaw
  omega

theorem PrimeWindowRegime.log_width_div_cutoff_le {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.gridEndpoint L) ≤ (m : ℝ) / 24 := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hC : 1 ≤ g.gridRatioPower L := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.log_step_pos.le)
  have hj : 1 ≤ g.gridEndpoint L := one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (le_trans (one_le_pow₀ hm1) hR.mesh_pow_le_scale) hC)) hR.scale_grid_span_pow_le_beta) hC
  have hw : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.half_width_le_window_log_width
  have hM : 0 < (m : ℝ) * wd := by positivity
  have h1 : Real.log ((m : ℝ) * wd / g.gridEndpoint L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) (by nlinarith))
  have h2 : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) ≤ ℓ :=
    le_trans (Real.log_le_log (by positivity) hR.window_top_pow_four_le_budget) hR.log_budget_le_log_bound
  rw [Real.log_pow] at h2
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith [hR.log_bound_ge_two_hundred]) (by have := hR.exponent_ge_ten; omega)) hR.log_bound_pow_le_mesh
  push_cast at h2
  linarith

theorem isBoundedDecreasing_min_one_add3 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b)
    (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem combinedTiledProfile_le_one (m A k : ℕ) (wd r : ℝ) (prefixWindow : ℝ → ℝ) (t : EquivariantLimitData g L) (α a d : ℕ) (μ : ℝ) :
    combinedTiledProfile m A k wd r prefixWindow t α a d μ ≤ 1 :=
  min_le_left _ _

theorem isBoundedDecreasing_combinedProfile (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a) := by
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := isBoundedDecreasing_sliced_remainder hT.m_ge hT.scale_parameter_pos hr0 hT.k_pos (2 ^ h) a
  have h2' := isBoundedDecreasing_singleLevel_ramp (2 ^ h) (2 ^ h - 1 - α) (measurable_primeWindowRamp g L m ℓ wd)
  have h2 : IsBoundedDecreasingDigitProfile (2 * m)
      (singleLevelDigitProfile fun μ => (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (stepBoxLimitData hT α a α.isLt).n ≤ 2 * m := by
    rw [step_box_limit_data_height_eq hT α.isLt a]
    exact initial_step_box_height_le_two_mul hT a a.isLt
  have h3 := EquivariantLimitData.isBoundedDecreasing_truncatedLimit (t := stepBoxLimitData hT α a α.isLt) L hn
  exact isBoundedDecreasing_min_one_add3 h1 h2 h3

theorem combinedTiledProfile_eq_zero_outside (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hTransportedMembership := hT.scale_parameter_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hComparisonInequality : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.base_scale_pos
  have hCoordinateRealization := hR.arity_mul_mesh_sq_le_grid_span
  have hj : g.gridEndpoint L = g.β * g.gridRatioPower L := rfl
  have hLowerCutoffPos : 0 < g.gridEndpoint L := by
    rw [hj]
    unfold IsScaledIntegral.gridRatioPower
    positivity
  have hGridCutoffLeWidth : g.gridEndpoint L ≤ wd :=
    le_trans (le_mul_of_one_le_right hLowerCutoffPos.le (one_le_pow₀ hm1)) hR.half_width_le_window_log_width
  have hWidthLeMSqMulWidth : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hTransportedMembership.le hComparisonInequality
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) hTransportedMembership.le)
    nlinarith
  have hX : bandLogReductionSum m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply remainderBoxProfile_eq_zero_of_le hTransportedMembership hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left hComparisonInequality (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.gridRatioPower L := mul_le_mul_of_nonneg_left hCoordinateRealization hβ.le
          _ ≤ wd := hj ▸ hGridCutoffLeWidth
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have hFirstDerivedBound := mul_le_mul_of_nonneg_right hr.1 hTransportedMembership.le
      have hSecondDerivedBound : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := remainderBoxProfile_le_targetProfile m k hTransportedMembership hr0 μ d
      have hw : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
        exact_mod_cast band_capacity_le_mesh (by have := hT.m_ge; omega)
      rw [box_profile_eq_zero_of_mu_ge ?_ d] at h0
      · exact le_antisymm h0 (remainderBoxProfile_nonneg _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 hTransportedMembership)]
        have : (boxScale (stepBandLimit m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 hTransportedMembership.le) (by positivity) (by positivity)
        nlinarith
  have hY : singleLevelDigitProfile (fun ν => (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : lowerGridWindow g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.gridRatioPower L := le_trans (by nlinarith) hCoordinateRealization
        rw [hj]
        nlinarith
      · exact primeWindowRamp_eq_zero_of_gt (by have := hT.m_ge; omega) (by linarith [hR.log_bound_ge_two_hundred]) hTransportedMembership (by linarith)
    simp only [singleLevelDigitProfile]
    split_ifs <;> simp [hφ, ramp_slice_zero]
  have integerNodeProjectiveConv : (stepBoxLimitData hT α a α.isLt).prefixRankDropProfile L d μ = 0 := by
    unfold EquivariantLimitData.prefixRankDropProfile
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.beta_lt_of_mem_scaleBin hmem) (not_lt.mpr hμ)
      · have h1 := g.le_beta_mul_exp_of_mem_scaleBin (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.gridEndpoint L := rfl
        linarith
    · rfl
  unfold combinedTiledProfile
  rw [hX, hY, integerNodeProjectiveConv]
  simp [ramp_slice_zero]

end

end ShuktaAnalysis

namespace ShuktaAnalysis

open StepBoxUnion StepGadgetThresholdLemmas
open scoped NNReal

variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

theorem regB_cap (B : ℕ) : 0 < profileHeightBound B := by
  unfold profileHeightBound boxScale
  exact mul_pos (by norm_num) (Real.log_pos (by norm_cast; omega))

theorem regB_two (hm : 12 ≤ m) : 2 ≤ stepBandLimit m := by
  unfold stepBandLimit
  omega

theorem regB_thr (B A a : ℕ) : 0 ≤ depthGridThreshold B A a := by
  unfold depthGridThreshold
  have := (regB_cap B).le
  positivity

theorem regB_mono (B A a : ℕ) : depthGridThreshold B A a ≤ depthGridThreshold B A (a + 1) := by
  unfold depthGridThreshold
  have := regB_cap B
  gcongr
  simp

theorem regB_bin {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.encodedInput i := by
  induction n with
  | zero =>
    simp at hn
    linarith
  | succ n ih =>
    by_cases h : μ ≤ g.β * Real.exp (n * g.η)
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, not_le.1 h, by exact_mod_cast hn⟩

theorem singleLevelDigitProfile_apply_eq_ite (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    singleLevelDigitProfile γ d μ = if d = 0 then γ μ else 0 := by
  unfold singleLevelDigitProfile
  split_ifs <;> rfl

theorem regB_r0 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : x ≤ depthGridThreshold B A a) : basePoint A a (x / profileHeightBound B) = 0 := by
  unfold depthGridThreshold at hx
  rw [le_div_iff₀ hA] at hx
  have : (A : ℝ) * (x / profileHeightBound B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ (regB_cap B)]
    linarith
  unfold basePoint
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem regB_r1 {B A a : ℕ} (hA : (0 : ℝ) < A) {x : ℝ}
    (hx : depthGridThreshold B A (a + 1) ≤ x) : basePoint A a (x / profileHeightBound B) = 1 := by
  unfold depthGridThreshold at hx
  push_cast at hx
  rw [div_le_iff₀ hA] at hx
  have : (a : ℝ) + 1 ≤ A * (x / profileHeightBound B) := by
    rw [mul_div_assoc', le_div_iff₀ (regB_cap B)]
    linarith
  unfold basePoint
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem lt_realStepGadget_iff_lt_profile {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < boxSuperlevelCount B c y ↔ c < weightedBoxProfile B y d := by
  constructor
  · intro h'
    exact lt_targetProfile_of_lt_levelGadget hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := lt_levelExtensionGadget_of_lt_profile hB hc hy h'
    unfold exists_level_extension_gadget at this
    omega

theorem lt_levelGadget_iff_lt_realStepGadget {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < exists_level_extension_gadget B c y ↔ d < boxSuperlevelCount B c y := by
  unfold exists_level_extension_gadget
  omega

theorem regB_nm {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.encodedInput i := by
  intro hm
  have := hm.2
  have := g.base_scale_pos
  have := g.log_step_pos
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) := by
    gcongr
    exact_mod_cast hi
  linarith

theorem truncatedLimitProfile_eq_ite_of_mem (t : EquivariantLimitData g L) {n i0 d : ℕ} {μ : ℝ} (hmem : μ ∈ g.encodedInput i0)
    (hi : i0 < n) : t.prefixRankDropProfile n d μ = if d < t.binomialLayer i0 then 1 else 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (scaleBin_index_eq_of_mem h' hmem)) _
    · rfl

theorem truncatedLimit_eq_zero_of_not_mem (t : EquivariantLimitData g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.encodedInput i) :
    t.prefixRankDropProfile n d μ = 0 := by
  unfold EquivariantLimitData.prefixRankDropProfile
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem upperStepIndex_le_add_lowerIndex (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    tileEnd α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.scale_factor_mem_Icc α hα
  have hTransportedMembership := hT.scale_parameter_pos
  have hβ := g.base_scale_pos
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.log_step_pos.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (tileEnd α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.log_step_pos.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have statusFlagWeight := hR.six_mul_top_le_grid_product
  unfold IsScaledIntegral.gridRatioPower IsScaledIntegral.gridEndpoint IsScaledIntegral.gridRatioPower at statusFlagWeight
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have hNonzeroFactorSupport : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem remainderBoxProfile_eq_zero_above_exp (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    bandLogReductionSum m k wd (r α) μ d = 0 := by
  have hr := hT.scale_factor_mem_Icc α hα
  have hw := hT.scale_parameter_pos
  have hr0 : 0 < r α := by linarith [hr.1]
  have := hT.m_ge
  have hW : (boxScale (stepBandLimit m) : ℝ) ≤ m := by
    norm_cast
    unfold boxScale stepBandLimit
    omega
  refine le_antisymm ((remainderBoxProfile_le_targetProfile m k hw hr0 μ d).trans (box_profile_eq_zero_of_mu_ge ?_ d).le) (remainderBoxProfile_nonneg _ _ _ _ _ _)
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul hW (mul_le_mul_of_nonneg_right hr.2 hw.le) (by positivity) (by positivity), hT.lower_level_le α hα]

theorem tiledLimitData_stepHeight_of_lt (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : tileEnd α ≤ i + L) :
    (stepBoxLimitData hT α a hα).binomialLayer i = initialStepBoxHeight m (2 ^ h) k a := by
  show stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a i - stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a (i + L) = _
  unfold stepBoxProfile
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < tileEnd α) by omega), Nat.sub_zero]

theorem tiledLimitData_stepHeight_of_mem_Ico (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hIndependentInputFamilies : L ≤ i) (hi : i < tileEnd α) (htop : tileEnd α ≤ i + L) :
    (stepBoxLimitData hT α a hα).binomialLayer i =
      exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a i - stepBoxProfile g L m (2 ^ h) k wd (r α) (tileEnd α) a (i + L) = _
  unfold stepBoxProfile
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < tileEnd α) by omega), Nat.sub_zero]

theorem regB_mem (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) {α a d : ℕ} (hα : α < 2 ^ h) {μ : ℝ}
    (hμ : g.gridEndpoint L < μ) (h' : μ ≤ g.β * Real.exp (iA α * g.η)) :
    ∃ i, L ≤ i ∧ i < iA α ∧ μ ∈ g.encodedInput i ∧ (stepBoxLimitData hT α a hα).prefixRankDropProfile (iA α) d μ =
      if d < exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0 := by
  obtain ⟨i, hi, hmem⟩ := regB_bin ((lt_mul_of_one_lt_right g.base_scale_pos (Real.one_lt_exp_iff.2 (mul_pos (by exact_mod_cast hT.one_le_lower_index) g.log_step_pos))).trans hμ) h'
  have hL : L ≤ i := not_lt.1 fun hc => regB_nm hc hμ hmem
  exact ⟨i, hL, hi, hmem, by rw [truncatedLimitProfile_eq_ite_of_mem _ hmem hi, tiledLimitData_stepHeight_of_mem_Ico hT hα hL (hi.trans_le (hT.tiles α hα).2.1) (upperStepIndex_le_add_lowerIndex hR hT hα hL)]⟩

/-- Shows that the combined tiled profile agrees with the target limit profile below the lower cutoff. -/
theorem combinedTiledProfile_eq_below_cutoff (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.gridEndpoint L) :
    combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ =
      (stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have hTransportedMembership := hT.scale_parameter_pos
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.base_scale_pos
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTwelveLeBoxScale : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.two_mul_band_le_arity_grid
  have hHalfStepCutoffLeThird : r α * wd / (2 * k) ≤ g.gridEndpoint L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 hTransportedMembership.le
    nlinarith
  by_cases hb : μ ≤ g.β
  · rw [combinedTiledProfile_eq_zero_outside hR hT hE α a d (Or.inl hb),
      truncatedLimit_eq_zero_of_not_mem _ fun i _ hm => not_lt.2 hb ((le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.log_step_pos.le))).trans_lt hm.1)]
  push Not at hb
  obtain ⟨i0, hi0, hmem⟩ := regB_bin hb hμ
  rw [truncatedLimitProfile_eq_ite_of_mem _ hmem (hi0.trans_le (hT.tiles α α.isLt).1)]
  unfold combinedTiledProfile
  rw [truncatedLimitProfile_eq_ite_of_mem _ hmem hi0, singleLevelDigitProfile_apply_eq_ite]
  by_cases hs : μ ≤ r α * wd / (2 * k)
  · rw [remainderBoxProfile_eq_zero_of_le (m := m) hTransportedMembership hr0 hk hs d, hE.2.2.2.2 μ (hs.trans hHalfStepCutoffLeThird), zero_div, linearSliceRamp_at_zero, linearSliceRamp_at_zero, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 hTransportedMembership)]
    linarith
  have htop : tileEnd α ≤ i0 + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i0 + 1 + L : ℕ) : ℝ)) * g.η ≤ (tileEnd α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i0 + 1 + L ≤ tileEnd α by omega)) g.log_step_pos.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i0 + 1 + L : ℕ) : ℝ)) * g.η = ((i0 : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.arity_mul_mesh_sq_le_grid_span
    unfold IsScaledIntegral.gridRatioPower at h5
    rw [div_lt_iff₀ (by positivity)] at hs
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have hNonzeroFactorSupport := mul_le_mul_of_nonneg_left h5 hμ0.le
    have hStatusExpansion := mul_lt_mul_of_pos_right hs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [tiledLimitData_stepHeight_of_lt hT α.isLt hi0 htop]
  by_cases hd : d < initialStepBoxHeight m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ initialStepBoxHeight m (2 ^ h) k a := by unfold initialStepBoxHeight exists_level_extension_gadget; omega
    have hM : weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d ≤ depthGridThreshold (stepBandLimit m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := lt_levelExtensionGadget_of_lt_profile (regB_two hm) (regB_thr _ _ _)
        (div_pos hμ0 (mul_pos hr0 hTransportedMembership)) hc
      have h2 : exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) a) (μ / (r α * wd)) ≤
          exists_level_extension_gadget (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        padded_count_antitone_mu _ _ hy
      unfold initialStepBoxHeight at hd
      omega
    rw [if_neg (show d ≠ 0 by omega), add_zero,
      regB_r0 (by positivity) ((remainderBoxProfile_le_targetProfile m k hTransportedMembership hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

/-- Bounds the squared discrepancy of the combined tiled profile at level zero above the lower cutoff. -/
theorem combinedTiledProfile_sq_diff_zero_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.gridEndpoint L < μ) :
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a 0 μ : ℝ) -
        ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) 0 μ : ℝ)) ^ 2 ≤
      (basePoint (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hlo := linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - α) (lowerGridWindow g L m ℓ wd μ)
  have hS := linearSliceRamp_nonneg_and_le_one (2 ^ h) a (bandLogReductionSum m k wd (r α) μ 0 / profileHeightBound (stepBandLimit m))
  unfold combinedTiledProfile
  rw [singleLevelDigitProfile_apply_eq_ite, if_pos rfl, truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hμ, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ hS.1]
  by_cases hq : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i, -, -, -, e⟩ := regB_mem hR hT α.isLt hμ hq (a := a) (d := 0)
    rw [e, if_pos (by unfold exists_level_extension_gadget; omega), if_pos hq, NNReal.coe_one, min_def]
    split_ifs <;> nlinarith [hS.1, hlo.2]
  push Not at hq
  rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hq, if_neg (not_le.2 hq),
    remainderBoxProfile_eq_zero_above_exp hT α.isLt hq 0, zero_div, linearSliceRamp_at_zero, zero_add, min_eq_right hlo.2]
  simp

/-- Bounds the squared discrepancy of the combined tiled profile at positive digit levels by indicator differences. -/
theorem combinedTiledProfile_sq_diff_pos_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.gridEndpoint L < μ) :
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
        ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.encodedInput i).indicator 1 μ *
          ((if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < boxSuperlevelCount (stepBandLimit m) (depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hTransportedMembership := hT.scale_parameter_pos
  have hr := hT.scale_factor_mem_Icc α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.base_scale_pos
  have hB := regB_two hT.m_ge
  have hrw := mul_pos hr0 hTransportedMembership
  have hy : 0 < μ / (r α * wd) := div_pos ((mul_pos hβ (Real.exp_pos _)).trans hμ) hrw
  have hW := remainderBoxProfile_eq_of_threshold_le (m := m) (k := k) hTransportedMembership hr0 hr.2 hR.two_mul_band_le_arity_grid hμ.le d
  have hSliceRampBounds := linearSliceRamp_nonneg_and_le_one (2 ^ h) a (weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d / profileHeightBound (stepBandLimit m))
  unfold combinedTiledProfile
  rw [singleLevelDigitProfile_apply_eq_ite, if_neg (show d ≠ 0 by omega), truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hμ, add_zero, add_zero, hW,
    min_eq_right (Real.toNNReal_le_one.mpr hSliceRampBounds.2), Real.coe_toNNReal _ hSliceRampBounds.1]
  by_cases hMuLeTargetExp : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i0, hL, hi0, hmem, e⟩ := regB_mem hR hT α.isLt hμ hMuLeTargetExp (a := a) (d := d)
    rw [e, if_pos hMuLeTargetExp, one_mul, Finset.sum_eq_single_of_mem i0 (Finset.mem_Ico.mpr ⟨hL, hi0⟩)]
    swap
    · intro j _ hj
      rw [Set.indicator_of_notMem (fun hq => hj (scaleBin_index_eq_of_mem hq hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i0 * g.η) / (r α * wd) := by positivity
    have hNextBinScaledPos : 0 < g.β * Real.exp ((i0 + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := regB_thr (stepBandLimit m) (2 ^ h) a
    have hc1 := regB_thr (stepBandLimit m) (2 ^ h) (a + 1)
    have hcc := regB_mono (stepBandLimit m) (2 ^ h) a
    have hFirstGatedBranchEval := lt_realStepGadget_iff_lt_profile hB hc0 hy hd
    have hSecondGatedBranchEval := lt_realStepGadget_iff_lt_profile hB hc1 hy hd
    have hStepGadgetOrPowEq := lt_realStepGadget_iff_lt_profile hB hc1 hyi hd
    have hNextBinGadgetIff := lt_realStepGadget_iff_lt_profile hB hc1 hNextBinScaledPos hd
    have hNormNonzeroOrSign := box_profile_antitone_mu (stepBandLimit m) d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 := box_profile_antitone_mu (stepBandLimit m) d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1) < weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have hThresholdLtProfile := lt_of_lt_of_le hQ hNormNonzeroOrSign
      rw [if_pos ((lt_levelGadget_iff_lt_realStepGadget hd).2 (hStepGadgetOrPowEq.mpr hThresholdLtProfile)), if_pos (hStepGadgetOrPowEq.mpr hThresholdLtProfile), if_pos (hFirstGatedBranchEval.mpr hP), if_pos (hSecondGatedBranchEval.mpr hQ),
        regB_r1 (by positivity) hQ.le]
      split_ifs <;> norm_num
    · rw [if_neg (mt hSecondGatedBranchEval.mp hQ), if_neg fun hq => hQ (lt_of_lt_of_le (hNextBinGadgetIff.mp hq) hM1)]
      by_cases hThresholdLtProfile : depthGridThreshold (stepBandLimit m) (2 ^ h) (a + 1) <
          weightedBoxProfile (stepBandLimit m) (g.β * Real.exp (i0 * g.η) / (r α * wd)) d
      · rw [if_pos ((lt_levelGadget_iff_lt_realStepGadget hd).2 (hStepGadgetOrPowEq.mpr hThresholdLtProfile)), if_pos (hStepGadgetOrPowEq.mpr hThresholdLtProfile)]
        by_cases hP : depthGridThreshold (stepBandLimit m) (2 ^ h) a < weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d
        · rw [if_pos (hFirstGatedBranchEval.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [hSliceRampBounds.1, hSliceRampBounds.2]
        · rw [if_neg (mt hFirstGatedBranchEval.mp hP), regB_r0 (by positivity) (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun hq => hThresholdLtProfile (hStepGadgetOrPowEq.mp ((lt_levelGadget_iff_lt_realStepGadget hd).1 hq))), if_neg (mt hStepGadgetOrPowEq.mp hThresholdLtProfile)]
        by_cases hP : depthGridThreshold (stepBandLimit m) (2 ^ h) a < weightedBoxProfile (stepBandLimit m) (μ / (r α * wd)) d
        · rw [if_pos (hFirstGatedBranchEval.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [hSliceRampBounds.1, hSliceRampBounds.2]
        · rw [if_neg (mt hFirstGatedBranchEval.mp hP), regB_r0 (by positivity) (not_lt.mp hP)]
          simp
  · push Not at hMuLeTargetExp
    rw [truncatedLimit_eq_zero_of_not_mem _ fun i hi => regB_nm hi hMuLeTargetExp, if_neg (not_le.2 hMuLeTargetExp),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, remainderBoxProfile_eq_zero_above_exp hT α.isLt hMuLeTargetExp d, zero_div, linearSliceRamp_at_zero]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (regB_nm (Finset.mem_Ico.mp hi).2 hMuLeTargetExp), zero_mul]

end ShuktaAnalysis

namespace ShuktaAnalysis

open ShuktaAnalysis.StepBoxUnion MeasureTheory

/-- Indicator function equal to one when a digit level lies below the real step gadget bound. -/
private def stepGadgetIndicator (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < boxSuperlevelCount B c y then 1 else 0

/-- Logarithmic density integrand for transitions between adjacent slice thresholds over a scale interval. -/
private def sliceTransitionIntegrand (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (stepGadgetIndicator B (depthGridThreshold B A a) d (μ / w) - stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (μ / w)) / μ

/-- Jump of the step gadget indicator across a single exponential grid bin. -/
private def binDiscretizationJump (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

/-- Piecewise logarithmic density sum of step gadget jumps across exponential grid bins. -/
private def binJumpDensitySum (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.encodedInput i).indicator (fun x => binDiscretizationJump g B A w a d i / x) μ

private theorem antitone_realStepGadget (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => boxSuperlevelCount B c μ := by
  intro μ μ' h
  unfold boxSuperlevelCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (box_profile_antitone_mu B i h)⟩

private theorem measurable_stepGadgetIndicator_div (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => stepGadgetIndicator B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => boxSuperlevelCount B c (μ / w) :=
    fun x y hxy => antitone_realStepGadget B c (div_le_div_of_nonneg_right hxy hw.le)
  exact Measurable.ite (hmono.measurable (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem stepGadgetIndicator_nonneg {B : ℕ} {c : ℝ} {d : ℕ} {y : ℝ} : 0 ≤ stepGadgetIndicator B c d y := by
  unfold stepGadgetIndicator
  split_ifs <;> norm_num

private theorem abs_sub_stepGadgetIndicator_le {B : ℕ} {c c' : ℝ} {d : ℕ} {y : ℝ} :
    |stepGadgetIndicator B c d y - stepGadgetIndicator B c' d y| ≤ 1 := by
  unfold stepGadgetIndicator
  split_ifs <;> norm_num

private theorem sum_stepGadgetIndicator_le (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, stepGadgetIndicator B c d y ≤ boxSuperlevelCount B c y := by
  unfold stepGadgetIndicator
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card fun d hd => Finset.mem_range.2 (Finset.mem_filter.1 hd).2).trans_eq (Finset.card_range _)

private theorem integrableOn_div_Ioc {f : ℝ → ℝ} {j u C : ℝ} (hj : 0 < j) (hf : Measurable f) (h : ∀ μ, |f μ| ≤ C) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioc j u) :=
  Measure.integrableOn_of_bounded (M := C / j) measure_Ioc_lt_top.ne (hf.div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun μ hμ => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hj.trans hμ.1)]
      exact div_le_div₀ ((abs_nonneg _).trans (h μ)) (h μ) hj hμ.1.le))

private theorem integrable_sliceTransitionIntegrand {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (sliceTransitionIntegrand B A j u w a d) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc hj
    ((measurable_stepGadgetIndicator_div B _ d hw).sub (measurable_stepGadgetIndicator_div B _ d hw))
    fun _ => abs_sub_stepGadgetIndicator_le)

private theorem beta_mul_exp_step_pos (g : IsScaledIntegral) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.base_scale_pos (Real.exp_pos _)

private theorem measurableSet_scaleBin (g : IsScaledIntegral) (i : ℕ) : MeasurableSet (g.encodedInput i) := measurableSet_Ioc

private theorem integrable_indicator_div_scaleBin (g : IsScaledIntegral) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.encodedInput i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc (beta_mul_exp_step_pos g i) measurable_const fun _ => le_rfl)

private theorem integrable_binJumpDensitySum (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (binJumpDensitySum g B A w L I a d) :=
  integrable_finsetSum _ fun i _ => integrable_indicator_div_scaleBin g i _

private theorem encoded_input_integral (g : IsScaledIntegral) (i : ℕ) (c : ℝ) :
    ∫ x in g.encodedInput i, c / x = c * g.η := by
  have hp := beta_mul_exp_step_pos g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.log_step_pos])) g.base_scale_pos.le
  unfold IsScaledIntegral.encodedInput
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.base_scale_pos.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem integral_binJumpDensitySum_eq (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), binJumpDensitySum g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i * g.η := by
  unfold binJumpDensitySum
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_div_scaleBin g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.encodedInput i ⊆ Set.Ioi 0 := fun x hx => lt_trans (beta_mul_exp_step_pos g i) hx.1
  rw [setIntegral_indicator (measurableSet_scaleBin g i), Set.inter_eq_right.2 hsub, encoded_input_integral]

private theorem sum_binDiscretizationJump_eq_sub (g : IsScaledIntegral) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (hLeftSupportConstraint : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i =
      stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, hLeftSupportConstraint using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold binDiscretizationJump
    push_cast
    ring

private theorem sum_level_sum_binJump_le (g : IsScaledIntegral) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (hLeftSupportConstraint : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, binDiscretizationJump g B A w a d i ≤ (boxScale B : ℝ) / 8 + 3 := by
  simp_rw [sum_binDiscretizationJump_eq_sub g B A w a _ hLeftSupportConstraint]
  set y := g.β * Real.exp (L * g.η) / w
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, stepGadgetIndicator B (depthGridThreshold B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => sub_le_self _ stepGadgetIndicator_nonneg
    _ ≤ boxSuperlevelCount B (depthGridThreshold B A (a + 1)) y := sum_stepGadgetIndicator_le _ _ _ _
    _ ≤ exists_level_extension_gadget B (depthGridThreshold B A (a + 1)) y := by
        unfold exists_level_extension_gadget
        exact_mod_cast le_max_right _ _
    _ ≤ _ := fiber_step_budget_le_node_budget (by unfold depthGridThreshold profileHeightBound; positivity)
          (div_pos (beta_mul_exp_step_pos g L) hw)

private theorem sum_integral_sliceTransition_le {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (hSeparatorCondition : j ≤ u) (hw : 0 < w)
    (hBlockHeightLeBound : boxScale B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), sliceTransitionIntegrand B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_sliceTransitionIntegrand (B := B) (A := A) (u := u) hj hw a d
  rw [← Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun d _ => (hint a d).integrableOn,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_div_Ioc hj measurable_const fun _ => le_rfl)).integrableOn
          fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · simp only [sliceTransitionIntegrand, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div, Finset.sum_range_sub']
          apply div_le_div_of_nonneg_right _ (hj.trans hμ.1).le
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, stepGadgetIndicator B (depthGridThreshold B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => sub_le_self _ stepGadgetIndicator_nonneg
            _ ≤ boxSuperlevelCount B (depthGridThreshold B A 0) (μ / w) := sum_stepGadgetIndicator_le _ _ _ _
            _ ≤ m' := by exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_range _).le.trans hBlockHeightLeBound)
        · simp [sliceTransitionIntegrand, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hj.le)),
          ← intervalIntegral.integral_of_le hSeparatorCondition]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj (hj.trans_le hSeparatorCondition), div_eq_mul_inv]

section
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tileEnd : ℕ → ℕ}

/-- Logarithmic L2 discrepancy at a single digit level between the combined tiled profile and target limit profile. -/
def tiledProfileLevelError (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
      ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ

private theorem tiledProfileLevelError_pos_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    tiledProfileLevelError hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), sliceTransitionIntegrand (stepBandLimit m) (2 ^ h) (g.gridEndpoint L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw : 0 < r α * wd := mul_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.scale_parameter_pos
  have h1 := integrable_sliceTransitionIntegrand (B := stepBandLimit m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)))
    (h1.add h2).integrableOn ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  beta_reduce
  by_cases hMuBelowCutoffOrMem : μ ≤ g.gridEndpoint L
  · rw [combinedTiledProfile_eq_below_cutoff hR hT hE α a d hμ0 hMuBelowCutoffOrMem]
    have ht : binJumpDensitySum g (stepBandLimit m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => absurd (lt_of_le_of_lt (by
          unfold IsScaledIntegral.gridEndpoint IsScaledIntegral.gridRatioPower
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_Ico.1 hi).1) g.log_step_pos.le)) g.base_scale_pos.le) h'.1)
        (not_lt.2 hMuBelowCutoffOrMem)) _
    simp [ht, sliceTransitionIntegrand, not_lt.2 hMuBelowCutoffOrMem]
  · have hLowerCutoffLtMu : g.gridEndpoint L < μ := lt_of_not_ge hMuBelowCutoffOrMem
    refine (div_le_div_of_nonneg_right (combinedTiledProfile_sq_diff_pos_le hR hT hE α a hd hLowerCutoffLtMu) hμ0.le).trans
      (le_of_eq ?_)
    rw [add_div, Finset.sum_div]
    congr 1
    · unfold sliceTransitionIntegrand stepGadgetIndicator
      by_cases hMuLeTargetExp : μ ≤ g.β * Real.exp (iA α * g.η) <;> simp [Set.indicator_apply, hLowerCutoffLtMu, hMuLeTargetExp]
    · unfold binJumpDensitySum
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hMemGridCell : μ ∈ g.encodedInput i
      · rw [Set.indicator_of_mem hMemGridCell, Set.indicator_of_mem hMemGridCell, Pi.one_apply, one_mul]
        rfl
      · rw [Set.indicator_of_notMem hMemGridCell, Set.indicator_of_notMem hMemGridCell, zero_mul, zero_div]

/-- Bounds the sum of logarithmic L2 profile errors over all slices and positive digit levels. -/
theorem sum_pos_levels_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tiledProfileLevelError hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.gridEndpoint L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  have hw : 0 < r α * wd := mul_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.scale_parameter_pos
  have hTransportedMembership := hT.scale_parameter_pos
  have hOriginalDigitsAligned := hE.1 α α.isLt
  have hTwelveLeBoxScale : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast hTwelveLeBoxScale
  have hBlockHeightLeBound : boxScale (stepBandLimit m) ≤ m := by
    unfold boxScale stepBandLimit
    omega
  have hSeparatorCondition : g.gridEndpoint L ≤ g.β * Real.exp (iA α * g.η) := by
    have := (le_mul_of_one_le_right hj.le (one_le_pow₀ (by norm_cast; omega) : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2))).trans
      hR.half_width_le_window_log_width
    nlinarith [hOriginalDigitsAligned.2.2.1]
  have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 - g.η)
    have := g.log_step_le_one_fiftieth
    rw [show (1 : ℝ) = 1 - g.η + g.η by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
    tiledProfileLevelError_pos_le hR hT hE α a (Finset.mem_Ico.1 hd).1).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      sliceTransitionIntegrand (stepBandLimit m) (2 ^ h) (g.gridEndpoint L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    refine (sum_integral_sliceTransition_le hj hSeparatorCondition hw hBlockHeightLeBound _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hWidthDivCutoffPos : 0 < (m : ℝ) * wd / g.gridEndpoint L := div_pos (by positivity) hj
    rw [← Real.log_exp 1, ← Real.log_mul hWidthDivCutoffPos.ne' (Real.exp_pos 1).ne']
    exact Real.log_le_log (div_pos (hj.trans_le hSeparatorCondition) hj) (by
      rw [div_mul_eq_mul_div]
      have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ m * wd)
      exact div_le_div_of_nonneg_right (by linarith [hOriginalDigitsAligned.2.2.2.1]) hj.le)
  · refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring : ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) = _)
    simp_rw [integral_binJumpDensitySum_eq, ← Finset.sum_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ g.log_step_pos.le
    refine (sum_level_sum_binJump_le g _ _ hw _ _ (hT.tiles α α.isLt).1).trans ?_
    linarith [show (boxScale (stepBandLimit m) : ℝ) ≤ m by exact_mod_cast hBlockHeightLeBound]

theorem tiledProfileLevelError_zero_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd)
    (α a : Fin (2 ^ h)) :
    tiledProfileLevelError hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.gridEndpoint L),
      (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj : 0 < g.gridEndpoint L := mul_pos g.base_scale_pos (Real.exp_pos _)
  set Q : ℝ → ℝ := fun μ => (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a 0 μ : ℝ) -
      ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have hComparisonInequality : 2 ≤ m := by
    have := hT.m_ge
    omega
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.log_bound_ge_two_hundred
  have hTransportedMembership : 0 < wd := hT.scale_parameter_pos
  have hUniformPointwiseBound : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.gridEndpoint L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.gridEndpoint L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases hMuBelowCutoffOrMem : μ ∈ Set.Ioi (g.gridEndpoint L)
      · rw [Set.indicator_of_mem hMuBelowCutoffOrMem]
      · rw [Set.indicator_of_notMem hMuBelowCutoffOrMem]
        simp only [hF]
        rw [combinedTiledProfile_eq_below_cutoff hR hT hE α a 0 hμ (not_lt.1 hMuBelowCutoffOrMem)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have hIntegrandZeroAboveTop : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, primeWindowRamp_eq_zero_of_gt hComparisonInequality hℓ hTransportedMembership h1, linearSliceRamp_at_zero, if_neg h2]
    simp
  have hφ := measurable_primeWindowRamp g L m ℓ wd
  have hSlicedRampMeasOrLeOne : Measurable fun μ => basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ) := by
    unfold basePoint
    fun_prop
  have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hIntegrableOnAboveCutoff : IntegrableOn Q (Set.Ioi (g.gridEndpoint L)) := by
    have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hLowerCutoffLeSupportTop : g.gridEndpoint L ≤ R := le_max_of_le_left (by
      have := (le_mul_of_one_le_right hj.le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2))).trans
        hR.half_width_le_window_log_width
      nlinarith)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hLowerCutoffLeSupportTop]
    refine IntegrableOn.union ?_ ?_
    · refine integrableOn_div_Ioc (C := 1) hj ((hSlicedRampMeasOrLeOne.sub hind).pow_const 2) fun μ => ?_
      have hl := StepGadgetThresholdLemmas.linearSliceRamp_nonneg_and_le_one (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g L m ℓ wd μ)
      rw [abs_of_nonneg (sq_nonneg _)]
      split_ifs <;> nlinarith [hl.1, hl.2]
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (hIntegrandZeroAboveTop μ hμ).symm) measurableSet_Ioi
  rw [show tiledProfileLevelError hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, hUniformPointwiseBound]
  exact integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun μ hμ =>
    div_nonneg (sq_nonneg _) (hj.trans hμ).le)) hIntegrableOnAboveCutoff ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall
      fun μ hμ => div_le_div_of_nonneg_right (combinedTiledProfile_sq_diff_zero_le hR hT hE α a hμ) (hj.trans hμ).le))

theorem total_tiled_error_numeric_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.gridEndpoint L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := by linarith
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.mesh_pow_six_le_two_pow
  have hA0 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hAm := mul_nonneg hA0 hm0.le
  have hP : (2 : ℝ) ^ h * g.η ≤ 1 := (mul_le_mul hR.two_pow_channels_le hR.log_step_le_one_fiftieth g.log_step_pos.le
    (by positivity)).trans (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 34 ≠ 0), pow_pos hm0 6])
  have hM : (m : ℝ) ^ 2 ≤ 2 ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hM hA0, mul_le_mul_of_nonneg_left hR.log_width_div_cutoff_le hAm,
    mul_le_mul_of_nonneg_left hP hAm, mul_le_mul_of_nonneg_left hP hA0, mul_le_mul_of_nonneg_left hm hAm,
    mul_le_mul_of_nonneg_left hm hA0]

/-- Bounds the total logarithmic L2 discrepancy of the combined tiled profile across all grid indices and levels. -/
theorem sum_total_tiledProfileError_le (hR : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((combinedTiledProfile m (2 ^ h) k wd (r α) (lowerGridWindow g L m ℓ wd) (stepBoxLimitData hT α a α.isLt) α a d μ : ℝ) -
            ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), tiledProfileLevelError hT ℓ α a d ≤ _
  simp_rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by have := hT.m_ge; omega : 0 < 2 * m), Finset.sum_add_distrib]
  refine (add_le_add ((Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => tiledProfileLevelError_zero_le hR hT hE α a).trans ?_)
    ((Finset.sum_le_sum fun α _ => sum_pos_levels_tiledProfileError_le hR hT hE α).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring))).trans
    (total_tiled_error_numeric_le hR)
  simpa [← Fin.sum_univ_eq_sum_range, ← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left hE.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 ^ h)

end

end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RegimeBounds
open ShuktaAnalysis.StepBoxUnion

section TiledAssemblyAux
variable {w : ShuktaAnalyticData} {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem basic_scale_bounds_of_regime (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hScaleControls.m_ge
  have hκ := hScaleControls.exponent_ge_ten
  have hLogMajorantGeOne : (1 : ℝ) ≤ 200 * ℓ := by linarith [hScaleControls.log_bound_ge_two_hundred]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [hScaleControls.log_bound_ge_two_hundred]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ hLogMajorantGeOne (by omega)
      _ ≤ m := hScaleControls.log_bound_pow_le_mesh
  have hCubicGrowthBound : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans hScaleControls.mesh_pow_le_scale
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) hCubicGrowthBound
  have hTransportedMembership : (m : ℝ) ^ 3 ≤ wd :=
    hCubicGrowthBound.trans ((le_self_pow₀ hS1 (by norm_num)).trans (scale_pow_ten_le_width hScaleControls))
  refine ⟨hm, hℓ, hCubicGrowthBound, hTransportedMembership, ?_⟩
  have hA := hScaleControls.two_pow_channels_le
  have hSupportingCondition : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) hScaleControls.m_ge
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ m by linarith) 12]
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := hScaleControls.mesh_pow_le_scale

theorem grid_remainder_degree_le_scaleG (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, hTransportedMembership, -⟩ := basic_scale_bounds_of_regime hScaleControls
  have hWidthPos : 0 ≤ wd := le_trans (by positivity) hTransportedMembership
  have hBasePos : 0 ≤ 200 * ℓ := by linarith [hScaleControls.log_bound_ge_two_hundred]
  have hSupportingCondition : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact hScaleControls.two_pow_channels_le
        · exact hScaleControls.log_bound_pow_le_mesh
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := hScaleControls.window_top_pow_four_le_budget

theorem admissibleProfileFamily_of_card_le (hScaleControls : PrimeWindowRegime κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, IsBoundedDecreasingDigitProfile (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    HasBoundedPrimeDigitProfiles ω S (2 * m) a := by
  obtain ⟨hm, hℓ, hCubicGrowthBound, -, hSplitALeS⟩ := basic_scale_bounds_of_regime hScaleControls
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) hCubicGrowthBound
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans hSplitALeS, fun P hP => ?_⟩
  have log_node_abs_le_sq := hScaleControls.log_prime_le_log_bound P hP
  have hLogArgumentGeOne : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact log_node_abs_le_sq.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) hScaleControls.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := hCubicGrowthBound

theorem isBoundedDecreasing_dyadicSlice_rem (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ =>
      (basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal) :=
  isBoundedDecreasing_sliced_remainder hT.m_ge hT.scale_parameter_pos (by linarith [(hT.scale_factor_mem_Icc α α.isLt).1]) hT.k_pos _ _

theorem truncatedLimitProfile_apply_le_one {L : ℕ} (t : EquivariantLimitData g L) (iA d : ℕ) (μ : ℝ) :
    t.prefixRankDropProfile iA d μ ≤ 1 :=
  t.truncatedLimitProfile_le_one iA d μ

theorem isBoundedDecreasing_tiledLowerLimit (hT : StepBoxUnionParams g L m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile L) :=
  EquivariantLimitData.isBoundedDecreasing_truncatedLimit _ L
    (by rw [step_box_limit_data_height_eq hT α.isLt a]; exact initial_step_box_height_le_two_mul hT a a.isLt)


end TiledAssemblyAux

end RegimeBounds
end ShuktaAnalysis

namespace ShuktaAnalysis
namespace RegimeBounds
open ShuktaAnalysis.StepBoxUnion

section TiledAssemblyAux
variable {w : ShuktaAnalyticData} {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem isBoundedDecreasing_singleLevel {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (hDigitWeightAdmissibilityBound : ∀ μ, γ μ ≤ 1) : IsBoundedDecreasingDigitProfile n (singleLevelDigitProfile γ) := by
  obtain ⟨h1, h2, h3, h4⟩ := is_bounded_decreasing_single_level hγ ⟨1, hDigitWeightAdmissibilityBound⟩
  exact ⟨h1, h2, h3, fun d hd => h4 d (by omega)⟩

theorem singleLevelDigitProfile_coe_le_one {γ : ℝ → ℝ≥0} (hDigitWeightAdmissibilityBound : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (singleLevelDigitProfile γ d μ : ℝ) ≤ 1 := by
  unfold singleLevelDigitProfile
  split_ifs <;> simp [hDigitWeightAdmissibilityBound]

theorem admissibleProfileFamily_singleLevel {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasBoundedPrimeDigitProfiles ω S n (fun (_ : Nat.Primes) i => singleLevelDigitProfile (f i)) :=
  ⟨fun P _ => ⟨fun i => isBoundedDecreasing_singleLevel hn (hf i) (hf1 i), fun i d μ => (singleLevelDigitProfile_coe_le_one (hf1 i) d μ).trans hS⟩, hc, hP⟩

theorem measurable_sliced_primeWindowRamp (g : IsScaledIntegral) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (basePoint A α (lowerGridWindow g L m ℓ wd ν)).toNNReal :=
  (TiledWindowSupport.measurable_comp_linearSliceRamp A α (measurable_primeWindowRamp g L m ℓ wd)).real_toNNReal

theorem linearSliceRamp_toNNReal_le_one (A α : ℕ) (x : ℝ) : (basePoint A α x).toNNReal ≤ 1 :=
  Real.toNNReal_le_one.mpr (min_le_left _ _)

theorem windowTopIndex_nonneg_and_exp_le {g : IsScaledIntegral} {L m : ℕ} {wd : ℝ} (hComparisonInequality : 2 ≤ (m : ℝ)) (hj : 0 < g.gridEndpoint L)
    (hLowerCutoffLeMWd : g.gridEndpoint L ≤ (m : ℝ) * wd) :
    0 ≤ gridWindowIndex g L m ((m : ℝ) * wd) ∧
    g.gridEndpoint L / 2 * Real.exp (((gridWindowIndex g L m ((m : ℝ) * wd) : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) :=
  GridWindowSetup.edge_index_bound hComparisonInequality hLowerCutoffLeMWd

theorem integral_primeWindowRamp_le {g : IsScaledIntegral} {L m h : ℕ} {ℓ wd : ℝ} {iA tileEnd : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (hTransportedMembership : 0 < wd) (hj : 0 < g.gridEndpoint L) (hE : SnappedGridWindowSpec g L m h ℓ wd iA tileEnd) :
    ∫ μ, lowerGridWindow g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, lowerGridWindow g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.gridEndpoint L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [primeWindowRamp_eq_zero_of_gt hm hℓ hTransportedMembership h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have hNormalizationStep : g.gridEndpoint L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (primeWindowRamp_mem_Icc_zero_one hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, lowerGridWindow g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (primeWindowRamp_mem_Icc_zero_one hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]


end TiledAssemblyAux

end RegimeBounds
end ShuktaAnalysis
end
end
end
