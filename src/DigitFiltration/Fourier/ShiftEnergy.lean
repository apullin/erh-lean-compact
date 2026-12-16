module

public import Amplification.Windows.InterpolationScales
public import Amplification.Lifts.ShiftedStepProfiles
public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Assembly.TruncationAndStability
import DigitFiltration.Replication.RescaledBlocks
import DigitFiltration.Windows.GeometricApproximation
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import DigitFiltration.Profiles.FiberFieldExpansion
import DigitFiltration.Assembly.FractionalSteps
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Profiles.LogarithmicPairings
import DigitFiltration.Shears.PrimeLocalCoordinates
import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Assembly.FlatDigitBoxes
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Fourier.PrimeFieldFibers
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.StandardFrames
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Probability.SampleSpaces
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Assembly.WeightedProfileSums
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Windows.AnalyticSetup
public import Mathlib
public import PrimeEstimate.TiledWindowSums
public import Amplification.Lifts.ResidueTowerPairings
public import ShuktaDegree.AdelicConstruction
public import PrimeEstimate.PrimeIntervalMass
public import PrimeEstimate.DepthIntegrals

/-! Computes log-grid indicator pairings and bounds balanced shift energies and Fourier kernel perturbations for sheared digit filtrations. -/

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis
namespace StepBoxIntegral

/-- Weighted sum of indicator functions over the K logarithmic grid intervals of a scaled integral grid. -/
def stepIndicatorSum (g : IsScaledIntegral) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ

/-- Shows that distinct logarithmic grid intervals of a scaled integral grid are disjoint. -/
theorem gridInterval_disjoint (g : IsScaledIntegral) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.encodedInput i) (g.encodedInput j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.log_step_pos.le)) g.base_scale_pos.le
    simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.log_step_pos.le)) g.base_scale_pos.le
    simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem gridIndicator_mul_gridIndicator (g : IsScaledIntegral) (i j : ℕ) (μ : ℝ) :
    (g.encodedInput i).indicator (1 : ℝ → ℝ) μ * (g.encodedInput j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.encodedInput i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.encodedInput i <;> simp [h1]
  · have hd := gridInterval_disjoint g h
    by_cases h1 : μ ∈ g.encodedInput i
    · have h2 : μ ∉ g.encodedInput j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem stepIndicatorSum_mul (g : IsScaledIntegral) (u v : ℕ → ℝ) (μ : ℝ) :
    stepIndicatorSum g u μ * stepIndicatorSum g v μ = stepIndicatorSum g (fun i => u i * v i) μ := by
  unfold stepIndicatorSum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.encodedInput j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := gridIndicator_mul_gridIndicator g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ * (v i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.encodedInput i).indicator (1 : ℝ → ℝ) μ * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ * (v j * (g.encodedInput j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.encodedInput i).indicator (1 : ℝ → ℝ) μ * (g.encodedInput j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem gridEndpoint_pos (g : IsScaledIntegral) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.base_scale_pos (Real.exp_pos _)

theorem gridEndpoint_le_succ (g : IsScaledIntegral) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.log_step_pos])) g.base_scale_pos.le

theorem indicator_one_div_eq_indicator_inv (g : IsScaledIntegral) (i : ℕ) :
    (fun μ : ℝ => (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ) = (g.encodedInput i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.encodedInput i <;> simp [h]

theorem integrableOn_inv_gridInterval (g : IsScaledIntegral) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.encodedInput i) := by
  have hlo := gridEndpoint_pos g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrableOn_gridIndicator_div (g : IsScaledIntegral) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [indicator_one_div_eq_indicator_inv]
  exact ((integrableOn_inv_gridInterval g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem setIntegral_gridIndicator_div (g : IsScaledIntegral) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := gridEndpoint_pos g i
  have hle := gridEndpoint_le_succ g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.encodedInput i = g.encodedInput i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [IsScaledIntegral.encodedInput, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.encodedInput i) := by unfold IsScaledIntegral.encodedInput; exact measurableSet_Ioc
  rw [indicator_one_div_eq_indicator_inv, setIntegral_indicator hm, hsub]
  have ht : g.encodedInput i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [IsScaledIntegral.encodedInput]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.base_scale_pos.ne', ← Real.exp_sub, Real.log_exp]
  ring

/-- Computes the logarithmic integral of a grid step-indicator sum over (0, ∞). -/
theorem setIntegral_stepIndicatorSum_div (g : IsScaledIntegral) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), stepIndicatorSum g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => stepIndicatorSum g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [stepIndicatorSum, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, setIntegral_gridIndicator_div]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrableOn_gridIndicator_div g i).const_mul _



theorem step_profile_coe_eq_ite {g : IsScaledIntegral} (S : StepBoxUnion g) (m : ℕ) (μ : ℝ) :
    ((S.prefixAggregate m μ : ℝ≥0) : ℝ) = stepIndicatorSum g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold StepBoxUnion.prefixAggregate stepIndicatorSum
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem stepBoxWeight_eq_stepSum (g : IsScaledIntegral) (S : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k m : ℕ) (μ : ℝ) :
    ((shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ : ℝ≥0) : ℝ) =
      stepIndicatorSum g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold shiftedStepBoxProfile stepIndicatorSum
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

/-- Evaluates the pairing integral between a step-box prefix aggregate and a shifted step-box weight profile. -/
theorem pairing_prefixAggregate_stepBoxWeight {g : IsScaledIntegral} (S S' : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k n : ℕ) :
    logProfilePairing n S.prefixAggregate (shiftedStepBoxProfile g S' hi s P MatchesOrbitActivity k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S' hi s P i / MatchesOrbitActivity).toNNReal : ℝ≥0) : ℝ) := by
  unfold logProfilePairing
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [step_profile_coe_eq_ite, stepBoxWeight_eq_stepSum, stepIndicatorSum_mul]
  exact setIntegral_stepIndicatorSum_div g _

theorem total_valuation_eq_total_mass (g : IsScaledIntegral) (S' : StepBoxUnion g) (hi s : ℝ) (P : ℕ) (MatchesOrbitActivity : ℝ) (k n : ℕ) :
    logTotalValuation n (shiftedStepBoxProfile g S' hi s P MatchesOrbitActivity k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S' hi s P i / MatchesOrbitActivity).toNNReal : ℝ≥0) : ℝ) := by
  unfold logTotalValuation
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [stepBoxWeight_eq_stepSum]
  exact setIntegral_stepIndicatorSum_div g _

/-- Evaluates the telescoping triangular difference sum over range n to φ * f. -/
theorem sum_triangular_step_diff_eq (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem truncatedStepWeight_nonneg {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ truncatedStepWeight g S hi s P i := by
  unfold truncatedStepWeight
  split_ifs
  · exact le_min (gridEndpoint_pos g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

/-- Simplifies the grid-step product of the step-box weight coefficient with φ_i and f_i. -/
theorem stepBoxCoeff_mul_phi_mul_f {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (truncatedStepWeight g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold truncatedStepWeight
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have hStepFPos : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ hStepFPos.le, mul_div_cancel₀ _ hStepFPos.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem valuation_pairing_eq_prime_factor_sum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : 0 < MatchesOrbitActivity) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.valuationFiltrationPairingSum hi s P = MatchesOrbitActivity * (logProfilePairing n S.prefixAggregate (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0) -
      logTotalValuation n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1)) := by
  rw [pairing_prefixAggregate_stepBoxWeight, total_valuation_eq_total_mass]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (truncatedStepWeight_nonneg S hi hs P i))
      hWitnessEstimate.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold StepBoxUnion.valuationFiltrationPairingSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← stepBoxCoeff_mul_phi_mul_f S hi hs P i, ← sum_triangular_step_diff_eq (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end StepBoxIntegral
end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)

/-- Constructs the prime-power digit filtration obtained by shearing coordinate i by an integer multiple of coordinate j. -/
def shearedDigitFiltration (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.assembleDigitBox S n b fun ω α => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω

/-- Extends an integer-indexed filtration family to the projective line over ZMod p by sending infinity to zero. -/
def extendFamilyToOnePoint (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

/-- Computes the Fano-based error term in the prime-fiber projective convolution estimate. -/
def projectiveFanoErrorTerm (exclSet T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * exclSet ^ 2 * T ^ 4 * (1 + k ^ 2 * fanoBound (8 * card * τ) (3 * T ^ 2))

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.ProfileShiftEnergy
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

section HasBoundedPrimeDigitProfiles

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem profileShift_bounds_and_mul_gap (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.uniformDigitTransfer k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.uniformDigitTransfer k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.uniformDigitTransfer k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.uniformDigitTransfer, h], by simpa [Cone.uniformDigitTransfer, h] using hhi, by simp [Cone.uniformDigitTransfer, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨hLevelOrder, hMuLeHi⟩, h2, -⟩ := profile_gap_bounds m μ hd
    have hμ : 0 < μ := hlo.trans_le hLevelOrder
    have ht : (Cone.uniformDigitTransfer k a c m μ : ℝ) = μ / k := by
      simp only [Cone.uniformDigitTransfer, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right hMuLeHi hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

/-- Shows that shifting an interlaced digit-profile pair by the balanced step preserves bounded decreasing profiles. -/
theorem isBoundedDecreasing_profileShift_pair (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    IsBoundedDecreasingDigitProfile n (a - Cone.uniformDigitTransfer k a c) ∧ IsBoundedDecreasingDigitProfile n (c + Cone.uniformDigitTransfer k a c) := by
  have htc : ∀ m μ, Cone.uniformDigitTransfer k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (profileShift_bounds_and_mul_gap hk hlo hlh profile_gap_bounds m μ).1
    exact_mod_cast this
  have scalarExtensionGaloisAction : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m => by
    unfold Cone.uniformDigitTransfer
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have hVanishing : ∀ m, n ≤ m → Cone.uniformDigitTransfer k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.uniformDigitTransfer, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (scalarExtensionGaloisAction m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (scalarExtensionGaloisAction m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.uniformDigitTransfer k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.uniformDigitTransfer k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, hVanishing m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.uniformDigitTransfer k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.uniformDigitTransfer k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, hVanishing m hm]

end HasBoundedPrimeDigitProfiles


section Integrals

open MeasureTheory

private theorem integral_logDigitMeasure_eq_Ico_aux {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂DigitFiltrations.logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : DigitFiltrations.logDigitMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrable_logDigitMeasure_of_bounded {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (DigitFiltrations.logDigitMeasure p) := by
  have := Shukta.DigitFiltrationSynthesis.ProjectorDecomposition.log_digit_measure_finite (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrable_indicator_sq_logDigitMeasure {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (DigitFiltrations.logDigitMeasure p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrable_logDigitMeasure_of_bounded (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section HasBoundedPrimeDigitProfiles

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

/-- Bounds the quadratic digit-weight energy after a balanced profile shift from below. -/
private theorem digitWeightPairing_shift_lower_bound (hDigitIntervalMeasurable : Shukta.DigitFiltrationSynthesis.openDigitInterval p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p f) + Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p g) (ShuktaAnalysis.restrictToDigitInterval p g) -
        2 / k * ∫ μ in Shukta.DigitFiltrationSynthesis.openDigitInterval p, ((f μ : ℝ) - g μ) ≤
      Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f - t)) (ShuktaAnalysis.restrictToDigitInterval p (f - t)) +
        Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (g + t)) (ShuktaAnalysis.restrictToDigitInterval p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have hDecompositionEq : ∀ h : ℝ → ℝ≥0, ShuktaAnalysis.restrictToDigitInterval p h = I.indicator h := fun h => by simp only [ShuktaAnalysis.restrictToDigitInterval, hDigitIntervalMeasurable, hI]
  have hApproxDigitGapLeTrueGap : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have hWeightPointwiseUpper : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have hIntegralShiftTerm : ∫ μ, q μ ∂DigitFiltrations.logDigitMeasure p = 1 / k * ∫ μ in Shukta.DigitFiltrationSynthesis.openDigitInterval p, ((f μ : ℝ) - g μ) := by
    rw [integral_logDigitMeasure_eq_Ico_aux, hDigitIntervalMeasurable, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases hInDigitInterval : μ ∈ I
      · rw [hq, Set.indicator_of_mem hInDigitInterval, Set.indicator_of_mem hInDigitInterval, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem hInDigitInterval, Set.indicator_of_notMem hInDigitInterval, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (DigitFiltrations.logDigitMeasure p) := by
    refine integrable_logDigitMeasure_of_bounded ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (hApproxDigitGapLeTrueGap μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hWeightPointwiseUpper μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have hPrependLiftShearMatched := integrable_indicator_sq_logDigitMeasure (p := p) hIm hf hfB
  have hIntGSq := integrable_indicator_sq_logDigitMeasure (p := p) hIm hg fun μ => (hWeightPointwiseUpper μ).trans (hfB μ)
  have hIntSubShiftSq := integrable_indicator_sq_logDigitMeasure (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have hIntAddShiftSq := integrable_indicator_sq_logDigitMeasure (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in Shukta.DigitFiltrationSynthesis.openDigitInterval p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂DigitFiltrations.logDigitMeasure p := by
    rw [hIntegralShiftTerm]; ring
  have hsub := integral_sub (μ := DigitFiltrations.logDigitMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (hPrependLiftShearMatched.add hIntGSq) (iq.const_mul 2)
  have hAdditivityLaw := integral_add (μ := DigitFiltrations.logDigitMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) hPrependLiftShearMatched hIntGSq
  have hIntegralAdd := integral_add (μ := DigitFiltrations.logDigitMeasure p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) hIntSubShiftSq hIntAddShiftSq
  have hSecondaryRatePos := integral_const_mul (μ := DigitFiltrations.logDigitMeasure p) (2 : ℝ) q
  have hmono := integral_mono (μ := DigitFiltrations.logDigitMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((hPrependLiftShearMatched.add hIntGSq).sub (iq.const_mul 2)) (hIntSubShiftSq.add hIntAddShiftSq) (fun μ => ?_)
  · unfold Shukta.DigitFiltrationSynthesis.digitWeightPairing
    simp only [hDecompositionEq]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (hApproxDigitGapLeTrueGap μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem shift_energy_le_of_mismatch (hW : HasExplicitDigitIntervalCriteria) (hk : 0 < k) (hlo : 0 < lo) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.limitTowerPairing p n a a + Cone.limitTowerPairing p n c c - 2 / k * restrictedProfileDiffSum p n a c ≤
      Cone.limitTowerPairing p n (a - Cone.uniformDigitTransfer k a c) (a - Cone.uniformDigitTransfer k a c) +
        Cone.limitTowerPairing p n (c + Cone.uniformDigitTransfer k a c) (c + Cone.uniformDigitTransfer k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have hIndexScalePositive : (0 : ℝ) < k := by exact_mod_cast hk
  have hShiftProp : ∀ m μ, (Cone.uniformDigitTransfer k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.uniformDigitTransfer k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have hBasisEmbeddingOrPos : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have hPositiveOrNonneg : Cone.uniformDigitTransfer k a c m μ = 0 :=  by simp [Cone.uniformDigitTransfer, he]
      rw [hPositiveOrNonneg, hBasisEmbeddingOrPos, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have hSideCondition : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨hLevelOrder, -⟩, h2, -⟩ := profile_gap_bounds m μ hSideCondition
      have hμ : 0 < μ := lt_of_lt_of_le hlo hLevelOrder
      have ht : (Cone.uniformDigitTransfer k a c m μ : ℝ) = μ / k := by
        have hAlmostEverywhereCondition : Cone.uniformDigitTransfer k a c m μ = μ.toNNReal / k := by simp [Cone.uniformDigitTransfer, he]
        rw [hAlmostEverywhereCondition, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hIndexScalePositive.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.limitTowerPairing restrictedProfileDiffSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => digitWeightPairing_shift_lower_bound (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (hShiftProp m μ).1) (fun μ => (hShiftProp m μ).2)

end HasBoundedPrimeDigitProfiles


private theorem log_digit_measure_univ_eq_ofReal_log {p : ℕ} [Fact p.Prime] : (logDigitMeasure p).real Set.univ = Real.log p := by
  have h1 : (logDigitMeasure p).real Set.univ = ((logDigitMeasure p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have log_node_abs_le_sq : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, DigitReplication.map_logDigitMeasure_log, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal log_node_abs_le_sq]

theorem profile_dist_sq_le_of_pointwise_bound {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.submoduleDimensionGap p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := Shukta.DigitFiltrationSynthesis.ProjectorDecomposition.log_digit_measure_finite (p := p)
  have hi : ∀ i, DigitFiltrationSynthesis.digitWeightDistSq p (ShuktaAnalysis.restrictToDigitInterval p (f i)) (ShuktaAnalysis.restrictToDigitInterval p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂logDigitMeasure p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, log_digit_measure_univ_eq_ofReal_log]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(ShuktaAnalysis.restrictToDigitInterval p (f i) μ : ℝ) - ShuktaAnalysis.restrictToDigitInterval p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.submoduleDimensionGap p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end ShuktaAnalysis.ProfileShiftEnergy
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

theorem restrictToDigitInterval_eq_self_of_support (hW : HasExplicitDigitIntervalCriteria) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictToDigitInterval p γ = γ := by
  funext μ
  unfold restrictToDigitInterval
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_logDigitMeasure_eq_setIntegral {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂DigitFiltrations.logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : DigitFiltrations.logDigitMeasure p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem setIntegral_Ico_inv_mul_eq_Ioi_div {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem setIntegral_Ioo_eq_Ioi_of_support {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

/-- Identifies the prime-local quadratic and linear profile integrals with their global counterparts under support bounds. -/
theorem localProfileNorms_eq_globalProfileNorms (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumConeSelfPairing p n b = sumLogSelfPairing n b ∧ sumConeTotalValuation p n b = sumLogTotalValuation n b := by
  have hc : ∀ α m, restrictToDigitInterval p (b α m) = b α m := fun α m => restrictToDigitInterval_eq_self_of_support hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold sumConeSelfPairing sumLogSelfPairing Cone.limitTowerPairing logProfilePairing
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, Shukta.DigitFiltrationSynthesis.digitWeightPairing, integral_logDigitMeasure_eq_setIntegral]
    refine setIntegral_Ico_inv_mul_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold sumConeTotalValuation sumLogTotalValuation Cone.totalValuation logTotalValuation
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, Shukta.DigitFiltrationSynthesis.digitWeightMass, integral_logDigitMeasure_eq_setIntegral]
    refine setIntegral_Ico_inv_mul_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem localGapIntegral_eq_globalGapIntegral (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hasValuationTableEntry_of_over : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictedProfileDiffSum p n a c = profileDiffIntegralSum n a c := by
  unfold restrictedProfileDiffSum profileDiffIntegralSum
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine setIntegral_Ioo_eq_Ioi_of_support fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (hasValuationTableEntry_of_over m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.GlobalProjectiveTransfer
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations



variable (w : ShuktaAnalyticData) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet lo hi suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ℤ) (c : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.A.M k)








end ShuktaAnalysis.GlobalProjectiveTransfer
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

/-- Verifies boundedness, monotonicity, and support bounds for a nonnegatively rescaled digit-profile family. -/
theorem scaled_profile_family_bounds {g : IsScaledIntegral} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (hDeterminedOnWitnessBlock : ∀ α, g.IsLogGridStepProfile (a α)) (hFirstConstraint : ∀ α m μ, a α m μ ≤ 1) {MatchesOrbitActivity suppCut : ℝ} (hWitnessEstimate : 0 ≤ MatchesOrbitActivity)
    (hOneLeScale : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < suppCut) :
    (∀ α, IsBoundedDecreasingDigitProfile n ((MatchesOrbitActivity.toNNReal • a) α)) ∧ (∀ α m μ, ((MatchesOrbitActivity.toNNReal • a) α m μ : ℝ) ≤ MatchesOrbitActivity) ∧
      ∀ α m μ, (MatchesOrbitActivity.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < suppCut := by
  have hc : ((MatchesOrbitActivity.toNNReal : ℝ)) = MatchesOrbitActivity := Real.coe_toNNReal _ hWitnessEstimate
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ hSideCondition => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, hVanishing⟩ := ha α
    refine ⟨fun m => ?_, ⟨MatchesOrbitActivity.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show MatchesOrbitActivity.toNNReal * a α m μ = 0
      rw [hVanishing m hm]
      simp
  · show ((MatchesOrbitActivity.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ MatchesOrbitActivity
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast hFirstConstraint α m μ
    rw [NNReal.coe_mul, hc]
    calc MatchesOrbitActivity * (a α m μ : ℝ) ≤ MatchesOrbitActivity * 1 := mul_le_mul_of_nonneg_left h1 hWitnessEstimate
      _ = MatchesOrbitActivity := mul_one MatchesOrbitActivity
  · have hne' : a α m μ ≠ 0 := fun h => hSideCondition (by
      show MatchesOrbitActivity.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.encodedInput i := by
      by_contra h
      push Not at h
      exact hne' ((hDeterminedOnWitnessBlock α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, hMuLeInnerHi⟩ := hμ
    have hη := g.log_step_pos
    have hβ := g.base_scale_pos
    have hGradedIndep : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have hOneLeExpUpper : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp hGradedIndep
    have hIndexLtGridTop : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have hExpStepLeMax : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr hIndexLtGridTop
    constructor
    · calc (1 : ℝ) ≤ g.β := hOneLeScale
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le hOneLeExpUpper
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := hMuLeInnerHi
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left hExpStepLeMax hβ.le
        _ < suppCut := hK

/-- Transfers interlacing and gap lower bounds to a positively rescaled pair of digit profiles. -/
theorem scaled_profile_interlacing_and_gap {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T MatchesOrbitActivity lo hi exclSet : ℝ} {k : ℕ}
    (hWitnessEstimate : 0 < MatchesOrbitActivity) (hHiLeMax : hi ≤ exclSet) (hk : 0 < k) (hCastUpper : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (profile_gap_bounds : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ MatchesOrbitActivity * ((a i m μ : ℝ) - a j m μ) ∧
      MatchesOrbitActivity * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (MatchesOrbitActivity.toNNReal • a) j m μ ≤ (MatchesOrbitActivity.toNNReal • a) i m μ ∧
      (MatchesOrbitActivity.toNNReal • a) i (m + 1) μ ≤ (MatchesOrbitActivity.toNNReal • a) j m μ) ∧
    (∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ∧
        ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / k ≤ ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ∧
        ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((MatchesOrbitActivity.toNNReal : ℝ)) = MatchesOrbitActivity := Real.coe_toNNReal _ hWitnessEstimate.le
  have hdiff : ∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ =
      MatchesOrbitActivity * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have hIndexScalePositive : (0 : ℝ) < k := by exact_mod_cast hk
  have hNormOrOrbitWitness : ∀ m μ, ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ∧
        ((MatchesOrbitActivity.toNNReal • a) i m μ : ℝ) - (MatchesOrbitActivity.toNNReal • a) j m μ ≤ μ := by
    intro m μ hSideCondition
    rw [hdiff] at hSideCondition ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => hSideCondition (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := profile_gap_bounds m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := hCastUpper
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, hNormOrOrbitWitness, fun m μ hSideCondition => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := hNormOrOrbitWitness m μ hSideCondition
    exact ⟨hhi.trans hHiLeMax, h1, h2⟩



end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

section EntropyAndShearLemmas
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_pi_le_sum (F : DigitSampleSpace → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : DigitSampleSpace => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := entropy_le_of_prob_ne_constant hc ()
      have hpr : uniformEventProb (fun _ : DigitSampleSpace => () ≠ ()) = 0 := by simp [uniformEventProb]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : DigitSampleSpace => () :=
        entropy_le_of_fiber_imp hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.indexedSubspaceProduct (Z := fun (x : s) ω => F ω x) fun x => hF x
      have hFunctionEquality : IsDeterminedBy (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (commonRefinement (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (commonRefinement (fun ω => F ω a) fun ω (x : s) => F ω x) := entropy_le_of_fiber_imp ((hF a).commonRefinement hs) hFunctionEquality
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := entropy_pair_le_add (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        entropy_le_of_fiber_imp (Loc.indexedSubspaceProduct (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem uniform_sheared_coords {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) (s : ZMod m) : IsLocallyUniform fun ω α => shearResidueTuple E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := locally_uniform_comp_equiv hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, shearResidueTuple, Function.update_of_ne hij.symm]
  · simp [e, shearResidueTuple, Function.update_of_ne h]

end EntropyAndShearLemmas

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Bounds the distance between two sheared digit filtrations via the Fano binary-entropy error bound. -/
theorem dist_shearedDigitFiltration_le_fano {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α, ∀ μ ∈ openDigitInterval p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α => E α ω) (hCombinedModel : IsLocallyUniform fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω => shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (shearedDigitFiltration S n b E i j s) (shearedDigitFiltration S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * fanoBound ε (n * Real.log p)) := by
  have h₁ := uniform_sheared_coords hij hE (s : ZMod (p ^ n))
  have h₂ := uniform_sheared_coords hij hCombinedModel (s : ZMod (p ^ n))
  refine (dist_digit_box_le_sqrt_entropy S hb hShiftNonneg h₁ h₂).trans ?_
  gcongr
  rw [fanoBound, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω -
      shearResidueTuple E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.commonRefinement h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (entropy_pi_le_sum _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have log_node_abs_le_sq : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω - shearResidueTuple E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (entropy_le_of_prob_ne_constant (hloc α) 0).trans ?_
        have hq : uniformEventProb (fun ω => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω -
            shearResidueTuple E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have hScalarSignOrAnnihilation : 0 ≤ uniformEventProb (fun ω => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω -
            shearResidueTuple E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold uniformEventProb; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hScalarSignOrAnnihilation, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Bounds the difference of squared radial norms of two Fourier kernels by pairwise distances and norm sums. -/
theorem fourierKernel_norm_sq_sub_le {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z r) ^ 2 - radialNorm (realPlaceFourierKernel p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (radialNorm (z v) + radialNorm (z' v)) := by
  have hd := ProjectiveDigit.dist_fiber_le_sum_dist N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, radialNorm (realPlaceFourierKernel p N y r) ≤ ∑ v ∈ N, radialNorm (y v) := fun y => by
    have h := ProjectiveDigit.dist_fiber_le_sum_dist N r (z := y) (z' := fun _ => 0)
    rw [ProjectiveDigit.fiber_zero_family] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ radialNorm (realPlaceFourierKernel p N z' r) := dist_nonneg
  have hReindexedWeightCondition : 0 ≤ radialNorm (realPlaceFourierKernel p N z r) := dist_nonneg
  have hDistanceComparison : radialNorm (realPlaceFourierKernel p N z r) - radialNorm (realPlaceFourierKernel p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (realPlaceFourierKernel p N z r) (realPlaceFourierKernel p N z' r) 0
    unfold radialNorm
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right hDistanceComparison (add_nonneg hReindexedWeightCondition h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone



theorem ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice (w : ShuktaAnalyticData) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h) n a fun ω α => E α ω) := by
  simp only [ShuktaAnalyticData.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left, h, Cone.assembleDigitBox]
  rw [level_slice_finset_box_sum]

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.CoordinateShearEquiv
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations






variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)


section IsFrameOrthogonal
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)




end IsFrameOrthogonal

end ShuktaAnalysis.CoordinateShearEquiv
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.FourierKernelPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem radialNorm_fourierKernel_eq_lift {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z r) = radialNorm (Cone.primePointComplexFourierKernel N z) := by
  unfold realPlaceFourierKernel Cone.primePointComplexFourierKernel
  rw [norm_projective_support_eq_section_norm p _ _ (primePointEmbedding p r)]



open Classical in
/-- Adds the squared entropy of an independent uniform variable when adjoining it to an inserted projective node. -/
theorem radialNorm_sq_lift_insert_indep_pair {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ} {Z₀ : DigitSampleSpace → Θ}
    (hT : Loc T) (hEventualFamilyBound : IsLocallyUniform R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, IsFixedOverVariable Z₀ (z v))
    (hTransportedInputIndependent : IsDeterminedBy T Z₀) (t : ℝ≥0) :
    radialNorm (Cone.primePointComplexFourierKernel (insert w N) (Function.update z w (t • kernelPartitionFiltration W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      radialNorm (Cone.primePointComplexFourierKernel (insert w N) (Function.update z w (t • kernelPartitionFiltration W (commonRefinement T R)))) ^ 2 := by
  rw [← radialNorm_fourierKernel_eq_lift _ _ w, ← radialNorm_fourierKernel_eq_lift _ _ w]
  unfold realPlaceFourierKernel
  have hElementBoundOrMem : primePointEmbedding (K := PrimeFieldClosure p) p w ∉ N.map (primePointEmbedding p) := by rw [Finset.mem_map']; exact hw
  have hTransportedSupportFixed : ∀ v ∈ N.map (primePointEmbedding (K := PrimeFieldClosure p) p), IsFixedOverVariable Z₀ (z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
    intro v statusFlagWeight
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 statusFlagWeight
    rw [ProjectiveDigit.invFun_prime_field_point_apply]; exact hfix v' hv'
  have key := radialNorm_sq_projConv_insert_indep p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))
    hElementBoundOrMem hT hEventualFamilyBound hi hTransportedSupportFixed hTransportedInputIndependent t (primePointEmbedding p w)
  have hActionCompatibility : (insert w N).map (primePointEmbedding (K := PrimeFieldClosure p) p) = insert (primePointEmbedding p w) (N.map (primePointEmbedding p)) := Finset.map_insert _ w N
  have node_prime_approx : ∀ u : W.M.F, ∀ v ∈ insert (primePointEmbedding (K := PrimeFieldClosure p) p w) (N.map (primePointEmbedding p)),
      Function.update z w u (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) =
        Function.update (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointEmbedding p w) u v := by
    intro u v statusFlagWeight
    rcases Finset.mem_insert.1 statusFlagWeight with rfl | statusFlagWeight
    · simp [ProjectiveDigit.invFun_prime_field_point_apply]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 statusFlagWeight
      have hSideCondition : v' ≠ w := by rintro rfl; exact hw hv'
      rw [ProjectiveDigit.invFun_prime_field_point_apply, Function.update_of_ne hSideCondition, Function.update_of_ne, ProjectiveDigit.invFun_prime_field_point_apply]
      exact fun h => hSideCondition ((primePointEmbedding (K := PrimeFieldClosure p) p).injective h)
  rw [hActionCompatibility, projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), ← key]
  rw [(partition_joint_eq_box_of_indep (W := W) hTR).1, smul_box_distrib]

end ShuktaAnalysis.FourierKernelPairing
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)


end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.FourierKernelPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem fixed_by_stabilizer_mono {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') {y : W.M.F} (hy : IsFixedOverVariable Z y) :
    IsFixedOverVariable Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


/-- Replaces coordinate c of a vector-valued random variable by zero and pairs it with an auxiliary variable. -/
def zeroedCoordWithAux {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) : DigitSampleSpace → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_coord_zeroedRest {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : DigitSampleSpace → σ₁ → G} {Z₁ : DigitSampleSpace → Θ}
    (h : IsLocallyUniform (commonRefinement e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : IsLocallyUniform (commonRefinement (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.ofBijective f hf)
  have hi := (locally_uniform_pair_iff.1 hu).2.2
  refine Indep.mono hi (DigitProbabilityLemmas.determined_by_refl _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [zeroedCoordWithAux, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem coord_zeroedRest_factors_iff {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) :
    IsDeterminedBy (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) (commonRefinement e Z₁) ∧
      IsDeterminedBy (commonRefinement e Z₁) (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, zeroedCoordWithAux e Z₁ c ω) = (e ω' c, zeroedCoordWithAux e Z₁ c ω')
    simp only [zeroedCoordWithAux, hω.1, hω.2]
  · intro ω ω' hω
    simp only [zeroedCoordWithAux, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this


end ShuktaAnalysis.FourierKernelPairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

/-- Shows that reindexing coordinates by an equivalence leaves the multi-coordinate digit filtration unchanged. -/
theorem Cone.multi_filtration_reindex_equiv {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {F : DigitSampleSpace → κ → ZMod (p ^ n)} (hF : IsLocallyUniform F) :
    Cone.assembleDigitBox S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.assembleDigitBox S n a F := by
  have hU := (locally_uniform_pi_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family hU.2 (x := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.prime_power_digit_replication_family S (ha k)).replication_bound _ (hU.1 k), (Cone.prime_power_digit_replication_family S (ha k)).eqv.idempotent_fixes_image (hU.1 k)⟩
  have h := hCone.finset_box_map_embedding e.toEmbedding (t := Finset.univ) (u := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm



end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)

theorem digit_family_reduction_compat {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B := by
  unfold uniformEventProb
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)




end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

namespace BinEntropyHelpers








/-- Upper-bounds the binary entropy of x in [0, 1) by 2 * sqrt(x) + x. -/
theorem binEntropy_le_two_sqrt_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · rw [← h]; simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt h0
  have hA : -x * Real.log x ≤ 2 * Real.sqrt x := by
    have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← hrx]
      rw [Real.log_pow]; push_cast; ring
    have hLowerEstimate : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
    rw [Real.log_inv] at hLowerEstimate
    have hm : Real.sqrt x ^ 2 * (Real.sqrt x)⁻¹ = Real.sqrt x := by field_simp
    have hk := mul_le_mul_of_nonneg_left hLowerEstimate (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x ^ 2)
    have hx' : -x * (2 * Real.log (Real.sqrt x)) = 2 * Real.sqrt x ^ 2 * -Real.log (Real.sqrt x) := by
      rw [hrx]; ring
    rw [hl, hx']
    nlinarith [sq_nonneg (Real.sqrt x)]
  have hB : -(1 - x) * Real.log (1 - x) ≤ x := by
    have h1x : 0 < 1 - x := by linarith
    have hOneSubXNeZero : 1 - x ≠ 0 := h1x.ne'
    have hLowerEstimate : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
    rw [Real.log_inv] at hLowerEstimate
    have hk := mul_le_mul_of_nonneg_left hLowerEstimate h1x.le
    have e : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
      field_simp
      ring
    nlinarith
  linarith


end BinEntropyHelpers

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

/-- The scale data imply a digit base of at least seven, its logarithm at least one, and the digit length bounded by the scale. -/
theorem DigitApproximationScales.digit_base_log_and_length_bounds (sc : DigitApproximationScales) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hSideCondition
    have h1 := sc.ω.prime_weights_sum_one
    rw [Finset.not_nonempty_iff_eq_empty.1 hSideCondition, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) (sc.has_bounded_filtration_support P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.depth_mul_log_endpoint_le
  have hCardNatPos : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith






end ShuktaAnalysis
end
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real Filter

theorem sum_prime_filter_Iic_eq_Ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1



end ShuktaAnalysis
end
end
