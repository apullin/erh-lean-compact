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

theorem stepIndicatorSum_mul (g : IsScaledIntegral) (u v : ℕ → ℝ) (μ : ℝ) :
    stepIndicatorSum g u μ * stepIndicatorSum g v μ = stepIndicatorSum g (fun i => u i * v i) μ := by
  unfold stepIndicatorSum
  by_cases h : ∀ i < g.K, μ ∉ g.encodedInput i
  · simp [grid_indicator_sum_eq_zero g _ h]
  push_neg at h
  rcases h with ⟨i, hi, h⟩
  simp [grid_indicator_sum_eq_of_mem g _ hi h]

/-- Computes the logarithmic integral of a grid step-indicator sum over (0, ∞). -/
theorem setIntegral_stepIndicatorSum_div (g : IsScaledIntegral) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), stepIndicatorSum g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h : ∀ i μ, u i * (g.encodedInput i).indicator (1 : ℝ → ℝ) μ / μ = (g.encodedInput i).indicator (fun μ => u i / μ) μ :=
    fun i μ => by by_cases h : μ ∈ g.encodedInput i <;> simp [h]
  have h0 : ∀ x, 0 < g.β * Real.exp x := fun x => mul_pos g.base_scale_pos (Real.exp_pos x)
  have h1 : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := fun i =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.log_step_pos])) g.base_scale_pos.le
  have hI : ∀ i : ℕ, IntegrableOn (fun μ : ℝ => u i / μ) (g.encodedInput i) :=
    fun i => (continuousOn_const.div continuousOn_id fun x hx => ((h0 _).trans_le hx.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp only [stepIndicatorSum, Finset.sum_div, Finset.mul_sum, h]
  rw [integral_finsetSum _ fun i _ => ((hI i).integrable_indicator measurableSet_Ioc).integrableOn]
  unfold IsScaledIntegral.encodedInput
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (h0 _).le)),
    ← intervalIntegral.integral_of_le (h1 i)]
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos (h0 _) (h0 _), mul_div_mul_left _ _ g.base_scale_pos.ne', ← Real.exp_sub, Real.log_exp]
  ring

/-- Evaluates the telescoping triangular difference sum over range n to φ * f. -/
theorem sum_triangular_step_diff_eq (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single_of_mem 0 (by simp; omega) fun b _ hb => by
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]]
      simp
  · rw [hφ h, one_mul, Finset.sum_congr rfl fun m _ => show _ = if m < f then (1 : ℝ) else 0 by
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega], Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by ext m; simp; omega]
    simp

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
    have h : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have key : ∀ x : ℝ, (S.f i : ℝ) * min x (s / S.f i) = min (S.f i * x) s := fun x => by
      rw [mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne']
    rw [← key]
    ring
  · simp [hl]

theorem valuation_pairing_eq_prime_factor_sum {g : IsScaledIntegral} (S : StepBoxUnion g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : 0 < MatchesOrbitActivity) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.valuationFiltrationPairingSum hi s P = MatchesOrbitActivity * (logProfilePairing n S.prefixAggregate (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 0) -
      logTotalValuation n (shiftedStepBoxProfile g S hi s P MatchesOrbitActivity 1)) := by
  have hc : ∀ k m μ, ((shiftedStepBoxProfile g S hi s P MatchesOrbitActivity k m μ : ℝ≥0) : ℝ) =
      stepIndicatorSum g (fun i => ((S.f i - (m + k) : ℕ) : ℝ) * truncatedStepWeight g S hi s P i / MatchesOrbitActivity) μ := fun k m μ => by
    unfold shiftedStepBoxProfile stepIndicatorSum
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.coe_toNNReal _ (by unfold truncatedStepWeight; bound [g.base_scale_pos])]
    rfl
  have hp : ∀ m μ, ((S.prefixAggregate m μ : ℝ≥0) : ℝ) = stepIndicatorSum g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := fun m μ => by
    unfold StepBoxUnion.prefixAggregate stepIndicatorSum
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Pi.one_def]
  simp only [logProfilePairing, logTotalValuation, hc, hp, stepIndicatorSum_mul, setIntegral_stepIndicatorSum_div,
    ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold StepBoxUnion.valuationFiltrationPairingSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← stepBoxCoeff_mul_phi_mul_f S hi hs P i, ← sum_triangular_step_diff_eq (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end StepBoxIntegral

open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

section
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

end

namespace ProfileShiftEnergy
section HasBoundedPrimeDigitProfiles

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem profileShift_bounds_and_mul_gap (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.uniformDigitTransfer k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.uniformDigitTransfer k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.uniformDigitTransfer k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : a m μ = c m μ
  · simpa [Cone.uniformDigitTransfer, h] using div_nonneg (hlo.le.trans hlh) hk'.le
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))
  rw [show (Cone.uniformDigitTransfer k a c m μ : ℝ) = μ / k by
    simp only [Cone.uniformDigitTransfer, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ (hlo.trans_le h1).le, NNReal.coe_natCast]]
  exact ⟨by linarith [div_le_div_of_nonneg_right (by linarith : μ ≤ 2 * μ) hk'.le], div_le_div_of_nonneg_right h2 hk'.le, rfl⟩

/-- Shows that shifting an interlaced digit-profile pair by the balanced step preserves bounded decreasing profiles. -/
theorem isBoundedDecreasing_profileShift_pair (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    IsBoundedDecreasingDigitProfile n (a - Cone.uniformDigitTransfer k a c) ∧ IsBoundedDecreasingDigitProfile n (c + Cone.uniformDigitTransfer k a c) := by
  have htc : ∀ m μ, Cone.uniformDigitTransfer k a c m μ + c m μ ≤ a m μ := fun m μ => by
    exact_mod_cast (profileShift_bounds_and_mul_gap hk hlo hlh profile_gap_bounds m μ).1
  have hT : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const (measurable_real_toNNReal.div_const _)
  have hV : ∀ m, n ≤ m → Cone.uniformDigitTransfer k a c m = 0 := fun m hm => by
    funext μ; simp [Cone.uniformDigitTransfer, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  exact ⟨⟨fun m => (ha.1 m).sub (hT m), ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
      fun m μ => tsub_le_self.trans ((hac m μ).2.trans (le_tsub_of_add_le_left (htc m μ))),
      fun m hm => by simp [ha.2.2.2 m hm, hV m hm]⟩,
    ⟨fun m => (hc.1 m).add (hT m), ⟨B, fun m μ => (add_comm _ _).trans_le ((htc m μ).trans (hB m μ))⟩,
      fun m μ => ((add_comm _ _).trans_le (htc (m + 1) μ)).trans ((hac m μ).2.trans le_self_add),
      fun m hm => by simp [hc.2.2.2 m hm, hV m hm]⟩⟩

open MeasureTheory Cone.FourierProfileStability DigitFiltrationSynthesis in
theorem shift_energy_le_of_mismatch (hW : HasExplicitDigitIntervalCriteria) (hk : 0 < k) (hlo : 0 < lo) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.limitTowerPairing p n a a + Cone.limitTowerPairing p n c c - 2 / k * restrictedProfileDiffSum p n a c ≤
      Cone.limitTowerPairing p n (a - Cone.uniformDigitTransfer k a c) (a - Cone.uniformDigitTransfer k a c) +
        Cone.limitTowerPairing p n (c + Cone.uniformDigitTransfer k a c) (c + Cone.uniformDigitTransfer k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have key := profileShift_bounds_and_mul_gap (hi := max lo hi) hk hlo (le_max_left _ _) fun m μ h =>
    let ⟨⟨h1, h2⟩, h3⟩ := profile_gap_bounds m μ h; ⟨⟨h1, h2.trans (le_max_right _ _)⟩, h3⟩
  have hT : ∀ m, Measurable (Cone.uniformDigitTransfer k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const (measurable_real_toNNReal.div_const _)
  unfold Cone.limitTowerPairing restrictedProfileDiffSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have htc : ∀ μ, Cone.uniformDigitTransfer k a c m μ + c m μ ≤ a m μ := fun μ => by exact_mod_cast (key m μ).1
  have hsq : ∀ φ : ℝ → ℝ≥0, Measurable φ → (∀ μ, φ μ ≤ B) →
      IntegrableOn (fun μ => (φ μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := fun φ hφ h =>
    integrable_weighted_tail_of_eventually_le (hφ.coe_nnreal_real.pow_const 2) (B * B) fun μ _ => by
      have := NNReal.coe_le_coe.2 (h μ); have := (φ μ).2; rw [abs_of_nonneg (by positivity)]; nlinarith
  have I1 := hsq _ (ha.1 m) (hB m)
  have I2 := hsq _ (hc.1 m) fun μ => (hac m μ).1.trans (hB m μ)
  have I3 : IntegrableOn (fun μ => (Cone.uniformDigitTransfer k a c m μ : ℝ) * (a m μ - c m μ)) (openDigitInterval p) (logDigitMeasure p) :=
    integrable_weighted_tail_of_eventually_le ((hT m).coe_nnreal_real.mul ((ha.1 m).coe_nnreal_real.sub (hc.1 m).coe_nnreal_real)) (B * B) fun μ _ => by
      have := (key m μ).1; have := NNReal.coe_le_coe.2 (hB m μ); have := (Cone.uniformDigitTransfer k a c m μ).2; have := (c m μ).2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have I4 : IntegrableOn (fun μ => ((a m μ - Cone.uniformDigitTransfer k a c m μ : ℝ≥0) : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) :=
    hsq _ ((ha.1 m).sub (hT m)) fun μ => tsub_le_self.trans (hB m μ)
  have I5 : IntegrableOn (fun μ => ((c m μ + Cone.uniformDigitTransfer k a c m μ : ℝ≥0) : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) :=
    hsq _ ((hc.1 m).add (hT m)) fun μ => (add_comm _ _).trans_le ((htc μ).trans (hB m μ))
  have I12 : IntegrableOn (fun μ => (a m μ : ℝ) ^ 2 + (c m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := I1.add I2
  have e : 2 / k * ∫ μ in openDigitInterval p, ((a m μ : ℝ) - c m μ) =
      ∫ μ in openDigitInterval p, 2 * ((Cone.uniformDigitTransfer k a c m μ : ℝ) * (a m μ - c m μ)) ∂logDigitMeasure p := by
    rw [← integral_const_mul, hW.1 p, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      DigitWeightTrim.integral_logDigitMeasure_eq_Ico, ← integral_indicator measurableSet_Ico]
    congr 1; funext μ
    by_cases h : μ ∈ Set.Ioo (1 : ℝ) p
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (Set.Ioo_subset_Ico_self h), (key m μ).2.2]
      field_simp [(one_pos.trans h.1).ne']
    · rw [Set.indicator_of_notMem h, Set.indicator_apply]
      split_ifs <;> simp [Set.indicator_of_notMem h]
  simp only [restricted_self_pairing_eq_integral_sq, e, Pi.sub_apply, Pi.add_apply]
  rw [← integral_add I1 I2, ← integral_sub I12 (I3.const_mul 2), ← integral_add I4 I5]
  refine setIntegral_mono (I12.sub (I3.const_mul 2)) (I4.add I5) fun μ => ?_
  have := (key m μ).1
  dsimp only
  rw [NNReal.coe_sub ((self_le_add_right _ _).trans (htc μ)), NNReal.coe_add]
  nlinarith [sq_nonneg (Cone.uniformDigitTransfer k a c m μ : ℝ)]

end HasBoundedPrimeDigitProfiles

theorem profile_dist_sq_le_of_pointwise_bound {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.submoduleDimensionGap p n f g ≤ n * (C ^ 2 * Real.log p) := by
  apply (Cone.FourierProfileStability.profile_dist_sq_le_of_pointwise_bound (k := C / 2) one_pos le_rfl fun m μ _ => by simpa using h m μ).trans_eq
  rw [ProjectiveNodeScores.log_digit_measure_real_univ]
  ring

end ProfileShiftEnergy

theorem restrictToDigitInterval_eq_self_of_support (hW : HasExplicitDigitIntervalCriteria) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictToDigitInterval p γ = γ :=
  restrictToDigitInterval_eq_self hW le_rfl hs

theorem integral_logDigitMeasure_eq_setIntegral {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂DigitFiltrations.logDigitMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ :=
  DigitWeightTrim.integral_logDigitMeasure_eq_Ico g

theorem setIntegral_Ico_inv_mul_eq_Ioi_div {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from one_pos.trans hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

/-- Identifies the prime-local quadratic and linear profile integrals with their global counterparts under support bounds. -/
theorem localProfileNorms_eq_globalProfileNorms (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumConeSelfPairing p n b = sumLogSelfPairing n b ∧ sumConeTotalValuation p n b = sumLogTotalValuation n b :=
  ⟨Finset.sum_congr rfl fun α _ => coneDigitPairing_eq_logProfilePairing hW le_rfl (hs α) (hs α),
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => by
      rw [restrictToDigitInterval_eq_self hW le_rfl (hs α m)]
      exact integral_logDigitMeasure_eq_div fun μ h => hs α m μ (by exact_mod_cast h)⟩

theorem localGapIntegral_eq_globalGapIntegral (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) (hasValuationTableEntry_of_over : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    restrictedProfileDiffSum p n a c = profileDiffIntegralSum n a c :=
  Finset.sum_congr rfl fun m _ => by
    rw [hW.1 p]
    refine (MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (fun μ h => one_pos.trans h.1) fun μ h => ?_).symm
    simp [not_not.1 (mt (hasValuationTableEntry_of_over m μ) h.2), not_not.1 (mt (hcs m μ) h.2)]

/-- Verifies boundedness, monotonicity, and support bounds for a nonnegatively rescaled digit-profile family. -/
theorem scaled_profile_family_bounds {g : IsScaledIntegral} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (hDeterminedOnWitnessBlock : ∀ α, g.IsLogGridStepProfile (a α)) (hFirstConstraint : ∀ α m μ, a α m μ ≤ 1) {MatchesOrbitActivity suppCut : ℝ} (hWitnessEstimate : 0 ≤ MatchesOrbitActivity)
    (hOneLeScale : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < suppCut) :
    (∀ α, IsBoundedDecreasingDigitProfile n ((MatchesOrbitActivity.toNNReal • a) α)) ∧ (∀ α m μ, ((MatchesOrbitActivity.toNNReal • a) α m μ : ℝ) ≤ MatchesOrbitActivity) ∧
      ∀ α m μ, (MatchesOrbitActivity.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < suppCut := by
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ hSideCondition => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, hVanishing⟩ := ha α
    exact ⟨fun m => (hmeas m).const_mul _, ⟨_, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) zero_le⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hanti m μ) zero_le, fun m hm => by simp [hVanishing m hm]⟩
  · exact (NNReal.coe_le_coe.2 (mul_le_of_le_one_right zero_le (hFirstConstraint α m μ))).trans (Real.coe_toNNReal _ hWitnessEstimate).le
  · obtain ⟨i, hi, hμ1, hμ2⟩ : ∃ i < g.K, μ ∈ g.encodedInput i := by
      by_contra h
      push Not at h
      exact hSideCondition (by simp [(hDeterminedOnWitnessBlock α).2 m μ h])
    have hη := g.log_step_pos
    exact ⟨by linarith [le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (by positivity : (0 : ℝ) ≤ i * g.η))],
      by linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hi : (i : ℝ) + 1 ≤ g.K) hη.le)) g.base_scale_pos.le]⟩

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
  refine ⟨fun m μ => ⟨mul_le_mul_of_nonneg_left (hint m μ).1 zero_le, mul_le_mul_of_nonneg_left (hint m μ).2 zero_le⟩,
    fun m μ h => ?_, fun m μ h => ?_⟩
  all_goals
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hWitnessEstimate.le, ← mul_sub] at h ⊢
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := profile_gap_bounds m μ (right_ne_zero_of_mul h)
    have := (div_le_div_of_nonneg_right (by linarith : 2 * μ ≤ 2 * hi) (Nat.cast_nonneg k)).trans (hCastUpper.trans h1)
    first | exact ⟨⟨hlo, hhi⟩, this, h2⟩ | exact ⟨hhi.trans hHiLeMax, this, h2⟩

namespace FourierKernelPairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {σ₁ : Type} [Fintype σ₁] [DecidableEq σ₁]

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
  have key := radialNorm_sq_projConv_insert_indep p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))
    (by rwa [Finset.mem_map']) hT hEventualFamilyBound hi (fun v hv => by
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv; rw [ProjectiveDigit.invFun_prime_field_point_apply]; exact hfix v' hv')
    hTransportedInputIndependent t (primePointEmbedding p w)
  have node_prime_approx : ∀ u : W.M.F, ∀ v ∈ insert (primePointEmbedding (K := PrimeFieldClosure p) p w) (N.map (primePointEmbedding p)),
      Function.update z w u (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) =
        Function.update (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointEmbedding p w) u v := by
    intro u v statusFlagWeight
    rcases Finset.mem_insert.1 statusFlagWeight with rfl | statusFlagWeight
    · simp [ProjectiveDigit.invFun_prime_field_point_apply]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 statusFlagWeight
      have hSideCondition : v' ≠ w := by rintro rfl; exact hw hv'
      simp [ProjectiveDigit.invFun_prime_field_point_apply, hSideCondition, (primePointEmbedding (K := PrimeFieldClosure p) p).injective.ne hSideCondition]
  rw [Finset.map_insert, projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), projective_conv_congr_nodes p _ _ _ _ (node_prime_approx _), ← key]
  rw [(partition_joint_eq_box_of_indep (W := W) hTR).1, smul_box_distrib]

omit [W.IsDense] in
theorem fixed_by_stabilizer_mono {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') {y : W.M.F} (hy : IsFixedOverVariable Z y) :
    IsFixedOverVariable Z' y :=
  fun g hg => hy g (funext fun ω => h _ _ (congrFun hg ω))

/-- Replaces coordinate c of a vector-valued random variable by zero and pairs it with an auxiliary variable. -/
def zeroedCoordWithAux {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) : DigitSampleSpace → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indep_coord_zeroedRest {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : DigitSampleSpace → σ₁ → G} {Z₁ : DigitSampleSpace → Θ}
    (h : IsLocallyUniform (commonRefinement e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c) := by
  classical
  have hu : IsLocallyUniform (commonRefinement (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv h (((Equiv.funSplitAt c G).prodCongr (Equiv.refl Θ)).trans (Equiv.prodAssoc _ _ _))
  refine (locally_uniform_pair_iff.1 hu).2.2.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' hω => ?_
  simp only [Prod.mk.injEq] at hω
  simp only [zeroedCoordWithAux, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, hω.2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun hω.1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem coord_zeroedRest_factors_iff {G Θ : Type} [Zero G] (e : DigitSampleSpace → σ₁ → G) (Z₁ : DigitSampleSpace → Θ) (c : σ₁) :
    IsDeterminedBy (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) (commonRefinement e Z₁) ∧
      IsDeterminedBy (commonRefinement e Z₁) (commonRefinement (fun ω => e ω c) (zeroedCoordWithAux e Z₁ c)) := by
  classical
  refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;> simp only [zeroedCoordWithAux, Prod.mk.injEq] at hω ⊢
  · simp only [hω.1, hω.2, and_self]
  · refine ⟨funext fun b' => ?_, hω.2.2⟩
    by_cases hb : b' = c
    · subst hb; exact hω.1
    · simpa [hb] using congrFun hω.2.1 b'

end FourierKernelPairing

theorem ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice (w : ShuktaAnalyticData) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h) n a fun ω α => E α ω) := by
  simp only [ShuktaAnalyticData.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left, h, Cone.assembleDigitBox]
  rw [level_slice_finset_box_sum]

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

open Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone
section EntropyAndShearLemmas
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_pi_le_sum (F : DigitSampleSpace → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : DigitSampleSpace => () := ⟨∅, fun _ _ _ => rfl⟩
      simpa [digit_prob_eq_zero_of_false (A := fun _ => False) fun _ => id] using
        (entropy_le_of_fiber_imp (Z' := fun ω (x : (∅ : Finset σ)) => F ω x) hc fun ω ω' _ =>
          funext fun x => absurd x.2 (Finset.notMem_empty _)).trans (entropy_le_of_prob_ne_constant hc ())
    | insert a s ha ih =>
      have hs : Loc fun ω (x : s) => F ω x := Loc.indexedSubspaceProduct fun x : s => hF x
      rw [Finset.sum_insert ha]
      refine (entropy_le_of_fiber_imp ((hF a).commonRefinement hs) fun ω ω' h => funext fun ⟨x, hx⟩ => ?_).trans
        ((entropy_pair_le_add (hF a) hs).trans (by linarith))
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨x, hx'⟩
  exact (entropy_le_of_fiber_imp (Loc.indexedSubspaceProduct fun x : (Finset.univ : Finset σ) => hF x)
    fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩).trans (key _)

theorem uniform_sheared_coords {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) (s : ZMod m) : IsLocallyUniform fun ω α => shearResidueTuple E i j s α ω := by
  convert locally_uniform_comp_equiv hE
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => funext fun α => by by_cases h : α = i <;> simp [h, Function.update_apply, hij.symm]
      right_inv := fun x => funext fun α => by by_cases h : α = i <;> simp [h, Function.update_apply, hij.symm] } using 1
  funext ω α
  by_cases h : α = i <;> simp [shearResidueTuple, h, Function.update_apply, hij.symm]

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
  refine (entropy_pi_le_sum _ hloc).trans ((Finset.sum_le_sum (g := fun _ => Real.binEntropy ε + ε * (n * Real.log p))
    fun α _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  have hq : uniformEventProb (fun ω => shearResidueTuple E i j (s : ZMod (p ^ n)) α ω -
      shearResidueTuple E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
    simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
  refine (entropy_le_of_prob_ne_constant (hloc α) 0).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  gcongr
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by unfold uniformEventProb; exact MeasureTheory.measureReal_nonneg, by linarith⟩ ⟨hε, by linarith⟩ hq

/-- Bounds the difference of squared radial norms of two Fourier kernels by pairwise distances and norm sums. -/
theorem fourierKernel_norm_sq_sub_le {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z r) ^ 2 - radialNorm (realPlaceFourierKernel p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (radialNorm (z v) + radialNorm (z' v)) := by
  have hn : ∀ y : OnePoint (ZMod p) → M.F, radialNorm (realPlaceFourierKernel p N y r) ≤ ∑ v ∈ N, radialNorm (y v) := fun y => by
    have h := ProjectiveDigit.dist_fiber_le_sum_dist N r (z := y) (z' := fun _ => 0)
    rwa [ProjectiveDigit.fiber_zero_family] at h
  have h0 : 0 ≤ radialNorm (realPlaceFourierKernel p N z' r) := dist_nonneg
  have h1 : 0 ≤ radialNorm (realPlaceFourierKernel p N z r) := dist_nonneg
  have h2 : radialNorm (realPlaceFourierKernel p N z r) - radialNorm (realPlaceFourierKernel p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (realPlaceFourierKernel p N z r) (realPlaceFourierKernel p N z' r) 0
    unfold radialNorm
    linarith [ProjectiveDigit.dist_fiber_le_sum_dist N r (z := z) (z' := z')]
  rw [Finset.sum_add_distrib]
  nlinarith [mul_le_mul_of_nonneg_right h2 (add_nonneg h1 h0), mul_le_mul_of_nonneg_left (add_le_add (hn z) (hn z'))
    (Finset.sum_nonneg fun _ _ => dist_nonneg : 0 ≤ ∑ v ∈ N, dist (z v) (z' v))]

open MeasureTheory Shukta.MetricCone

theorem digit_family_reduction_compat {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  ScalarCarryProb.uniformEventProb_mono_of_imp h

namespace BinEntropyHelpers

/-- Upper-bounds the binary entropy of x in [0, 1) by 2 * sqrt(x) + x. -/
theorem binEntropy_le_two_sqrt_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · rw [← h]; simp
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1x : 0 < 1 - x := by linarith
  have hA := Real.one_sub_inv_le_log_of_pos hr0
  rw [Real.log_sqrt h0] at hA
  have e : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    rw [← div_eq_mul_inv, div_eq_iff hr0.ne', Real.mul_self_sqrt h0]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * x),
    mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1x) h1x.le, mul_inv_cancel₀ h1x.ne']

end BinEntropyHelpers

/-- The scale data imply a digit base of at least seven, its logarithm at least one, and the digit length bounded by the scale. -/
theorem DigitApproximationScales.digit_base_log_and_length_bounds (sc : DigitApproximationScales) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.prime_weights_sum_one]; exact one_ne_zero)
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) (sc.has_bounded_filtration_support P hP).2
  have hl : 1 ≤ Real.log sc.Y := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  exact ⟨h7, hl, by nlinarith [sc.depth_mul_log_endpoint_le, (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]⟩

theorem sum_prime_filter_Iic_eq_Ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := rfl

end ShuktaAnalysis
end
end
end
