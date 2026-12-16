module

public import Amplification.Galois.TwistedCarryCoupling
public import DigitFiltration.Fourier.ShiftEnergy
public import Amplification.Projective.InsertedNodesPart2
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Projective.ShearPerturbation
public import Amplification.Projective.InsertedNodesPart3
public import DigitFiltration.Fourier.ShearedFamilyEstimates
import Amplification.Projective.DerivativeLowerBounds
import DigitFiltration.Fourier.PiecewiseDecomposition
import DigitFiltration.Profiles.WeightedLines
import DigitFiltration.Windows.StandardFrames
public import NumberFieldTransfer.Nodes.RandomTupleMixing
import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Scalars.PrimeComponents
import DigitFiltration.Profiles.LogarithmicPairings
import NumberFieldTransfer.Nodes.DivisorReduction
public import Amplification.Lifts.ResidueTowerPairings
public import DigitFiltration.Probability.SampleSpaces
import Amplification.Theta.ProfileInterlacing
public import Amplification.Windows.InterpolationScales
public import Amplification.Galois.ThetaWitnesses

/-! Constructs finite and infinity node extensions with global pairing lower bounds and controls infinity Fourier evaluations by swapped profile assemblies. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.ExcessGapPairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

/-- Lower-bounds the log-digit pairing of the excess gap with a truncated slope weight at one digit level. -/
theorem card_mul_gap_min_pairing_sub_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {exclSet : ℝ} (hTermLowerNonneg : 0 ≤ exclSet) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) -
        2 * t * exclSet ≤
      digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) := by
  classical
  letI := ProjectiveNodeScores.is_finite_measure_log_digit_measure (p := p)
  let k : ℝ := N.card
  let d (μ : ℝ) := (a m μ : ℝ) - c m μ
  let E (μ : ℝ) := max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0
  let U := Set.Ioo (1 : ℝ) p
  let C := Set.Icc 0 exclSet ∩ U
  let g := C.indicator fun μ ↦ 2 * (t : ℝ) * μ
  let weight (v : ℝ → ℝ) := U.indicator fun μ ↦ v μ * min (t : ℝ) μ
  have hC : MeasurableSet C := measurableSet_Icc.inter measurableSet_Ioo
  have hd0 μ : 0 ≤ d μ := sub_nonneg.mpr (NNReal.coe_le_coe.2 (hca μ))
  have hk0 : 0 < k := by dsimp [k]; exact_mod_cast (by omega : 0 < N.card)
  obtain ⟨B, hB⟩ := ha.2.1
  have hdb μ : d μ ≤ B := by
    exact (sub_le_self _ (c m μ).2).trans (NNReal.coe_le_coe.2 (hB m μ))
  have hEd μ (hμ : μ ∈ U) : E μ ≤ k * d μ := by
    have hμ0 : 0 < μ := one_pos.trans hμ.1
    exact max_le (by nlinarith [mul_le_mul_of_nonneg_left (min_le_left (d μ) μ) hk0.le]) (mul_nonneg hk0.le (hd0 μ))
  have dm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hm : Measurable fun μ : ℝ ↦ min (t : ℝ) μ := measurable_const.min measurable_id
  have integ {v : ℝ → ℝ} {b : ℝ} (hv : Measurable v) (hb : 0 ≤ b)
      (h : ∀ μ ∈ U, 0 ≤ v μ ∧ v μ ≤ b) : Integrable (weight v) (logDigitMeasure p) := by
    refine Cone.PartitionedFourierApproximation.integrable_of_bounded_log_digit (f := weight v)
      ((hv.mul hm).indicator measurableSet_Ioo) (b * t) ?_
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [weight, Set.indicator_of_mem hμ]
      have hmin : 0 ≤ min (t : ℝ) μ := le_min t.2 (one_pos.trans hμ.1).le
      rw [abs_of_nonneg (mul_nonneg (h μ hμ).1 hmin)]
      exact mul_le_mul (h μ hμ).2 (min_le_left _ _) hmin hb
    · simp only [weight, Set.indicator_of_notMem hμ, abs_zero]
      positivity
  have hdi := integ dm B.2 fun μ _ ↦ ⟨hd0 μ, hdb μ⟩
  have hei : Integrable (weight E) (logDigitMeasure p) :=
    integ (((measurable_const.mul ((measurable_const.mul (dm.min measurable_id)).sub dm)).sub
      (measurable_const.mul measurable_id)).max measurable_const) (by positivity)
      fun μ hμ ↦ ⟨le_max_right _ _, (hEd μ hμ).trans (mul_le_mul_of_nonneg_left (hdb μ) hk0.le)⟩
  have hgi : Integrable g (logDigitMeasure p) := by
    refine Cone.PartitionedFourierApproximation.integrable_of_bounded_log_digit (f := g)
      ((measurable_const.mul measurable_id).indicator hC) (2 * t * exclSet) ?_
    intro μ
    by_cases hμ : μ ∈ C
    · simp only [g, Set.indicator_of_mem hμ]
      rw [abs_of_nonneg (mul_nonneg (by positivity) hμ.1.1)]
      gcongr
      exact hμ.1.2
    · simp only [g, Set.indicator_of_notMem hμ, abs_zero]
      positivity
  have hg : ∫ μ, g μ ∂logDigitMeasure p ≤ 2 * t * exclSet := by
    rw [integral_logDigitMeasure_eq_div (fun μ h ↦ by
      by_contra hm
      exact h (Set.indicator_of_notMem (fun hC ↦ hm hC.2) _))]
    have hfun : (fun μ ↦ g μ / μ) = C.indicator (fun _ ↦ 2 * (t : ℝ)) := by
      funext μ
      dsimp only [g]
      by_cases hμ : μ ∈ C
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, mul_div_cancel_right₀ _ (one_pos.trans hμ.2.1).ne']
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ, zero_div]
    rw [hfun, setIntegral_indicator hC, setIntegral_const, smul_eq_mul]
    have h := measureReal_mono (μ := volume) (show Set.Ioi (0 : ℝ) ∩ C ⊆ Set.Icc 0 exclSet from fun μ hμ ↦ hμ.2.1) measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc_of_le hTermLowerNonneg, sub_zero] at h
    simpa [mul_comm] using mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (t : ℝ) by positivity)
  have hp (v : ℝ → ℝ≥0) :
      digitWeightPairing p (restrictToDigitInterval p v) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) =
        ∫ μ, weight (fun μ ↦ (v μ : ℝ)) μ ∂logDigitMeasure p := by
    unfold digitWeightPairing
    apply integral_congr_ae
    filter_upwards with μ
    by_cases hμ : μ ∈ U
    · simp [restrictToDigitInterval, hW.1 p, weight, Set.indicator_of_mem hμ, show μ ∈ Set.Ioo (1 : ℝ) p from hμ, Real.coe_toNNReal _ (one_pos.trans hμ.1).le]
    · simp [restrictToDigitInterval, hW.1 p, weight, Set.indicator_of_notMem hμ, show μ ∉ Set.Ioo (1 : ℝ) p from hμ]
  rw [hp, hp]
  simp_rw [NNReal.coe_sub (hca _), FourierKernelPairing.const_excess_gap_eq_max, NNReal.coe_sub (hca _)]
  change k * (∫ μ, weight d μ ∂logDigitMeasure p) - _ ≤ ∫ μ, weight E μ ∂logDigitMeasure p
  have hmono := integral_mono ((hdi.const_mul k).sub hgi) hei (show ∀ μ, k * weight d μ - g μ ≤ weight E μ from by
    intro μ
    by_cases hμ : μ ∈ U
    · have hm₀ := le_min t.2 (one_pos.trans hμ.1).le
      simp only [weight, Set.indicator_of_mem hμ]
      by_cases he : d μ = 0
      · have hg0 := Set.indicator_nonneg (s := C) (f := fun μ ↦ 2 * (t : ℝ) * μ)
          (fun μ h ↦ mul_nonneg (by positivity) h.1.1) μ
        exact (by simpa [he] using (show -g μ ≤ E μ * min (t : ℝ) μ by
          exact (neg_nonpos.mpr hg0).trans (mul_nonneg (le_max_right _ _) hm₀)))
      · obtain ⟨hμC, -, hle⟩ := hd μ he
        simp only [g, Set.indicator_of_mem (show μ ∈ C from ⟨hμC, hμ⟩)]
        have h := le_max_left (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0
        change d μ ≤ μ at hle
        have h : k * d μ - 2 * μ ≤ E μ := by simpa [E, min_eq_left hle, two_mul] using h
        have hb := mul_le_mul_of_nonneg_left (min_le_left (t : ℝ) μ) (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (one_pos.trans hμ.1).le)
        calc
          _ = k * (d μ * min (t : ℝ) μ) - 2 * μ * t := by ring
          _ ≤ k * (d μ * min (t : ℝ) μ) - 2 * μ * min (t : ℝ) μ := sub_le_sub_left hb _
          _ = (k * d μ - 2 * μ) * min (t : ℝ) μ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h hm₀
    · have hμC : μ ∉ C := fun h ↦ hμ h.2
      simp [weight, g, hμ, hμC])
  change (∫ μ, k * weight d μ - g μ ∂logDigitMeasure p) ≤ _ at hmono
  rw [integral_sub (hdi.const_mul _) hgi, integral_const_mul] at hmono
  linarith only [hmono, hg]

end ShuktaAnalysis.Field.ExcessGapPairing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T exclSet : ℝ}

/-- Lower-bounds the combined lower-profile and excess-gap pairing sum by the cardinality times the single-profile functional. -/
theorem const_profile_pairing_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hProfileUpperBound : ∀ m μ, (a m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    N.card * (t * totalValuation p n c + ∑ m ∈ Finset.range n,
        digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal)) - 50 * exclSet ^ 2 * T ^ 2 ≤
      t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) +
        ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m))
          (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) -
        3 * t * excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) / (N.card - 2) := by
  have three_le_node_count : (3 : ℝ) ≤ N.card := by simp_all
  set k : ℝ := (N.card : ℝ) with hkDef
  have hca := fun m μ ↦ (hint m μ).1
  have hTermLowerNonneg := le_trans (a 0 0).2 (hProfileUpperBound 0 0)
  have hPositiveOrNonneg := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    grind
  have hC : k * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) := by
    refine FourierKernelPairing.card_mul_totalValuation_le_lower N hW ha hc (fun i μ _ ↦ hint i μ) hk fun m μ _ ↦ ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · bound
    simp_all
  have hTotalValuationComparison : (t : ℝ) * (k * totalValuation p n c) ≤ t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) :=
    mul_le_mul_of_nonneg_left hC hPositiveOrNonneg
  have hP : k * ∑ m ∈ Finset.range n,
        digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) - 2 * n * t * exclSet ≤
      ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m))
        (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) - 2 * t * exclSet ≤
          digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) :=
      fun m _ ↦ ExcessGapPairing.card_mul_gap_min_pairing_sub_le N hW ha hc m (hca m) hk hTermLowerNonneg t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have hPrimeLogLowerBound : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have hCardNatPos : (0 : ℝ) ≤ n := by simp
  have hTimeIndexBound : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) ≤ k * exclSet * T := by
    have h1 : ∀ m ∈ Finset.range n, digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤
        k * exclSet * Real.log p :=
      fun m _ ↦ FourierKernelPairing.const_excess_gap_integral_le N hW m (hca m) hk (hd m) (fun μ ↦ hProfileUpperBound m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * exclSet * Real.log p) ≤ k * exclSet * T := by
      have : 0 ≤ k * exclSet := by positivity
      nlinarith
    grind [excessGapTotalValuation]
  have hG' : 3 * t * excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) / (k - 2) ≤ 9 * exclSet ^ 2 * T := by
    have hCastUpper : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hCastUpper]
    have h1 : 3 * (t : ℝ) * excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) ≤ 3 * t * (k * exclSet * T) :=
      by nlinarith
    have h2 : (t : ℝ) * exclSet ≤ exclSet ^ 2 := by nlinarith
    have h3 : 3 * (t : ℝ) * (k * exclSet * T) ≤ 9 * exclSet ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * exclSet * T) = 3 * k * T * (t * exclSet) := by ring
      have h4 : 3 * k * T * ((t : ℝ) * exclSet) ≤ 3 * k * T * exclSet ^ 2 :=
        by bound
      have h5 : 3 * k * T * exclSet ^ 2 ≤ 9 * exclSet ^ 2 * T * (k - 2) := by
        have : 0 ≤ exclSet ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * exclSet ≤ 4 * exclSet ^ 2 * T := by
    have h1 : (t : ℝ) * exclSet ≤ exclSet ^ 2 := by nlinarith
    nlinarith
  have hCorrespondenceTransfer : 13 * exclSet ^ 2 * T ≤ 50 * exclSet ^ 2 * T ^ 2 := by
    bound
  linarith

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone ShearCouplingPerturb FourierKernelPairing DigitProbabilityLemmas DigitProbability DigitFiltrationStabilizerProjection Function Real Finset Equiv

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
/-- Lower-bounds the prime-fiber sheared convolution norm after inserting a partition filtration via the simplified profile functional. -/
theorem prime_fiber_shear_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) (s : Option ℤ) (hs : optionIntToProjectivePoint p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hAuxiliaryWitnessSpec : i ∉ A) (hjNotMemActive : j ∉ A) (idxType : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : uniformEventProb (fun ω ↦ optionShearLinearComb E i j s ω ≠ idxType (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, uniformEventProb (fun ω ↦ E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    let x := shearedDigitFiltration S n b E i j
    ∀ r, radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2 + 2 * N.card * localPairingTarget p n b i j A t -
        projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card ≤
      radialNorm (realPlaceFourierKernel p (insert (optionIntToProjectivePoint p s) N) (Function.update (extendFamilyToOnePoint x) (optionIntToProjectivePoint p s) (t • kernelPartitionFiltration W Z)) r) ^ 2 := by
  dsimp only
  intro r
  -- Group the pivot with the active coordinates and split off their complement.
  let M := ZMod $ p ^ n
  let c : M := s.elim 0 Int.cast
  let l := s.elim j fun _ ↦ i
  let B := insert l A
  let u : B := ⟨l, by grind⟩
  let e := piEquivPiSubtypeProd (· ∈ B) fun _ ↦ M
  rcases locally_uniform_pair_iff.mp $ locally_uniform_comp_equiv (uniform_sheared_coords hij hE c) e with ⟨hX, hY, hi⟩
  rcases exists_uniform_indep_of_local (B → M) $ hE.1.commonRefinement integerNodeProjectiveConv.1 with ⟨R, hR, hind⟩
  have hr := indep_of_left_factor hind.symm $ determined_by_pair_right _ _

  -- A union bound controls the probability of a disagreement anywhere in B.
  refine
    have hx : _ ≤ #B.attach • τ := ?_
    let ⟨U, Z', hUZ, hf, hg, hp⟩ :=
      exists_coupled_uniform_approx integerNodeProjectiveConv hR hr (fun z a ↦ update κ l idxType a z) hX hx
    ?_
  · simp_rw [ne_iff]
    apply le_trans $ GaloisShuktaAnalysis.FiniteEventUnion.fin_prob_exists_le_sum _
    apply sum_le_card_nsmul
    rintro ⟨a, ha⟩ -
    by_cases h : a = l
    · simpa [h, ← shear_coord_option_eq_linear_comb hij] using hL
    simpa (disch := grind) [shearResidueTuple] using hA a $ by grind

  have hu := eventProb_le_add_of_covered hp hx
    fun _ h g ↦ not_not_intro $ of_not_not g ▸ of_not_not h
  rcases exists_uniform_approx_indep_new_context (locally_uniform_fst_of_pair hUZ).1 hY.1 hY hi.symm
    with ⟨V, hV, hv, hq⟩
  simp [uniformEventProb] at hu hq
  have hB := B.card_le_univ
  rify at hB

  -- Reassemble the two coupled tuples and undo the shear.
  let G := flip $ e.symm ∘ commonRefinement U V
  let E' := shearResidueTuple G i j $ -c
  have hE' := uniform_sheared_coords hij
    (locally_uniform_comp_equiv (locally_uniform_pair_iff.mpr ⟨locally_uniform_fst_of_pair hUZ, hV, hv.symm⟩) e.symm) $ -c

  -- The same error bound works for N and for the enlarged set of nodes.
  have h0 := le_trans t.2 ht
  set f := fanoBound ..
  have : 0 ≤ f := sqrt_nonneg _
  have hErr : exclSet ^ 2 * T ^ 2 * (1 + 16 * N.card.succ ^ 2 * f) ≤
      exclSet ^ 2 * T ^ 4 * (1000 + 1000 * #N ^ 2 * f) := by
    gcongr 3 <;> norm_cast
    nlinarith

  have cmp := shear_conv_norm_sq_le_of_prob_close S b hij hT hn hcard hb profile_le_max_bound h0 hτ hSmallProbParam
  have coord (a : B) : G a = _ := funext fun _ ↦ dite_eq_left a.property
  rcases coord_zeroedRest_factors_iff U Z' u with ⟨f1, f2⟩
  have hclose (d : M) (a : I) : uniformEventProb
      (fun ω ↦ shearResidueTuple E' i j d a ω ≠ shearResidueTuple E i j d a ω) ≤ 8 * Fintype.card I * τ := by
    apply le_trans $ eventProb_le_add_of_covered hu hq _
    · nlinarith
    simp +contextual [E', G, flip, e, shearResidueTuple, update, ite_apply, hij.symm]

  have hF : IsProjectiveAdaptedBasis (E' i) (E' j) (optionIntToProjectivePoint p s) (U · u) (G (s.elim i fun _ ↦ j)) :=
    coord u ▸ shear_coord_frame_relation hij G s
  have hActive (a : I) (ha : a ∈ A) :
      ∃ (Δ' : Type) (complementVar : DigitSampleSpace → Δ'), Indep (E' a) complementVar ∧
        IsDeterminedBy (commonRefinement (U · u) (zeroedCoordWithAux U Z' u)) (commonRefinement (E' a) complementVar) ∧
        IsDeterminedBy (commonRefinement (E' a) complementVar) (commonRefinement (U · u) (zeroedCoordWithAux U Z' u)) := by
    let v : B := ⟨a, mem_insert_of_mem ha⟩
    rcases coord_zeroedRest_factors_iff U Z' v with ⟨g1, g2⟩
    unfold E' shearResidueTuple
    erw [update_of_ne $ ne_of_mem_of_not_mem ha hAuxiliaryWitnessSpec, coord v]
    exact ⟨_, _, indep_coord_zeroedRest hUZ v, residue_comparison_bound f1 g2,
      residue_comparison_bound g1 f2⟩
  let err : ℝ := 10 ^ 3 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * f)
  have h1 := cmp E E' hE hE' (by simpa [ne_comm] using hclose) N .infty 0 (by simp; positivity)
  erw [update_eq_self, update_eq_self] at h1
  grw [Nat.le_succ #N] at h1
  have h2 :
      radialNorm (primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N)
        (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E' i j)) (optionIntToProjectivePoint p s)
          (t • kernelPartitionFiltration W (commonRefinement (U · u) (zeroedCoordWithAux U Z' u))))) ^ 2 - err ≤
        radialNorm (primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N)
          (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) (optionIntToProjectivePoint p s)
            (t • kernelPartitionFiltration W Z))) ^ 2 := by
    dsimp [err]
    rw [sub_le_iff_le_add,
      partitionFiltration_eq_of_mutual_factor (residue_comparison_bound f1 hf) $ residue_comparison_bound hg f2]
    have hR' : H R ≤ T ^ 2 := by
      simp [M, hR.H, sq]
      grw [hB, hcard, hn]
    apply le_trans $ cmp E' E hE' hE hclose ..
    · rw [card_insert_of_notMem hs, ← radialNorm_sq_lift_insert_indep_pair hs _
        integerNodeProjectiveConv.1 hR hind.symm hr _ (determined_by_pair_right _ _) t]
      · grw [hR', ht]
        linarith
      rintro (_|_) hv
      · contradiction
      apply fixed_by_stabilizer_mono _ $ digit_box_stabilizer_fixed S hb $ uniform_sheared_coords hij hE _
      simp [IsDeterminedBy, funext_iff]
      grind [shear_coord_congr_pointwise]
    have := Nonempty.map Z inferInstance
    rw [← log_le_iff_le_exp $ by positivity] at hΘ
    rw [radial_norm_smul, mul_comm 2, mul_assoc]
    gcongr
    · exact dist_nonneg
    apply le_of_sq_le_sq _ $ by positivity
    rw [norm_sq_partitionFiltration $ hr.1.commonRefinement hR.1, hr.H, integerNodeProjectiveConv.H]
    nlinarith

  have hint' m μ (_ : μ ∈ openDigitInterval p) := hint m μ
  have hd m μ (_ : μ ∈ openDigitInterval p) :
      b i m μ = b j m μ ∨ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ :=
    or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2
  have hex := shear_family_fourier_insert_pairing_ge S i j b N hW hij hb hint' hd hInftyNotMemN hk E' hE' hs hF (indep_coord_zeroedRest hUZ u) A hAuxiliaryWitnessSpec hjNotMemActive hActive t r
  have hnum := const_profile_pairing_sum_lower_bound hW hT hn (hb i) (hb j) (fun m μ ↦ profile_le_max_bound i m μ) (hsupp i) hint N hk profile_gap_bounds t ht
  simp only [FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at hex ⊢
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 2 ≤ (4 : ℕ) by decide)) (sq_nonneg exclSet)
  have h5 : exclSet ^ 2 * T ^ 4 ≤ exclSet ^ 2 * T ^ 4 * (1 + (N.card : ℝ) ^ 2 * f) := by
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))
  have hExcessErrorZero : 2 * err + 100 * exclSet ^ 2 * T ^ 2 ≤
      projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card := by
    unfold projectiveFanoErrorTerm
    change 2 * err + _ ≤ 10 ^ 4 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * f)
    dsimp only [err]
    nlinarith only [h4, h5, show 0 ≤ exclSet ^ 2 * T ^ 4 by positivity]
  dsimp only [err] at h2 hExcessErrorZero
  unfold localPairingTarget
  nlinarith only [h1, h2, hnum, hex, hErr, hExcessErrorZero]

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ReindexShearPair

def reindexCoordinates {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem uniform_family_comp_equiv {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → DigitSampleSpace → Γ}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) : IsLocallyUniform fun ω α ↦ E (f α) ω := by
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.piCongrLeft (fun _ ↦ Γ) f).symm

theorem shear_coord_eq_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (c : ZMod m)
    k ω :
    shearResidueTuple E i j c k ω = Function.update (fun α ↦ E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i <;> simp_all [shearResidueTuple]

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem shear_family_comp_reindex (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (E : I → DigitSampleSpace → ZMod (p ^ n))
    (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    shearedDigitFiltration S n (fun α ↦ b (reindexCoordinates hij α)) (fun α ↦ E (reindexCoordinates hij α)) none (some (.inr ())) =
      shearedDigitFiltration S n b E i j := by
  funext s
  unfold shearedDigitFiltration
  rw [← Cone.multi_filtration_reindex_equiv S (reindexCoordinates hij) hb (by
    have h := WeightedDigitAssembly.uniform_of_fiberwise_coordinate_update hE hij 1 (s : ZMod (p ^ n))
    aesop)]
  congr 1
  funext ω α
  rw [shear_coord_eq_update, shear_coord_eq_update]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [reindexCoordinates]
  · simp [reindexCoordinates, hx1]
  · simp [reindexCoordinates, Ne.symm hij]

theorem gap_support_lower_bound_min_one {exclSet : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 exclSet ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  grind

end ReindexShearPair

/-- Proves norm and approximation estimates for the Fourier kernel of a sheared multi-coordinate digit filtration. -/
theorem shear_family_fourier_norm_bounds (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    let x := shearedDigitFiltration S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b i) (b j) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    ∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T := by
  have h := sheared_family_fourierKernel_estimate S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 exclSet) (hi := exclSet) ()
    (fun α ↦ b (ReindexShearPair.reindexCoordinates hij α)) N hW hT hn (by
    rw [Fintype.card_congr (ReindexShearPair.reindexCoordinates hij)]; simp_all) (fun α ↦ hb _) (fun α ↦ profile_le_max_bound _) (fun α ↦ hsupp _)
    hint hInftyNotMemN hk (ReindexShearPair.gap_support_lower_bound_min_one b hsupp profile_gap_bounds) (lt_min one_pos hTermLowerNonneg) (min_le_right _ _) le_rfl
    (fun α ↦ E (ReindexShearPair.reindexCoordinates hij α)) (ReindexShearPair.uniform_family_comp_equiv _ hE)
  have hnorm : sumConeSelfPairing p n (fun α ↦ b (ReindexShearPair.reindexCoordinates hij α)) = sumConeSelfPairing p n b := Fintype.sum_equiv (ReindexShearPair.reindexCoordinates hij) _ _ fun _ ↦ rfl
  rw [ReindexShearPair.shear_family_comp_reindex S b hij hb E hE, hnorm] at h
  bound

/-- Bounds the distance between the Fourier kernel at infinity of a sheared family and the scaled swapped filtration. -/
theorem dist_fourier_infty_swap_le (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    dist (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.assembleDigitBox S n b fun ω α ↦ E (Equiv.swap i j α) ω) ≤ 2 * exclSet * T := by
  let d := Cone.uniformDigitTransfer N.card (b i) (b j)
  let b' := Function.update (Function.update b i (b i - d)) j (b j + d)
  let E' := fun ω α ↦ E (Equiv.swap i j α) ω
  have hac m μ (_ : μ ∈ DigitFiltrationSynthesis.openDigitInterval p) := hint m μ
  have hd m μ (_ : μ ∈ DigitFiltrationSynthesis.openDigitInterval p) :
      b i m μ = b j m μ ∨ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ :=
    or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2
  have hkern := Cone.InftyFourierShear.fourier_kernel_shear_at_infty S hW hb hij hac hk hd
    (fun v hv h ↦ hInftyNotMemN (h ▸ hv)) hE (DigitProbability.indep_const_of_local hE.1)
    (y := fun _ ↦ 0) (fun _ _ ↦ ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  rw [ProjectiveDigit.fiber_zero_family, box_zero_right] at hkern
  rw [ProjectiveDigit.fiber_congr_on_finset N OnePoint.infty (z' := _) ?_, hkern,
    dist_scale_cone_points, NNReal.coe_natCast]
  · have key := Cone.dist_sq_digit_box_eq_sum S
      (rebalanced_profile_family_is_bounded hW hb hij hk hsupp hac hd) hb
      (Cone.InftyFourierShear.uniform_comp_swap hE i j)
    have h := rebalanced_profile_family_l2_le hW hT hn hb hij hk le_rfl hac
      (ReindexShearPair.gap_support_lower_bound_min_one b hsupp profile_gap_bounds)
      (lt_min one_pos hTermLowerNonneg) (min_le_right _ _)
    change (N.card : ℝ) * √(∑ α, Cone.submoduleDimensionGap p n (b' α) (b α)) ≤ _ at h
    change (N.card : ℝ) * dist (Cone.assembleDigitBox S n b' E') (Cone.assembleDigitBox S n b E') ≤ _
    rw [← key, Real.sqrt_sq dist_nonneg] at h
    exact h
  · intro v hv
    cases v using OnePoint.rec with
    | infty => exact (hInftyNotMemN hv).elim
    | coe w =>
      rw [box_zero_right]
      change shearedDigitFiltration S n b E i j (w.val : ℤ) = _
      unfold shearedDigitFiltration
      congr 1
      funext ω α
      rw [ReindexShearPair.shear_coord_eq_update, Int.cast_natCast]
      rfl

end ShuktaAnalysis.Field
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing.InftyFiberHelpers
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Relates the radial norm of the prime-fiber Fourier kernel to the projective convolution in the algebraic closure. -/
theorem radialNorm_fourier_eq_projectiveConv (w : ShuktaAnalyticData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radialNorm (realPlaceFourierKernel (P : ℕ) C Z r) = radialNorm (projectiveConv (P : ℕ) (C.map (primePointEmbedding (P : ℕ)))
      (fun s ↦ (w.core P).levelSliceRel (Z (Function.invFun (primePointEmbedding (P : ℕ)) s))) (primePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).core_map_preserves_pairing_norm (realPlaceFourierKernel (P : ℕ) C Z r) 0).2]
  unfold realPlaceFourierKernel Core.levelSliceRel
  rw [projective_conv_map_hom]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing.InftyFiberHelpers

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

private theorem prod_index_card_le_of_hyp {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {ι : Type} [Fintype ι] {w : ShuktaAnalyticData L} {T : ℝ}
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ T) :
    (Fintype.card (ι × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L),
    IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b, mul_comm]
  exact_mod_cast hcard

private theorem digitBox_norm_le {p n : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]
    {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → ι → ZMod (p ^ n)}
    (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hF : IsLocallyUniform F)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hcard : (Fintype.card ι : ℝ) ≤ T)
    (hn : n * Real.log p ≤ T) (hbound : ∀ i μ, (b i 0 μ : ℝ) ≤ M) :
    radialNorm (Cone.assembleDigitBox S n b F) ≤ M * T := by
  have h := Cone.radial_norm_digit_box_le S hb
    (fun i μ _ ↦ (Real.le_toNNReal_iff_coe_le hM).2 (hbound i μ)) hF
  rw [Real.coe_toNNReal _ hM] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left hT).2 ?_) hM)
  rw [mul_assoc, pow_two]
  exact mul_le_mul hcard hn (by positivity) hT

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntNodeLift

/-- Constructs integral node matrix data from integer node parameters and an existing projective node family. -/
def mkIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v ↦ (cN v).natAbs + 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := GaloisShearLifts.int_node_matrix_entry_bound (L := L) (cN v) i l
    rw [hx, GaloisShearLifts.house_int_cast_natAbs]
    have h1 := hxc.trans
      (Finset.single_le_sum (f := fun v ↦ (cN v).natAbs + 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end IntNodeLift

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical in
/-- Lower-bounds the global squared-norm gap after inserting a node at the projective point of `s` over one good prime. -/
theorem prime_fiber_node_insert_norm_sq_ge (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {P : Nat.Primes} (hSelectedWitnessCondition : P ∈ ω.S) (hinj : Function.Injective fun v ↦ (cN v : ZMod (P : ℕ)))
    (E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hRotatedCoordsUnif : IsLocallyUniform fun o α ↦ E' α o)
    (hSelectedPrimeReducedNodeDistLe : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (s : Option ℤ) (hs : ∀ v, ((cN v : ZMod P) : OnePoint (ZMod P)) ≠ optionIntToProjectivePoint P s)
    (A : Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (hAuxiliaryWitnessSpec : (none, indexedStep) ∉ A) (hPivotPairNotMem : (some (.inr j), indexedStep) ∉ A)
    (idxType : Θ → ZMod ((P : ℕ) ^ n)) (K : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (hL : uniformEventProb (fun o ↦ optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) s o ≠ idxType (Z o)) ≤ tauCap)
    (hActiveCoordsProbLe : ∀ α ∈ A, uniformEventProb (fun o ↦ E' α o ≠ K α (Z o)) ≤ tauCap) {G : ℝ}
    (hG : localPairingTarget P n b (none, indexedStep) (some (.inr j), indexedStep) A t.toNNReal = G)
    (E₁ : w.IntegralNumberFieldNodeFamily (k + 1)) (hExtMatInit : ∀ v : Fin k, E₁.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
    (hExtMatLast : ∀ hP, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices (Fin.last k))
      (toRealCoordinates (primePointEmbedding (K := primeFieldAlgClosure P) P (optionIntToProjectivePoint P s))) = 0)
    (hExtFiltInit : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reducedSubspaceHom P (E₁.z (Fin.last k))) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3)
    (hUniformPointwiseBound : ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin (k + 1) → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E₁.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radialNorm ((E₁.h w.W.mass).evaluationFiber p) ^ 2 + 1) :
    2 * k * G - globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm ((E₁.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  let p : ℕ := P
  have : Fact p.Prime := ⟨P.2⟩
  have h7 := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have hP := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  let S := w.sys P h7
  let i := ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
  let j₁ := (some (Sum.inr j : σ₀ ⊕ σ₁), indexedStep)
  have hk := hI.hk
  have hT := hI.hT
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hM := hI.hundred_le_max_bound
  have hTermLowerNonneg : 0 ≤ exclSet := by linarith
  have hTargetNonzero : 0 ≤ T := by linarith
  have hProjectionConeOrCardBound := prod_index_card_le_of_hyp (w := w) hI.hcard
  have hProfileSuppPrime (α m μ) (h : b α m μ ≠ 0) := (hI.hsupp α m μ h).imp_right
    (fun hμ ↦ hμ.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))
  have he₀ := dist_nonneg.trans (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩)
  let a := optionIntToProjectivePoint p s
  set ConstraintSlot : Finset (OnePoint (ZMod p)) :=
    Finset.univ.image fun v ↦ ((cN v : ZMod p) : OnePoint (ZMod p)) with hConstructionEq
  have hIndexedClassesInjective : Function.Injective fun v ↦ ((cN v : ZMod p) : OnePoint (ZMod p)) :=
    fun a a' h ↦ hinj (OnePoint.coe_injective h)
  have hNcard : ConstraintSlot.card = k := by
    rw [hConstructionEq, Finset.card_image_of_injective _ hIndexedClassesInjective]
    simp
  have hInftyNotMemN : (OnePoint.infty : OnePoint (ZMod p)) ∉ ConstraintSlot := by simp [hConstructionEq]
  have hInsertedNotMem : a ∉ ConstraintSlot := by
    rw [hConstructionEq, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact hs v h
  have ht₀ : 0 ≤ t := by linarith
  have hW := w.explicit_digit_interval_criteria
  have hT₁ : 1 ≤ T := by linarith
  have hn := hI.hn P hSelectedWitnessCondition
  obtain ⟨hcong, -, -, -⟩ := shear_family_fourier_norm_bounds S b ConstraintSlot (i := i)
    (j := j₁) hW hT₁ hn
    (by simp [i, j₁]) hProjectionConeOrCardBound hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (hNcard ▸ hk)
    (hNcard ▸ hI.profile_gap_bounds) (by linarith only [hI.hundred_le_max_bound]) E' hRotatedCoordsUnif
  set x := shearedDigitFiltration S n b E' i
    j₁ with hScalarArgumentDef
  have hFiberInsertAtInfty := prime_fiber_shear_insert_pairing_ge S b ConstraintSlot (i := i)
    (j := j₁) hW hT₁ hn (by simp [i, j₁]) hProjectionConeOrCardBound
    hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (hNcard ▸ hk) (hNcard ▸ hI.profile_gap_bounds)
    (hI.hτ.trans hI.tau_le_tau_cap) hI.tau_cap_small E' hRotatedCoordsUnif s hInsertedNotMem Z integerNodeProjectiveConv hΘ A hAuxiliaryWitnessSpec hPivotPairNotMem
    idxType K hL hActiveCoordsProbLe t.toNNReal (by rwa [Real.coe_toNNReal _ ht₀]) OnePoint.infty
  rw [hNcard, hG] at hFiberInsertAtInfty
  let f := extendFamilyToOnePoint (p := p) x
  have hShearPointNormLe (v) : radialNorm (f v) ≤ exclSet * T := by
    cases v using OnePoint.rec with
    | infty => simp [f, extendFamilyToOnePoint, radialNorm] <;> positivity
    | coe v =>
      exact digitBox_norm_le S hI.hb (uniform_sheared_coords (i := i) (j := j₁) (by simp [i, j₁]) hRotatedCoordsUnif _)
        hTargetNonzero hTermLowerNonneg hProjectionConeOrCardBound hn (fun i μ ↦ hI.profile_le_max_bound i 0 μ)
  let ρ : OnePoint (ZMod p) ↪ OnePoint (primeFieldAlgClosure P) := primePointEmbedding p
  let nd : Fin k → OnePoint (primeFieldAlgClosure P) := fun v ↦ ρ ((cN v : ZMod p) : OnePoint (ZMod p))
  let extNodes : Fin (k + 1) → OnePoint (primeFieldAlgClosure P) := Fin.snoc nd (ρ a)
  have hnd : Function.Injective nd := ρ.injective.comp hIndexedClassesInjective
  have hExtNodesInj := Fin.snoc_injective_of_injective hnd (show ρ a ∉ Set.range nd from
    fun ⟨v, hv⟩ ↦ hs v (ρ.injective hv))
  have hN : Finset.univ.image nd = ConstraintSlot.map ρ := by
    rw [hConstructionEq, Finset.map_eq_image, Finset.image_image]
    rfl
  have hExtNodeImageEq : Finset.univ.image extNodes = (insert (a) ConstraintSlot).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', extNodes,
      Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  have hIntMatKernel : ∀ c : ℤ, mappedFirstRowForm (w.ι P hP) (upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L))
      (toRealCoordinates (ρ ((c : ZMod p) : OnePoint (ZMod p)))) = 0 := by
    intro c
    simp [ρ, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix]
  let baseIntData := IntNodeLift.mkIntegralNodeData w cN D hI.hg hI.hfin (by omega)
  have hExtNodeKernel : ∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (toRealCoordinates (extNodes v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp only [extNodes, Fin.snoc_last]; exact hExtMatLast hP
    | cast v => rw [hExtMatInit v]; simp only [extNodes, Fin.snoc_castSucc]; exact hIntMatKernel (cN v)
  let C (N : Finset (OnePoint (primeFieldAlgClosure P))) (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F) :=
    projectiveConv p N z (ρ OnePoint.infty)
  let ker N (g : OnePoint (ZMod p) → (w.core P).W'.M.F) := realPlaceFourierKernel p N g OnePoint.infty
  let baseReducedNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := Function.extend nd (fun v ↦ w.reducedSubspaceHom P (D.z v)) 0
  have hDivisorNodeValues : ∀ v, baseReducedNodes (nd v) = w.reducedSubspaceHom P (baseIntData.z v) := fun v ↦ hnd.extend_apply _ _ _
  let extReducedNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := Function.extend extNodes (fun v ↦ w.reducedSubspaceHom P (E₁.z v)) 0
  have hContextFixedOnRight : ∀ v, extReducedNodes (extNodes v) = w.reducedSubspaceHom P (E₁.z v) := fun v ↦ hExtNodesInj.extend_apply _ _ _
  have hBaseGlobalNormSqLe :=
    (projectiveConv_norm_sq_prime_comparison w ω hI.hω baseIntData).1 P hP nd hnd (fun v ↦ hIntMatKernel (cN v))
      baseReducedNodes hDivisorNodeValues (ρ OnePoint.infty) (0, 1) (by simp)
  have hExtConvUpper := hUniformPointwiseBound hP extNodes hExtNodesInj hExtNodeKernel extReducedNodes hContextFixedOnRight (ρ OnePoint.infty) (0, 1) (by simp)
  let F₁ := t.toNNReal • kernelPartitionFiltration (w.core P).W' Z
  let digitMonomialProduct : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun r ↦ (w.core P).levelSliceRel (extendFamilyToOnePoint x (Function.invFun ρ r))
  let f' := Function.update f a F₁
  let extCoreNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun r ↦
    (w.core P).levelSliceRel (Function.update (extendFamilyToOnePoint x) (a) F₁ (Function.invFun ρ r))
  have hCoreNodeValue : ∀ v, digitMonomialProduct (nd v) = (w.core P).levelSliceRel (x (cN v)) := by
    intro v
    simp only [digitMonomialProduct, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).levelSliceRel (x (((cN v : ZMod p).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hNodewiseApproximationBound : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (digitMonomialProduct (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).levelSliceRel (x (cN v)) = w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E' i
        j₁ (cN v : ZMod (p ^ n))) := by
      rw [ShuktaAnalyticData.multidigit_assembly_eq_core_image w.toRationalShuktaData P h7]
      rfl
    rw [hCoreNodeValue, e]
    exact hSelectedPrimeReducedNodeDistLe v
  have hExtCoreNodeInit : ∀ v, extCoreNodes (extNodes v.castSucc) = digitMonomialProduct (nd v) := by
    intro v
    simp only [extCoreNodes, digitMonomialProduct, extNodes, Fin.snoc_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (hs v)]
  have hF₁ : (w.core P).levelSliceRel F₁ = t.toNNReal • kernelPartitionFiltration (w.A.res P) Z := by
    dsimp only [F₁]
    rw [ Core.core_map_smul, Core.core_map_partitionFiltration _ integerNodeProjectiveConv.1]
  have hBaseDist : dist (C (Finset.univ.image nd) baseReducedNodes) (C (Finset.univ.image nd) digitMonomialProduct) ≤ k * e₁ := by
    dsimp [C]
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h ↦ hnd h]
    calc ∑ v, dist (baseReducedNodes (nd v)) (digitMonomialProduct (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ ↦ by rw [hDivisorNodeValues]; exact hNodewiseApproximationBound v
      _ = k * e₁ := by simp
  have hExtDist : dist (C (Finset.univ.image extNodes) extReducedNodes) (C (Finset.univ.image extNodes) extCoreNodes) ≤ k * e₁ + 3 := by
    dsimp [C]
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h ↦ hExtNodesInj h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (extReducedNodes (extNodes v.castSucc)) (extCoreNodes (extNodes v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ ↦ by rw [hContextFixedOnRight, hExtCoreNodeInit, hExtFiltInit]; exact hNodewiseApproximationBound v
        _ = k * e₁ := by simp
    · rw [hContextFixedOnRight]
      simp only [extCoreNodes, extNodes, Fin.snoc_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have hBaseFourierNormEq : radialNorm (ker ConstraintSlot f) =
      radialNorm (C (Finset.univ.image nd) digitMonomialProduct) := by
    rw [hN]
    exact InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P ConstraintSlot f _
  have hExtFourierNormEq : radialNorm (ker (insert a ConstraintSlot) f') =
      radialNorm (C (Finset.univ.image extNodes) extCoreNodes) := by
    rw [hExtNodeImageEq]
    exact InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P _ f' _
  have hFirstEntropyBound : H Z ≤ 2 * T := by
    have := Nonempty.map Z inferInstance
    rw [integerNodeProjectiveConv.H]
    exact (Real.log_le_iff_le_exp (by positivity)).2 hΘ
  have hCorePartNormLe : radialNorm F₁ ≤ t * T := by
    dsimp only [F₁]
    rw [radial_norm_smul, Real.coe_toNNReal _ ht₀]
    refine mul_le_mul_of_nonneg_left ?_ ht₀
    rw [← Real.sqrt_sq (radial_norm_nonneg _), Real.sqrt_le_left hTargetNonzero]
    rw [norm_sq_partitionFiltration integerNodeProjectiveConv.1]
    nlinarith only [hT, hFirstEntropyBound]
  have hBaseFourierNormLe : radialNorm (ker ConstraintSlot f) ≤ k * (exclSet * T) := by
    refine (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ ↦ hShearPointNormLe u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hExtFourierNormLe : radialNorm (realPlaceFourierKernel p (insert (a) ConstraintSlot)
      (Function.update (extendFamilyToOnePoint x) (a) F₁) OnePoint.infty) ≤ k * (exclSet * T) + t * T := by
    refine (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hInsertedNotMem, Function.update_self, add_comm]
    refine add_le_add ?_ hCorePartNormLe
    refine (Finset.sum_le_card_nsmul ConstraintSlot _ (exclSet * T) fun u hu ↦ ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hInsertedNotMem hu)]; exact hShearPointNormLe u
    · rw [hNcard, nsmul_eq_mul]
  change radialNorm (ker ConstraintSlot f) ^ 2 + _ - _ ≤ radialNorm (ker (insert a ConstraintSlot) f') ^ 2 at hFiberInsertAtInfty
  rw [hBaseFourierNormEq] at hFiberInsertAtInfty hBaseFourierNormLe
  rw [hExtFourierNormEq] at hFiberInsertAtInfty hExtFourierNormLe
  let A := radialNorm (C (Finset.univ.image extNodes) extReducedNodes)
  let A' := radialNorm (C (Finset.univ.image extNodes) extCoreNodes)
  let B₀ := radialNorm (C (Finset.univ.image nd) baseReducedNodes)
  let B' := radialNorm (C (Finset.univ.image nd) digitMonomialProduct)
  change A' ≤ _ at hExtFourierNormLe
  change B' ≤ _ at hBaseFourierNormLe
  have hK : (1 : ℝ) ≤ k := by linarith only [hIndexPos]
  let q := (k : ℝ) * (exclSet * T)
  let δ := (k : ℝ) * (e₁ + 3)
  have hq : 0 ≤ q := by positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ' : (k : ℝ) * e₁ + 3 ≤ δ := by dsimp [δ]; linarith only [hK]
  have hA : A' - δ ≤ A := by
    have h := IsGridStep.radial_norm_le_add_dist (C (Finset.univ.image extNodes) extCoreNodes) (C (Finset.univ.image extNodes) extReducedNodes)
    rw [dist_comm] at h
    change A' ≤ A + _ at h
    linarith only [h, hExtDist, hδ']
  have hB : B₀ ≤ B' + δ := by
    have h := IsGridStep.radial_norm_le_add_dist (C (Finset.univ.image nd) baseReducedNodes) (C (Finset.univ.image nd) digitMonomialProduct)
    change B₀ ≤ B' + _ at h
    linarith only [h, hBaseDist, hδ']
  have hA' : A' ≤ 2 * q := by
    have h := mul_le_mul_of_nonneg_right ht hTargetNonzero
    dsimp [q]
    nlinarith only [hA, hExtFourierNormLe, h, mul_le_mul_of_nonneg_right hK (mul_nonneg hTermLowerNonneg hTargetNonzero)]
  have hExtNormSqLower := PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (radial_norm_nonneg _) (radial_norm_nonneg _) hδ hA hA'
  have hBaseNormSqUpper := PrimeNodeReduction.sq_le_sq_add_two_mul_of_le_add (radial_norm_nonneg _) hB hBaseFourierNormLe hδ
  have hδq : δ ≤ 2 * q := by
    dsimp only [q, δ]
    rw [mul_left_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    have h := le_mul_of_one_le_right hTermLowerNonneg (show 1 ≤ T by linarith)
    linarith only [h, hM, hI.he₁]
  change B' ^ 2 + _ - _ ≤ A' ^ 2 at hFiberInsertAtInfty
  change radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ≤ B₀ ^ 2 at hBaseGlobalNormSqLe
  change A' ^ 2 - 2 * (2 * q) * δ ≤ A ^ 2 at hExtNormSqLower
  change B₀ ^ 2 ≤ B' ^ 2 + 2 * q * δ + δ ^ 2 at hBaseNormSqUpper
  change A ^ 2 ≤ _ at hExtConvUpper
  have hδsq : δ ^ 2 ≤ 2 * q * δ := by nlinarith only [mul_le_mul_of_nonneg_right hδq hδ]
  have hδQ : 0 ≤ q * δ := mul_nonneg hq hδ
  unfold globalProjectiveErrorTerm
  have hE : 0 ≤ 10 * exclSet ^ 2 * T := by positivity
  dsimp only [q, δ] at *
  nlinarith only [hExtConvUpper, hBaseGlobalNormSqLe, hExtNormSqLower, hBaseNormSqUpper, hFiberInsertAtInfty, hδsq, hδQ, hE]



end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Unimodular 2x2 matrix over the ring of integers whose first-row kernel is the point at infinity. -/
def inftyNodeMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toF_inftyNodeMatrix_eq : (toF (inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = projectiveChartMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, inftyNodeMatrix, projectiveChartMatrix]

/-- Constructs a finitely generated filtration approximating a scaled partition filtration with explicit height and norm bounds. -/
theorem exists_approx_partition_with_norm_bound (w : ShuktaAnalyticData L) {T exclSet t : ℝ} (hT : 100 ≤ T) (hundred_le_max_bound : 100 ≤ exclSet) (data_const_le_T : w.fieldConstant ≤ T)
    (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ w.numberFieldFiltrationDegree y ≤ exclSet ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3) ∧
      radialNorm y ^ 2 ≤ 10 * exclSet ^ 2 * T := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  have ht₀ : 0 < t := by linarith
  have hM₀ : 0 < exclSet := by linarith
  have hH : H Z ≤ 2 * T := by
    have := Nonempty.map Z inferInstance
    rw [integerNodeProjectiveConv.H]
    exact (Real.log_le_iff_le_exp (by positivity)).2 hΘ
  have hMX : 20 * (1 + T + exclSet) + 1 ≤ exclSet * T := by
    nlinarith only [hT, hundred_le_max_bound, mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hundred_le_max_bound)]
  have hlog : Real.log (T * t) ≤ T + exclSet := by
    rw [Real.log_mul hT₀.ne' ht₀.ne']
    linarith only [Real.log_le_sub_one_of_pos hT₀, Real.log_le_sub_one_of_pos ht₀, ht]
  have hRank : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (filtrationRankCutoff exclSet T : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ exclSet * 20 * T * (1 + T + exclSet) := by
      have h2 : 1 ≤ T * t := one_le_mul_of_one_le_of_one_le hT₁ hAlmostEverywhereCondition
      have h3 := Real.log_nonneg h2
      calc
        _ ≤ exclSet * 20 * T * (1 + Real.log (T * t)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith only [h1, mul_le_mul_of_nonneg_left hMX (mul_nonneg hM₀.le hT₀.le), hT, hundred_le_max_bound]
  obtain ⟨y, hf, hi, hD, hd, -, hP⟩ := exists_finitely_gen_approx_partition w integerNodeProjectiveConv.1 hT₁
    (by nlinarith only [hH, hT]) hAlmostEverywhereCondition hRank
  refine ⟨y, hf, hi, ?_, hd, hP, ?_⟩
  · have h1 : t * T + t + 1 ≤ exclSet * (exclSet * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right ht hT₀.le, ht, mul_le_mul_of_nonneg_left hMX hM₀.le,
        hundred_le_max_bound, hT]
    nlinarith only [hD, mul_le_mul_of_nonneg_right data_const_le_T (show 0 ≤ t * T + t + 1 by positivity),
      mul_le_mul_of_nonneg_left h1 hT₀.le]
  · let x := kernelPartitionFiltration w.W Z
    have hx : radialNorm x ≤ √(2 * T) := by
      rw [← Real.sqrt_sq (radial_norm_nonneg x), norm_sq_partitionFiltration integerNodeProjectiveConv.1]
      exact Real.sqrt_le_sqrt hH
    have hy := IsGridStep.radial_norm_le_add_dist y (t.toNNReal • x)
    rw [radial_norm_smul, Real.coe_toNNReal _ ht₀.le] at hy
    have h1 : 1 ≤ √(2 * T) := Real.le_sqrt_of_sq_le (by linarith)
    have hy' : radialNorm y ≤ 2 * exclSet * √(2 * T) := by
      change dist y (t.toNNReal • x) ≤ 3 at hd
      nlinarith only [hy, hd, mul_le_mul_of_nonneg_left hx ht₀.le,
        mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (2 * T)), mul_le_mul_of_nonneg_left h1 hM₀.le, hundred_le_max_bound]
    calc
      _ ≤ (2 * exclSet * √(2 * T)) ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) hy' 2
      _ = 8 * exclSet ^ 2 * T := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by nlinarith only [show 0 ≤ exclSet ^ 2 * T by positivity]

open Classical in
/-- Active index set pairing active base indices with all Galois embeddings and the pivot with off-step embeddings. -/
def inftyActiveIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ indexedStep)).image fun τ'' ↦ (some (.inr j), τ'')

open Classical in
/-- Identifies the prime-fiber profile functional on the infinity active index set with the global pairing functional. -/
theorem profile_functional_eq_infty_active (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (hle : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    localPairingTarget p n b (none, indexedStep) (some (.inr j), indexedStep) (inftyActiveIndexSet A₀ j indexedStep) t.toNNReal = galoisPairingTarget n b j indexedStep A₀ t := by
  rw [← FinitePointPairing.localPairingTarget_finite_eq_galois hW b j indexedStep hb hs heq hle A₀ ht]
  unfold localPairingTarget inftyActiveIndexSet FinitePointPairing.finitePointIndexSet
  rw [Finset.sum_union, Finset.sum_union,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  · have hsums : (∑ a ∈ Finset.univ.filter (· ≠ indexedStep), Cone.totalValuation p n (b (some (.inr j), a))) =
        ∑ a ∈ Finset.univ.filter (· ≠ indexedStep), Cone.totalValuation p n (b (none, a)) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [heq a (Finset.mem_filter.mp ha).2]
    rw [hsums]
  all_goals
    rw [Finset.disjoint_left]
    grind

namespace InftyFiberHelpers

open Classical in
theorem mem_inftyActiveIndexSet_cases {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ inftyActiveIndexSet A₀ j indexedStep) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ indexedStep) := by
  unfold inftyActiveIndexSet at h
  aesop

end InftyFiberHelpers

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

/-- Bounds the logarithmic house of a Galois-conjugated algebraic integer minus an integer node. -/
theorem log_one_add_house_smul_sub_le {T : ℝ} (indexedStep : L ≃ₐ[ℚ] L) (u : 𝓞 L) (c : ℤ) (hu : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    (hc : Real.log (1 + |(c : ℝ)|) ≤ T ^ 2) :
    Real.log (1 + NumberField.house (((indexedStep • u - ((c : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
  let v := ((indexedStep • u : 𝓞 L) : L)
  have hv : (((indexedStep • u - ((c : ℤ) : 𝓞 L) : 𝓞 L)) : L) = v - (c : L) := by
    simp only [v, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast]
  rw [hv]
  have h := IntegralFrameHeightBounds.house_sub_le_add_house v (c : L)
  rw [show NumberField.house v = NumberField.house (u : L) from FinitePointPairing.house_smul_ringOfIntegers _ _,
    NumberField.house_intCast, Int.cast_abs] at h
  have h0 := NumberField.house_nonneg (u : L)
  have h1 : 1 + NumberField.house (v - (c : L)) ≤ (1 + NumberField.house (u : L)) * (1 + |(c : ℝ)|) := by
    nlinarith only [h, mul_nonneg h0 (abs_nonneg (c : ℝ))]
  have h' := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg (v - (c : L)))) h1
  rw [Real.log_mul (by linarith) (by positivity)] at h'
  linarith only [h', hu, hc]

open Classical FinitePointPairing in
private theorem exists_node_pairing_lower_bound
    (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {t : ℝ} (ht₁ : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ)
    (hZ : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (M : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hM : M.det = 1)
    (ha : ∀ v, D.g v 0 0 * toF M 0 1 ≠ D.g v 0 1 * toF M 0 0)
    {A G : ℝ} (hA : 0 ≤ A) (hMA : ∀ i l, NumberField.house ((M i l : 𝓞 L) : L) ≤ A + 1)
    (hlog : Real.log (1 + A) ≤ T ^ 2)
    (hgap : 1 ≤ R → 0 ≤ B → (Fintype.card w.D : ℝ) ≤ T →
      ∀ E : w.IntegralNumberFieldNodeFamily (k + 1),
        (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) →
        E.integralNodeMatrices (Fin.last k) = M →
        (∀ v : Fin k, E.z v.castSucc = D.z v) →
        (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P (E.z (Fin.last k)))
          (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3) →
        2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 →
        0 ≤ e₁ ∧ 2 * k * G - globalProjectiveErrorTerm exclSet T tauCap e₁
          (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          radialNorm ((E.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * G - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (toF M) y (filtrationRankCutoff exclSet T) := by
  have hk := hI.hk
  have hR1 : 1 ≤ R := by nlinarith [hI.cutoff_sq_le_R, sq_nonneg (exclSet * T)]
  have hB0 := (w.number_field_filtration_degree_nonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have hcard : (Fintype.card w.D : ℝ) ≤ T := by
    have h : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans hI.hcard
  obtain ⟨y, hyf, hyI, hyh, hdy, hPlace, hny⟩ := InftyNodePairing.exists_approx_partition_with_norm_bound
    w hI.hT hI.hundred_le_max_bound hI.data_const_le_T ht₁ ht Z hZ hΘ
  have hRank : (filtrationRankCutoff exclSet T : ℝ) ≤ R := by
    unfold filtrationRankCutoff
    linarith [Nat.ceil_lt_add_one (show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity), hI.cutoff_sq_le_R]
  obtain ⟨E, hInit, hLast, hz, hRankInit, hLastZ, hLastRank, hErr⟩ :=
    exists_extended_integral_node_config w cN D hI.hg hI.hfin hI.hT hk hR1 hB0 hI.hR hI.hD hI.log_node_abs_le_sq
      hI.data_const_le_T hcard hI.hΛ M hM ha hA hMA hlog y hyf hyI hRank (by linarith [hI.cutoff_sq_le_R])
  obtain ⟨he₁, hNorm⟩ := hgap hR1 hB0 hcard E hInit hLast hz (fun P hP ↦ by rw [hLastZ]; exact hPlace P hP) hErr
  have hJet := half_norm_sq_increment_sub_le_pairing D E.toDivisorFiltrationData
    (fun v ↦ by rw [E.cast, hInit, hI.hg]) hz hRankInit (p := ((0 : L), (1 : L))) (by simp)
  rw [E.cast, hLast, hLastZ, hLastRank] at hJet
  change (radialNorm ((E.h w.W.mass).evaluationFiber (0, 1)) ^ 2 -
    radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2) / 2 - radialNorm y ^ 2 ≤ _ at hJet
  have hErrNorm : 10 * exclSet ^ 2 * T ≤ globalProjectiveErrorTerm exclSet T tauCap e₁
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    have : 0 ≤ e₁ + 3 := by linarith
    have : 0 ≤ exclSet := by linarith [hI.hundred_le_max_bound]
    have : 0 ≤ T := by linarith [hI.hT]
    have hF : 0 ≤ projectiveFanoErrorTerm exclSet T tauCap
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
      unfold projectiveFanoErrorTerm fanoBound
      positivity
    have hE : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * exclSet * T := by positivity
    unfold globalProjectiveErrorTerm
    linarith only [hF, hE]
  refine ⟨y, hyI, hdy, ?_⟩
  linarith only [hNorm, hJet, hny, hErrNorm, sq_nonneg (radialNorm y)]

open Classical FinitePointPairing in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at a finite algebraic node. -/
theorem exists_finite_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap) (u : 𝓞 L)
    (hu : ∀ v, indexedStep • u ≠ ((cN v : ℤ) : 𝓞 L)) (hTimeScaleRelation : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (indexedStep • u))) y (filtrationRankCutoff exclSet T) := by
  refine exists_node_pairing_lower_bound hI hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ
    (upperUnipotentShearMatrix (indexedStep • u)) (by simp [upperUnipotentShearMatrix, Matrix.det_fin_two])
    (fun v ↦ by simpa [hI.hg, upperUnipotentShearMatrix] using fun e ↦ hu v (FaithfulSMul.algebraMap_injective (𝓞 L) L (by simpa using e)))
    (NumberField.house_nonneg _) (FinitePointPairing.ExtendedNodeLift.house_nodeMatrix_entry_le _)
    (by rwa [FinitePointPairing.house_smul_ringOfIntegers]) ?_
  intro hR1 hB0 hBasisCardLeT E₁ hZeroComparison hlast hz hPlace hDerivedNonnegOrComparison
  have hT := hI.hT
  have hk := hI.hk
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hcol := ω.exceptional_weight_finset_forall (Finset.univ : Finset (Fin k))
    (fun _ ↦ 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ ↦
      small_exceptional_weight_mod_prime_nz w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (log_one_add_house_smul_sub_le indexedStep u (cN v) hTimeScaleRelation (hI.log_node_abs_le_sq v))
  have hAllNodesGoodWeight := ω.exceptional_weight_finset_forall (Finset.univ : Finset (Fin k)) (fun _ ↦ ε) _ fun v _ ↦ hI.node_prime_approx v
  have hDiffExceptWeightLe : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have hFiveHundredLeX : 500 ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
    have hImageOrSizeBound : T ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS, hR1, hB0, hT]
    have hNodeCountLeX : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.prime_weight_normalizer_pos]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have hTermwiseComparison : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [hImageOrSizeBound, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [hBasisCardLeT, hImageOrSizeBound]
      have hB :=
        mul_le_mul hA hTermwiseComparison (by positivity) (by positivity)
      exact mul_le_mul hNodeCountLeX hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have hOutputRelation : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, hOutputRelation, hFiveHundredLeX]
    linarith only [h1, h2, hΛ]
  have hSampleOrCouplingBound : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hDerivedNonnegOrComparison, h0, hDiffExceptWeightLe]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hDerivedNonnegOrComparison, h0, hDiffExceptWeightLe]
  obtain ⟨P, hSelectedWitnessCondition, ⟨⟨hinj, hSelectedPrimeReducedNodeDistLe⟩, hNodeDiffNonzero⟩, hPrimeConvUpper⟩ :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hI.nodes_inj_mod_most_primes hAllNodesGoodWeight) hcol)
      (projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁).2) hSampleOrCouplingBound
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have hPrimeDistErrNonneg := le_trans dist_nonneg (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩ (Finset.mem_univ _) fiberCoords hResidueApproxSpecification)
  let p : ℕ := P
  have : Fact p.Prime := ⟨P.2⟩
  have hP := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  let κ' (γ : σ₀ ⊕ σ₁) := Function.extend Z (V (some γ)) 0
  obtain ⟨s, hs, E', hRotatedCoordsUnif, -, -, hShearedFiltrationEq, hRotatedPivotProb, hOffGalProbLe, hSupportingCondition⟩ :=
    exists_aligned_galois_shear_approx w hP (ω.seven_le_supported_prime P hSelectedWitnessCondition) n j indexedStep b hI.heq hI.hb V fiberCoords
      hResidueApproxSpecification u Z κ (τ' := tauCap / 3) hκ A₀ κ' fun γ hγ o ↦ (Function.FactorsThrough.extend_apply (hA γ hγ) 0 o).symm
  let K (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ :=
    w.readIndexedCoordinate P n (α.2 • α.1.elim (κ θ) (fun γ ↦ κ' γ θ))
  obtain ⟨a, hOneLeSqrtN, hInsertedProbLe⟩ :
      ∃ a : ℤ, (a : ZMod (p ^ 1)) = w.readIndexedCoordinate P 1 (indexedStep • u) ∧
        uniformEventProb (fun o ↦ optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) (some a) o ≠ K (none, indexedStep) (Z o)) ≤ 2 * τ + tauCap / 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨_, ZMod.intCast_zmod_cast _, ?_⟩
      have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
      have heq (o) : ¬(optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) (some (ZMod.cast (w.readIndexedCoordinate P 1 (indexedStep • u)))) o ≠ K (none, indexedStep) (Z o)) :=
        fun h ↦ h (Subsingleton.elim _ _)
      simp only [uniformEventProb, heq, Set.setOf_false, MeasureTheory.measureReal_empty]
      linarith only [hI.hτ, hI.tau_le_tau_cap]
    · refine ⟨s, ?_, hRotatedPivotProb⟩
      rw [← w.cast_prime_power_residue hP hn, ← hs, map_intCast]
  have hι : w.ι P hP (indexedStep • u) = (a : primeFieldAlgClosure P) := by
    rw [w.residue_embedding_eq_level_one, ← w.prime_power_residue_eq_tower_hom hP, ← hOneLeSqrtN,
      ← ZMod.cast_eq_val]
    exact ZMod.cast_intCast (dvd_pow_self p one_ne_zero) _
  have h1 : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ := fun v ↦ by
    rw [hShearedFiltrationEq]; exact hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ _) fiberCoords hResidueApproxSpecification
  have h2 : ∀ v, ((cN v : ZMod P) : OnePoint (ZMod P)) ≠ optionIntToProjectivePoint P (some a) := fun v h ↦ hNodeDiffNonzero v (Finset.mem_univ _) (by
    rw [map_sub, ← hOneLeSqrtN, w.prime_power_residue_intCast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - cN v) p).1 (by push_cast; rw [OnePoint.coe_injective h, sub_self]))
  have h4 : ∀ α ∈ finitePointIndexSet A₀ indexedStep, uniformEventProb (fun o ↦ E' α o ≠ K α (Z o)) ≤ tauCap := by
    rintro ⟨α, g⟩ hα
    simp only [finitePointIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g', hg, rfl, rfl⟩
    · exact (hSupportingCondition γ hγ g).trans hI.tau_le_tau_cap
    · exact (hOffGalProbLe g' hg).trans (by linarith only [h3])
  have h5 := localPairingTarget_finite_eq_galois w.explicit_digit_interval_criteria b j indexedStep hI.hb
      (fun α m μ h ↦ (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))) hI.heq (fun m μ ↦ (hI.hint m μ).1) A₀
      (by linarith only [hAlmostEverywhereCondition] : (0 : ℝ) ≤ t)
  have h6 : ∀ hP, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices (Fin.last k))
      (toRealCoordinates (primePointEmbedding (K := primeFieldAlgClosure P) P (optionIntToProjectivePoint P (some a)))) = 0 := fun hP ↦ by
    simp [hlast, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix, optionIntToProjectivePoint, hι]
  exact ⟨hPrimeDistErrNonneg, FinitePointPairing.prime_fiber_node_insert_norm_sq_ge hI hSelectedWitnessCondition hinj E' hRotatedCoordsUnif h1
    hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ (some a) h2 _ (by simp [finitePointIndexSet]) (by simp [finitePointIndexSet, hjNotMemActive]) _ K
    (hInsertedProbLe.trans (by linarith only [h3])) h4 h5 E₁ hZeroComparison h6 hz (hPlace P hP) hPrimeConvUpper⟩

open Classical InftyNodePairing in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at the infinity node. -/
theorem exists_infty_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠ V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (projectiveChartMatrix (OnePoint.infty : OnePoint L)) y (filtrationRankCutoff exclSet T) := by
  rw [← toF_inftyNodeMatrix_eq]
  refine exists_node_pairing_lower_bound hI hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ inftyNodeMatrix
    (by simp [inftyNodeMatrix, Matrix.det_fin_two]) (fun v ↦ by simp [hI.hg, upperUnipotentShearMatrix, inftyNodeMatrix]) le_rfl
    (fun i l ↦ by fin_cases i <;> fin_cases l <;> simp [inftyNodeMatrix, NumberField.house]) (by simpa using sq_nonneg T) ?_
  intro _ _ _ E₁ hExtMatInit hExtMatLast hExtFiltInit hPlace hDerivedNonnegOrComparison
  obtain ⟨-, hStructureIdentity⟩ := projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁
  have hPointwiseSquaredBound := PrimeWeightDistribution.exceptional_weight_finset_forall ω Finset.univ (fun _ ↦ ε) _ fun v _ ↦ hI.node_prime_approx v
  have hc := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hI.nodes_inj_mod_most_primes hPointwiseSquaredBound) hStructureIdentity
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, hSelectedWitnessCondition, ⟨hNodesModPInj, hSelectedPrimeReducedNodeDistLe⟩, hPrimeConvUpper⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.nodes_inj_mod_most_primes
      unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at h
      exact (Finset.sum_nonneg fun P _ ↦ ω.nonneg P).trans h
    nlinarith)
  have hPrimeInCoordinateSupport := hI.hω hSelectedWitnessCondition
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  let f (γ : σ₀ ⊕ σ₁) := Function.extend Z (V (some γ)) 0
  let K : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ ↦
    if α.1 = some (.inr j) then w.readIndexedCoordinate P n (α.2 • κ θ) else α.1.elim 0 fun γ ↦ w.readIndexedCoordinate P n (α.2 • f γ θ)
  have hPivotGalProbLe (τ'') : uniformEventProb (fun o ↦ fiberCoords (some (.inr j), τ'') o ≠ w.readIndexedCoordinate P n (τ'' • κ (Z o))) ≤ tauCap :=
    (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hResidueApproxSpecification.2 _ τ'') hκ
      (fun o h₁ h₂ h ↦ h (by rw [of_not_not h₁, of_not_not h₂]))).trans (by linarith only [h3, hI.hτ])
  have hActiveCoordsProbLe : ∀ α ∈ inftyActiveIndexSet A₀ j indexedStep, uniformEventProb (fun o ↦ fiberCoords α o ≠ K α (Z o)) ≤ tauCap := by
    rintro ⟨a, τ''⟩ hα
    rcases InftyFiberHelpers.mem_inftyActiveIndexSet_cases hα with ⟨γ, hγ, rfl⟩ | ⟨rfl, -⟩
    · have hSideCondition : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he ↦ hjNotMemActive (Option.some_injective _ he ▸ hγ)
      refine le_trans (digit_family_reduction_compat fun o h ↦ ?_) ((hResidueApproxSpecification.2 (some γ) τ'').trans (by linarith only [h3, hI.hτ, hI.tau_le_tau_cap]))
      simpa only [K, f, if_neg hSideCondition, Option.elim_some, Function.FactorsThrough.extend_apply (hA γ hγ) 0 o] using h
    · simpa [K] using hPivotGalProbLe τ''
  have hk := hI.hk
  refine ⟨dist_nonneg.trans (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩ (Finset.mem_univ _) fiberCoords hResidueApproxSpecification), ?_⟩
  exact FinitePointPairing.prime_fiber_node_insert_norm_sq_ge hI hSelectedWitnessCondition hNodesModPInj fiberCoords (by convert hResidueApproxSpecification.1)
    (fun v ↦ hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ v) fiberCoords hResidueApproxSpecification)
    hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ none (fun v ↦ OnePoint.coe_ne_infty _) _ (by simp [inftyActiveIndexSet])
    (by simp [inftyActiveIndexSet, hjNotMemActive]) (fun θ ↦ w.readIndexedCoordinate P n (indexedStep • κ θ)) K (hPivotGalProbLe indexedStep) hActiveCoordsProbLe
    (profile_functional_eq_infty_active w.explicit_digit_interval_criteria b j indexedStep hI.hb
      (fun α m μ h ↦ (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))) hI.heq (fun m μ ↦ (hI.hint m μ).1) A₀ hjNotMemActive (by linarith only [hAlmostEverywhereCondition]))
    E₁ hExtMatInit (fun hP ↦ by simp [hExtMatLast, mappedFirstRowForm, toRealCoordinates, inftyNodeMatrix, primePointEmbedding, optionIntToProjectivePoint])
    hExtFiltInit (hPlace P hPrimeInCoordinateSupport) hPrimeConvUpper

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

namespace AssemblyParamBounds

theorem norm_sq_placed_le_target_mass_add {T β R₀ supportBits : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (hOneLeScale : 1 ≤ β) (hKAddTwoLeTPow62 : supportBits + 2 ≤ T ^ 62)
    (hIndexPos : 0 ≤ supportBits) (hZeroCondition : 0 ≤ R₀) (hR0LeThreeBetaTPow6 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((supportBits + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have hPointwiseFormula : (62 + (c' + 7)) * 90 ≤ c := by linarith
  have hTerminalRelation := Nat.le_add_left 6 c'
  have hIndepReducedPair := Nat.le_add_right c' 6
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hOneLeBetaMulScaleT := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hImageOrSizeBound := le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
  have hBetaPow6MulTPow6 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have hBetaLeBetaPow6 : β ≤ β ^ 6 := le_self_pow₀ hOneLeScale (by norm_num)
  have hBetaSqLePow6 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hOneLeScale (by norm_num)
  have hTPow6Pos : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← hBetaPow6MulTPow6]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hBetaSqLePow6 hTPow6Pos.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← hBetaPow6MulTPow6, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeBetaPow6 hTPow6Pos.le) (by norm_num)
    exact hR0LeThreeBetaTPow6.trans this
  have hOneLeBetaTPow6 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ hOneLeBetaMulScaleT
  have hBetaTLePow6 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ hOneLeBetaMulScaleT (by norm_num)
  have hCombinedCoefficientBound := pow_le_pow_right₀ hOneLeBetaMulScaleT hTerminalRelation
  have hpc := pow_le_pow_right₀ hOneLeBetaMulScaleT hIndepReducedPair
  have hPrimeAtLeastSeven : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have hPositiveMargin : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hPrimeAtLeastSeven]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have hKAddTwoLeBetaTPow62 := hKAddTwoLeTPow62.trans (pow_le_pow_left₀ hTargetNonzero.le hImageOrSizeBound 62)
  have hProductEstimate : (supportBits + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul hKAddTwoLeBetaTPow62 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) hProductEstimate 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaMulScaleT hPointwiseFormula

theorem matrix_defect_le_complement {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (hTimeErrorComparison : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  have hd := div_le_self he0.le h1
  have hu := (hd.trans hTimeErrorComparison).trans (by rw [div_le_one (by linarith)]; exact h1)
  have hp := pow_le_of_le_one (by positivity) hu (show (4 : ℕ) ≠ 0 by decide)
  have hi := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hc)
  linarith only [hτ, hd, hp, he, hi, inv_nonneg.2 (by positivity : 0 ≤ T ^ 900)]

theorem eight_mul_inv_pow_900_le_half {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hSixteenTLePow900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem subgrad_le_of_step_shift_bound {T supportBits : ℝ} (hT : 100 ≤ T) (hKAddTwoLeTPow62 : supportBits + 2 ≤ T ^ 62) : (supportBits + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h := hT.trans (le_self_pow₀ hT1 (show 128 ≠ 0 by decide))
  have hp : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [show T ^ 190 = T ^ 128 * T ^ 62 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [hp, hKAddTwoLeTPow62]

theorem log_one_add_abs_le_sq_of_le_pow_62 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos hTargetNonzero; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
    _ = T ^ 2 := (_root_.sq T).symm

end AssemblyParamBounds

open Classical in
/-- Verifies the full Galois node-pairing hypothesis package from scale parameters and prime-local node approximations. -/
theorem mk_galois_node_pairing_hypotheses {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = shearProfileData.R₀) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v))
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ (g.β * sc.T) ^ c')
    (node_prime_approx : ∀ v, sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P ↦
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E shearProfileData.V →
        dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b
          (shearResidueTuple E (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀) ((g.β * sc.T) ^ c') shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT := sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, hGridSpacingBound, hScalePowLeBeta, hScalePowLeLo, hScalePowLeLambda, -, -, -⟩ := hScaleIntegralRegime.1
  have hω := hScaleIntegralRegime.2.2.1.prime_support_in_coordinates
  have hAnalyticConstantPowBound := hScaleIntegralRegime.2.2.2
  have hSecondaryRatePos : 2 ≤ c := by omega
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hTwoHundredLeC : 200 ≤ c := by omega
  have hNineHundredLeC : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have hStrictNondegeneracy := g.base_scale_pos
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hOneLeBetaMulScaleT := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hNormScaleNonneg := lt_of_lt_of_le hStrictNondegeneracy shearProfileData.beta_le_scale
  have hTPow60LeK := hk ▸ Nat.le_ceil _
  have hKLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hSummationOrLowerBound
    rw [hk]; linarith only [h1, h2, h3]
  have three_le_node_count : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hTPow60LeK, hT]
    exact_mod_cast this
  have hIndexPos : 0 < k := by omega
  have hKAddThreeLeTPow62 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hT (show 0 ≤ sc.T ^ 61 by positivity)
    linarith only [h, hKLeTPow61, one_le_pow₀ hSummationOrLowerBound (n := 61)]
  have hKAddTwoLeTPow62 : (k : ℝ) + 2 ≤ sc.T ^ 62 := by linarith
  have hTPow62LeBetaTPowC :=
    (pow_le_pow_left₀ hTargetNonzero.le (le_mul_of_one_le_left hTargetNonzero.le hOneLeScale) 62).trans (pow_le_pow_right₀ hOneLeBetaMulScaleT hSixtyTwoLeC)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
    have h := mul_le_mul_of_nonneg_left this hStrictNondegeneracy.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, hR0LeThreeBetaTPow6, hCastUpper, -, -⟩ := ScaleParamBounds.scale_param_budget_bounds (c := c) (k := k) (hi := 2 * g.β * sc.T)
    hTwoHundredLeC hT hScalePowLeBeta hNormScaleNonneg.le shearProfileData.scale_le_beta_mul_sq sc.entropy_drop_pos he hhi hTPow60LeK
  have hGridTopLtLo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hOneLeScale (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hGridSpacingBound hStrictNondegeneracy.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := hScalePowLeLo
  have hCardinalityPos := scaled_profile_family_bounds shearProfileData.prefixAggregate shearProfileData.is_step_profile shearProfileData.le_one (suppCut := sc.lo) hNormScaleNonneg.le hOneLeScale hGridTopLtLo
  have hScaleStepRel := scaled_profile_family_bounds shearProfileData.prefixAggregate shearProfileData.is_step_profile shearProfileData.le_one (suppCut := g.β * sc.T + 1) (MatchesOrbitActivity := 1) zero_le_one hOneLeScale
    (by have := mul_le_mul_of_nonneg_left hGridSpacingBound hStrictNondegeneracy.le; linarith)
  have hProfileSuppLtGrid : ∀ α m μ, shearProfileData.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ hSideCondition
    refine (hScaleStepRel.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * shearProfileData.a α m μ ≠ 0
    simpa using hSideCondition
  have hRawGapBounds : ∀ m μ, (shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ shearProfileData.MatchesOrbitActivity * ((shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ) ∧
        shearProfileData.MatchesOrbitActivity * ((shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ) ≤ μ := by
    intro m μ hSideCondition
    obtain ⟨h1, h2⟩ := shearProfileData.scaledMidpointDistance m μ hSideCondition
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : shearProfileData.a (none, shearProfileData.τ) m μ = 0
      · have hb : shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ ≠ 0 := by
          intro hb; apply hSideCondition; rw [ha, hb]; simp
        exact hProfileSuppLtGrid _ m μ hb
      · exact hProfileSuppLtGrid _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := scaled_profile_interlacing_and_gap (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), shearProfileData.τ))
    (j := (some (Sum.inr shearProfileData.j), shearProfileData.τ)) (exclSet := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) hNormScaleNonneg hhi
    hIndexPos hCastUpper shearProfileData.int hRawGapBounds
  have hProdIndexCardLeT := prod_index_card_le_of_hyp (w := w) shearProfileData.card
  have hundred_le_max_bound : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have h2 := le_mul_of_one_le_left (by positivity) hOneLeScale
    linarith
  have nodes_inj_mod_most_primes : sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P ↦ Function.Injective fun v ↦ (cN v : ZMod P) := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (PrimeWeightDistribution.exceptional_weight_zero_of_support _ fun P hP ↦ ?_) (by positivity) fun _ _ h ↦ h
    intro v v' hChannelOrSizeRelation
    have hLoLePrime := (sc.has_bounded_filtration_support P hP).1
    have hExtensionCompatibility : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      linarith only [hKAddThreeLeTPow62, hTPow62LeBetaTPowC, hScalePowLeLo, hLoLePrime]
    have hKAddTwoLtPrime : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast hExtensionCompatibility
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hChannelOrSizeRelation
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have hNormalizationStep : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    exact AssemblyParamBounds.log_one_add_abs_le_sq_of_le_pow_62 hT (by linarith)
  have data_const_le_T : w.fieldConstant ≤ sc.T := by
    by_cases h : 1 ≤ w.fieldConstant
    · exact (le_self_pow₀ h (by norm_num)).trans hAnalyticConstantPowBound
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.has_bounded_filtration_support P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.depth_mul_log_endpoint_le
  have hV : ∀ α, Loc (shearProfileData.V α) := by
    intro α
    cases α with
    | none => exact w.local_lift_modular_basis_variable 1 (X := shearProfileData.X) (shearProfileData.unitIntervalMeasure.1.comp Prod.fst)
    | some γ => exact w.local_lift_modular_basis_variable 1 (shearProfileData.uniform_coord_U γ).1
  have heq : ∀ τ', τ' ≠ shearProfileData.τ → shearProfileData.b (none, τ') = shearProfileData.b (some (.inr shearProfileData.j), τ') := by
    intro τ' h
    show (fun m μ ↦ shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (none, τ') m μ) =
      fun m μ ↦ shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (some (.inr shearProfileData.j), τ') m μ
    rw [shearProfileData.eq τ' h]
  have hExtRankInit : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hSummationOrLowerBound)).trans (one_le_pow₀ hSummationOrLowerBound)) hStrictNondegeneracy.le
  have cutoff_sq_le_R : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) shearProfileData.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.mismatch_tolerance_pos; linarith
  have tau_le_tau_cap := AssemblyParamBounds.matrix_defect_le_complement hT sc.entropy_drop_pos sc.error_le_scale_bound he sc.mismatch_le_error_ratio_pow hNineHundredLeC
  exact ⟨{
    hT := hT
    hn := hn
    hcard := shearProfileData.card
    hb := hCardinalityPos.1
    hundred_le_max_bound := hundred_le_max_bound
    profile_le_max_bound := fun i m μ ↦ (hCardinalityPos.2.1 i m μ).trans shearProfileData.scale_le_beta_mul_sq
    he₁ := he₁
    cutoff_sq_le_R := cutoff_sq_le_R
    hsupp := hCardinalityPos.2.2
    supp_cut_le_prime := fun P hP ↦ (sc.has_bounded_filtration_support P hP).1
    hint := hsg.1
    hk := three_le_node_count
    profile_gap_bounds := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    data_const_le_T := data_const_le_T
    exists_mod_approx := ShuktaAnalyticData.exists_prime_mod_approx_for_setup hSecondaryRatePos hScaleIntegralRegime hω shearProfileData
    hτ := hτ
    tau_le_tau_cap := tau_le_tau_cap
    tau_cap_small := AssemblyParamBounds.eight_mul_inv_pow_900_le_half hT hProdIndexCardLeT
    hc := hinj
    hneg := hrange
    log_node_abs_le_sq := log_node_abs_le_sq
    nodes_inj_mod_most_primes := nodes_inj_mod_most_primes
    hg := hg
    hR := hExtRankInit
    hfin := hfin
    hD := hD
    node_prime_approx := node_prime_approx
    hε := AssemblyParamBounds.subgrad_le_of_step_shift_bound hT hKAddTwoLeTPow62
    hΛ := (AssemblyParamBounds.norm_sq_placed_le_target_mass_add hT hOneLeScale hKAddTwoLeTPow62 (Nat.cast_nonneg k) (Nat.cast_nonneg shearProfileData.R₀) hR0LeThreeBetaTPow6 hc).trans hScalePowLeLambda }, hProdIndexCardLeT⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

/-- Bounds the total profile L2 energy and each node filtration radial norm under the Galois pairing hypotheses. -/
theorem node_filtration_norm_le_profile_l2 (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T ∧ ∀ v, radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁ := by
  letI : DecidableEq (Option (σ₀ ⊕ σ₁)) := Classical.decEq _
  letI : DecidableEq (L ≃ₐ[ℚ] L) := Classical.decEq _
  have hk := hI.hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : ε < 1 := by nlinarith [hI.hε]
  have h (v : Fin k) : (0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T) ∧
      radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁ := by
    obtain ⟨P, hP, hv⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (hI.node_prime_approx v) hε
    obtain ⟨E, hE⟩ := hI.exists_mod_approx P hP
    letI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 := ω.seven_le_supported_prime P hP
    let F := shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))
    let X := Cone.assembleDigitBox (w.sys P h7) n b fun o α ↦ F α o
    have hij : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
    have hU : IsLocallyUniform fun o α ↦ F α o := uniform_sheared_coords hij hE.1 _
    have hsupp α m μ (h : b α m μ ≠ 0) := (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hP))
    have hX : radialNorm X ^ 2 = sumLogSelfPairing n b := by
      rw [← (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb hsupp).1]
      exact (cone_pairing_self X).symm.trans (Cone.pairing_digit_box_eq_sum (w.sys P h7) hI.hb hI.hb hU)
    have hr := (w.reduced_subspace_hom_mean_norm (hI.hω hP) (D.z v)).2
    have hd : dist (w.reducedSubspaceHom P (D.z v)) ((w.core P).levelSliceRel X) ≤ e₁ := by
      have hd := hv E hE
      rw [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ P h7] at hd
      dsimp only [X, F]
      convert hd using 6
      congr 5
      funext o α
      by_cases h : α = (none, indexedStep) <;> simp [shearResidueTuple, h]
    have hY : radialNorm (D.z v) ≤ e₁ + radialNorm X := by
      rw [← hr, ← ((w.core P).core_map_preserves_pairing_norm X 0).2]
      exact (dist_triangle (w.reducedSubspaceHom P (D.z v)) ((w.core P).levelSliceRel X) 0).trans (add_le_add_left hd _)
    rw [← hX, Real.sqrt_sq (radial_norm_nonneg X)]
    exact ⟨⟨sq_nonneg _, digitBox_norm_le _ hI.hb hU (by linarith [hI.hT]) (by linarith [hI.hundred_le_max_bound])
      (prod_index_card_le_of_hyp (w := w) hI.hcard) (hI.hn P hP) (fun i μ ↦ hI.profile_le_max_bound i 0 μ)⟩,
      by simpa [add_comm] using hY⟩
  exact ⟨(h ⟨0, by omega⟩).1.1, (h ⟨0, by omega⟩).1.2, fun v ↦ (h v).2⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
