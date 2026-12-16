module

public import ERH.Amplification.FrobeniusProjectiveDerivativeBounds
public import ERH.NumberFieldTransfer.SampledShearGraphBounds

/-! Extends integral Galois node configurations at finite points and infinity and proves global pairing lower bounds, convolution norm bounds, and Fourier interpolation estimates. -/

section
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
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone PolynomialFiltrations Finset Function

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

private theorem card_le [Fintype (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))] (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  rw [Fintype.card_eq_nat_card, Nat.card_prod, IsGalois.card_aut_eq_finrank, ← w.card_basis_index_eq_finrank, Nat.card_eq_fintype_card, mul_comm]
  exact_mod_cast hI.hcard

open Classical GaloisShearLifts FinitePointPairing.IntNodeLift in
/-- Lower-bounds the squared radial norm of the projective convolution at (0, 1) in terms of the profile L2 energy and gap. -/
theorem node_conv_eval_norm_sq_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    (k : ℝ) ^ 2 * sumLogSelfPairing n b - 2 * k * profileDiffIntegralSum n (b (none, indexedStep)) (b (some (.inr j), indexedStep)) -
        globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  have := (node_filtration_norm_le_profile_l2 hI).2.1
  cases hI
  rename_i hT hlog hcard hb hm hmax _ hcut hsupp hprime hint hk hgap _ _
    hw hconst hres _ _ _ _ hneg _ hinj hmat hrad hfin hdeg happ heps hL
  generalize hX : (_ : ℝ) * _ = X at hL
  -- Choose one prime satisfying injectivity, approximation and comparison together.
  obtain ⟨P, hp, ⟨hi, ha⟩, hu⟩ := ((hinj.exceptional_bound_of_comparison ω
    (ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦ happ v)).exceptional_bound_of_comparison ω
    (projectiveConv_norm_sq_prime_comparison w ω hw
      (mkIntegralNodeData w cN D hmat hfin (by omega))).2).exists ω $ by
    simp [← lt_sub_iff_add_lt']
    refine lt_of_le_of_lt ?_ (show 1 / 4 < _ by nlinarith)
    have : 1 ≤ R := by nlinarith
    have := le_trans (w.number_field_filtration_degree_nonneg $ hfin ⟨0, by omega⟩) $ hdeg _
    have : k + R + B + T ≤ X := by nlinarith
    have hx1 : 1 ≤ X := by linarith
    -- The degree, radius and height sums are each at most X².
    have hs {f : Fin k → ℝ} {t} (h : ∀ v, f v ≤ t) (ht : t ≤ X) : ∑ v, f v ≤ X * X := by
      grw [sum_le_sum fun v _ ↦ h v, ht]
      simp
      gcongr
      linarith
    have := w.uniform_field_degree_estimates.hundred
    have hc : w.fieldConstant ≤ X := by linarith
    field_simp [ω.prime_weight_normalizer_pos]
    simp [integralNodeErrorWeight, mkIntegralNodeData, DivisorFiltrationData.totalWindowRadius]
    grw [Real.log_le_self (by positivity), hs hdeg, hs hrad, hs hrad, hs hrad, hs (t := k + 3),
      w.card_basis_index_le_field_constant, hc, hc, ← hL,
      ← pow_le_pow_right₀ hx1 (show 13 ≤ 90 by decide)]
    -- After clearing denominators the error is at most 16 X⁵ + 32 X¹².
    · nlinarith only [show 48 ≤ X by linarith, sq_nonneg (X ^ 6), pow_le_pow_right₀ hx1 (show 5 ≤ 12 by decide)]
    · norm_cast
      grind
    all_goals linarith

  have h7 := ω.seven_le_supported_prime P hp
  rcases hres P hp with ⟨F, hF⟩
  simp [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ _ h7] at ha
  have he := le_trans dist_nonneg $ ha ⟨0, by omega⟩ F hF
  have hf := OnePoint.coe_injective.comp hi
  have hN := (card_image_of_injective univ hf).trans $ card_fin _
  have hs a m u h := (hsupp a m u h).imp_right (·.trans_le $ hprime P hp)
  rcases shear_family_fourier_norm_bounds (w.sys P h7) b _ w.explicit_digit_interval_criteria (by linarith)
    (hlog P hp) (by simp) (by
      rwa [Fintype.card_prod, mul_comm, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, ← w.card_basis_index_eq_finrank, Nat.cast_mul]) hb hmax hs hint
    (by simp) (hk.trans hN.ge) (hN.symm ▸ hgap) (by positivity) F (by convert hF.1) with ⟨hg, hn, hl, -⟩
  have hnd := (primePointEmbedding (K := primeFieldAlgClosure P) P).injective.comp hf
  have hE := (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria _ hb hs).1
  specialize hl .infty
  rw [hN, hE, localGapIntegral_eq_globalGapIntegral w.explicit_digit_interval_criteria _ _ (hb _) (hb _) (hs _) (hs _),
    InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P, map_eq_image, image_image] at hl

  -- Transfer the Fourier estimate to the evaluation fiber.
  rw [globalProjectiveErrorTerm, ← sub_sub, sub_le_iff_le_add]
  refine le_trans (sub_le_sub hl ?_) $ le_trans
    (PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (M := k * (exclSet * T))
      dist_nonneg dist_nonneg (mul_nonneg (Nat.cast_nonneg k) he) ?_ ?_) $
    hu (hw hp) _ hnd (by
      intro v
      simp [primePointEmbedding]
      exact shear_matrix_annihilates_affine_node ..)
      (extend _ (w.reducedSubspaceHom P ∘ D.z) 0)
      (hnd.extend_apply _ _) .infty (0, 1) (by simp)
  · rw [← sub_nonneg]
    unfold projectiveFanoErrorTerm fanoBound
    ring_nf
    positivity
  refine sub_le_comm.2 $ le_trans (le_of_abs_le $ abs_dist_sub_le ..) $ le_trans (dist_projective_conv_le ..) ?_
  swap
  grw [norm_projective_conv_le_sum]
  -- Both the norm and the distance reduce to pointwise bounds on the same image.
  all_goals
    rw [sum_image hnd.injOn]
    conv_rhs => rw [← nsmul_eq_mul, ← card_fin k]
    apply sum_le_card_nsmul
    intro v _
    try rw [hnd.extend_apply]
    simp [extendFamilyToOnePoint]
  · rwa [((w.core P).core_map_preserves_pairing_norm _ 0).2, ← Real.sqrt_sq (radial_norm_nonneg _), hn, hE]
  · rw [dist_comm, hg _ (cN v) (by simp [← ZMod.intCast_eq_intCast_iff])]
    exact ha v F hF


/-- The negative sum of digit valuations bounds the pairing of a digit filtration with the opposite block filtration in the prime fiber. -/
private theorem neg_valuation_le_digit_block_pairing (W : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i))
    {E : ν → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o i ↦ E i o) (uniformDigitBlock : DigitBlock) :
    -(∑ i, Cone.totalValuation P n (a i)) ≤ conePairing (W.assembleDigitBox P n a E) (uniformDigitBlock.negateInput (W.A.res P)) := by
  have level_slice_opposite_block_eq : (W.core P).levelSliceRel (uniformDigitBlock.negateInput (W.core P).W') = uniformDigitBlock.negateInput (W.A.res P) := by
    unfold DigitBlock.negateInput digitSupportComplement
    rw [Core.core_map_action]
    congr 1
    exact (W.core P).F _ (digit_complement_input_admissible _)
  rw [W.multidigit_assembly_eq_core_image P h7, ← level_slice_opposite_block_eq, ((W.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.neg_total_valuation_le_family_pairing (W.sys P h7) ha hE uniformDigitBlock

private theorem exists_field_projective_deriv_bound {y : w.W.M.F} {r} (hy : IsBoundedIntegralFiltration y r) {m : ℕ} (hm : 1 ≤ m) {S} (hS : (r : ℝ) ≤ S) :
    IsBoundedGridFiltration y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by simpa
  refine ⟨fun a ↦ ?_, top_unique (h2 ▸ y.anti (neg_le_neg hS)), fun a ha ↦ ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉), show a / (1 / (m : ℝ)) = a * m by field_simp]
    congr 2
    apply le_antisymm
    · apply Int.ceil_mono
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      bound
    · apply Int.ceil_le.2
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact_mod_cast Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le)
  · rw [h1 a, ← le_bot_iff, ← h3]
    have : (r : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
    exact y.anti (by exact_mod_cast this)

/-- The combined grid cost is at most two million times the eighth power of the scale. -/
private theorem grid_cost_le_polynomial_scale {X S B T c hGridDegreeLe hFirstGridDistanceLe m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : hGridDegreeLe ≤ B) (hNormSqUpper : hFirstGridDistanceLe ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    hGridDegreeLe + hFirstGridDistanceLe + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have hQuantityNonneg : 0 ≤ X := by linarith
  have hS0 : 0 < S := by bound
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have log_node_abs_le_sq : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    nlinarith
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]
    bound
  have hDegreeCoefficientBound := hc.trans hT
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]
                                                               ring
  have hTargetNonzero := hc0.trans hc
  have h3 : hFirstGridDistanceLe ≤ X * (X + 1) := hNormSqUpper.trans (mul_le_mul hDegreeCoefficientBound (by linarith only [hT]) (by linarith only [hTargetNonzero]) hQuantityNonneg)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    nlinarith
  linarith only [(by
    have := mul_le_mul_of_nonneg_right hDegreeCoefficientBound hS0.le
    exact mul_le_mul this log_node_abs_le_sq hLogArgumentGeOne (by positivity)), h2, h3, hX2, hDz, hB, pow_nonneg hQuantityNonneg 8]

private theorem grid_cost_quotient_le_half {X S gridCost T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hSummationOrLowerBound : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (hEntropyEstimate : gridCost ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * gridCost / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hQuantityNonneg : 0 < X := by linarith
  have hS0 : 0 < S := by simp_all
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * gridCost ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * gridCost ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left hEntropyEstimate hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := by bound
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by grind
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have := pow_le_pow_left₀ (by norm_num) hX 79
    linarith
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    nlinarith
  nlinarith

private theorem is_uniform_shear_modular_samples {σ} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α ↦ E α o) {i j'} (hij : i ≠ j') s :
    IsLocallyUniform fun o α ↦ shearResidueTuple E i j' s α o := by
  have h := PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears.joint_uniform_add_left hE hij (isUnit_one (M := ZMod m)) s
  aesop

private theorem radial_norm_opposite_block_eq_top {K} [Field K] (W : FilteredSubspaceSystem K) (uniformDigitBlock : DigitBlock) :
    radialNorm (uniformDigitBlock.negateInput W) = radialNorm (uniformDigitBlock.top W) := by
  have hsq : radialNorm (uniformDigitBlock.negateInput W) ^ 2 + radialNorm (uniformDigitBlock.top W) ^ 2 + 2 * conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W) = 0 := by
    rw [← radial_norm_sq_box, (FiniteDigitModels.block_complement_box_top_zero (W := W) uniformDigitBlock), radial_norm_zero]
    ring
  have hip := abs_cone_pairing_le_mul_norm (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W)
  have hDepthLeOutside : -(radialNorm (uniformDigitBlock.negateInput W) * radialNorm (uniformDigitBlock.top W)) ≤ conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W) := by
    grind
  nlinarith

/-- Each interpolation node pairs with a bounded opposite block filtration above the negative profile mass minus a uniform error. -/
theorem neg_mass_sub_error_le_node_pairing (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sumLogTotalValuation n b - 10 * (e₁ + 3) * T ≤ conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b ↦ Classical.propDecidable (a = b)
  intro uniformDigitBlock htop v
  have hT := hI.hT
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith only [hT]
  have three_le_node_count : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hEpsilonLeTenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [three_le_node_count]) hε0.le
      linarith only [h5, hI.hε]
  have hProfileCapGeOne : 1 ≤ exclSet := by linarith only [hI.hundred_le_max_bound]
  have hR1 : 1 ≤ R := by linarith only [hI.cutoff_sq_le_R, show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hOptionalIndexCardGeOne : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have hBasisCardLeScale : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, hOptionalIndexCardGeOne]
  have hCardGalEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have hGaloisProfileCardLeScale : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, hCardGalEqCardD]; push_cast; linarith only [hI.hcard]
  have hnN : radialNorm (uniformDigitBlock.negateInput w.W) = radialNorm (uniformDigitBlock.top w.W) := radial_norm_opposite_block_eq_top _ uniformDigitBlock
  have hMagnitudeNonneg : 0 ≤ radialNorm (uniformDigitBlock.negateInput w.W) := radial_norm_nonneg _
  have hOppositeBlockNormSqLe : radialNorm (uniformDigitBlock.negateInput w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hOppositeBlockNormLeScale : radialNorm (uniformDigitBlock.negateInput w.W) ≤ T := by
    have hTripleTimeExpBound : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hMagnitudeNonneg (by linarith only [hT]) two_ne_zero).1 (hOppositeBlockNormSqLe.trans hTripleTimeExpBound)
  have hCapScaleGeOne : 1 ≤ exclSet * T := by nlinarith only [hProfileCapGeOne, hSummationOrLowerBound]
  have hCapScaleLeRadius : exclSet * T ≤ R := by
    have : exclSet * T ≤ (exclSet * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hCapScaleGeOne]) hCapScaleGeOne
    linarith only [this, hI.cutoff_sq_le_R, show (exclSet * T) ^ 2 = exclSet ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with hGrowthVariableDef
  have hB0 := le_trans (w.number_field_filtration_degree_nonneg (hI.hfin v)) (hI.hD v)
  have hHundredLeX : 100 ≤ X := by linarith only [hGrowthVariableDef, hR1, hB0, hT]
  have hQuantityNonneg : 0 < X := by linarith only [hHundredLeX]
  have hImageOrSizeBound : T ≤ X := by linarith only [hGrowthVariableDef, hR1, hB0]
  have hBX : B ≤ X := by linarith only [hGrowthVariableDef, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with hGridToleranceDef
  have he'0 : 0 < e' := by positivity
  have hTotalErrorLeOne : e' ≤ 1 := by
    rw [hGridToleranceDef, div_le_one (by positivity)]; linarith only [hHundredLeX]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have hGridDenomGeSixteenScale := hm ▸ Nat.le_ceil _
  have hGridDenomLeSeventeenScale : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, hHundredLeX]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [hGridDenomGeSixteenScale, hHundredLeX])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with hScaleLowerBoundDef
  have total_error_nonneg : 0 < δ := by positivity
  have hδ1 := one_div_le_one_div_of_le (by positivity) hGridDenomGeSixteenScale
  set S : ℝ := 200 * X ^ 3 with hScaleSumDef
  have hS0 : 0 < S := by positivity
  have hScaleCubeLower : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hHundredLeX])
    nlinarith only [this, hQuantityNonneg]
  have hBaseWeightsAdmissible := dist_scaled_comparison_le_of_error w uniformDigitBlock hSummationOrLowerBound he'0 hTotalErrorLeOne hOppositeBlockNormLeScale
  obtain ⟨y, hLeftFiltrationGenerated, hUniformLowerOrUpper, hNormSqUpper, hdy, -⟩ := w.exists_grid_approx_of_nearby_rat hBaseWeightsAdmissible total_error_nonneg
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [hGridToleranceDef]; field_simp; ring
    have h2 := pow_le_pow_left₀ (by linarith only [hT]) hImageOrSizeBound 2
    have h3 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    rw [h1, hScaleSumDef]
    nlinarith only [h2, h3, h4, hQuantityNonneg]
  have hTestFiltrationOnGrid := bounded_grid_mono_range hUniformLowerOrUpper hyS
  have hGridLoadBound : IsBoundedGridFiltration (D.z v) δ S := by
    rw [hScaleLowerBoundDef]
    refine exists_field_projective_deriv_bound (D.int v) hm1 ?_
    linarith only [hI.hR v, hGrowthVariableDef, hB0, hT, hScaleCubeLower, hScaleSumDef]
  have hOneLeToleranceMulScale : δ ≤ S := by
    have h3 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    linarith only [h3, h4, hScaleSumDef]
  obtain ⟨-, hCompatiblePrimeLifts, -⟩ := w.grid_box_degree_and_reduction_bounds total_error_nonneg hOneLeToleranceMulScale (hI.hfin v) hLeftFiltrationGenerated hGridLoadBound hTestFiltrationOnGrid
  have hK0 : 0 < T / (4 * S) := by positivity
  have hClassOrNormalizationEq := w.exceptional_weight_of_local_weight_sum hI.hω (fun q ↦ w.gridBoxReductionDefect q (D.z v) y S)
    (fun q ↦ (RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w q (hI.hfin v) hLeftFiltrationGenerated hS0).1) hCompatiblePrimeLifts hK0
  have hEntropyEstimate : w.numberFieldFiltrationDegree (D.z v) + w.numberFieldFiltrationDegree y + w.fieldConstant * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have hUniformConstantNonneg : 0 ≤ w.fieldConstant := le_trans (by linarith only [hD1]) w.card_basis_index_le_field_constant
    exact grid_cost_le_polynomial_scale (m := (m : ℝ)) hHundredLeX hScaleSumDef hBX hImageOrSizeBound hI.data_const_le_T hUniformConstantNonneg (hI.hD v)
      (hNormSqUpper.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) hGridDenomLeSeventeenScale
  have hPrimeComparisonBound : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hQuantityNonneg.le ?_ 90) hI.hΛ
    nlinarith only [hQuantityNonneg, three_le_node_count]
  have hSampleOrCouplingBound := grid_cost_quotient_le_half hHundredLeX hScaleSumDef hSummationOrLowerBound hBasisCardLeScale (by linarith only [hD1]) hPrimeComparisonBound hEntropyEstimate
  obtain ⟨P, hSelectedWitnessCondition, hPrimeDistApprox, hPrimeCollisionBound⟩ :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (hI.node_prime_approx v) hClassOrNormalizationEq) (by linarith only [hSampleOrCouplingBound, hEpsilonLeTenth])
  have hPrimeInCoordinates := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have h7 := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have hd := hPrimeDistApprox E hE
  have hPrimeDistErrNonneg := le_trans dist_nonneg hd
  have hSideCondition : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
  have hU : IsLocallyUniform fun o i ↦
      shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert is_uniform_shear_modular_samples hE.1 hSideCondition ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨embeddedTransferKernel, hLc⟩ : ∃ embeddedTransferKernel : (w.A.res P).M.F, embeddedTransferKernel = w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have hSupportOrDimensionBound : dist (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel ≤ e₁ := by rw [hLc]; exact hd
  have hTotalValuationComparison :=
    (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb (fun i m' μ h ↦
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.supp_cut_le_prime P hSelectedWitnessCondition)⟩)).2
  have hFiberPairingGeNegMass : -sumLogTotalValuation n b ≤ conePairing embeddedTransferKernel (uniformDigitBlock.negateInput (w.A.res P)) := by
    rw [hLc, ← hTotalValuationComparison]; exact neg_valuation_le_digit_block_pairing w.toRationalShuktaData P h7 hI.hb hU uniformDigitBlock
  have hLatBound : radialNorm embeddedTransferKernel ≤ exclSet * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have hPositiveLimitOrScale : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hProductEstimate : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hGaloisProfileCardLeScale (hI.hn P hSelectedWitnessCondition) hPositiveLimitOrScale (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hProductEstimate
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.toRationalShuktaData.radial_norm_digit_box_le P h7 hI.hb (ϱ := exclSet.toNNReal)
      (fun i μ _ ↦ by simpa using Real.toNNReal_le_toNNReal (hI.profile_le_max_bound i 0 μ)) hU
    have hCoeProfileCapToNNReal : ((exclSet.toNNReal : ℝ≥0) : ℝ) = exclSet := Real.coe_toNNReal _ (by linarith only [hProfileCapGeOne])
    rw [hCoeProfileCapToNNReal] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hProfileCapGeOne]))
  have hNodeReductionNormEq : radialNorm (w.reducedSubspaceHom P (D.z v)) = radialNorm (D.z v) := (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates (D.z v)).2
  have hNodeApproxBound : radialNorm (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel 0
    have e1 : radialNorm (w.reducedSubspaceHom P (D.z v)) = dist (w.reducedSubspaceHom P (D.z v)) 0 := rfl
    have e2 : radialNorm embeddedTransferKernel = dist embeddedTransferKernel 0 := rfl
    have profile_le_max_bound : exclSet ≤ exclSet * T := le_mul_of_one_le_right (by linarith only [hProfileCapGeOne]) hSummationOrLowerBound
    linarith only [h1, e1, e2, hSupportOrDimensionBound, hLatBound, hNodeReductionNormEq, hI.he₁, hCapScaleLeRadius, profile_le_max_bound, hGrowthVariableDef, hB0, hT]
  have hReduceOppositeBlock : w.reducedSubspaceHom P (uniformDigitBlock.negateInput w.W) = uniformDigitBlock.negateInput (w.A.res P) := by
    unfold DigitBlock.negateInput
    rw [w.reduced_subspace_hom_renaming hPrimeInCoordinates, w.reduced_subspace_hom_support_compl hPrimeInCoordinates]
  have hOppositeBlockReductionNorm : radialNorm (uniformDigitBlock.negateInput (w.A.res P)) = radialNorm (uniformDigitBlock.negateInput w.W) := by
    rw [← hReduceOppositeBlock]; exact (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates _).2
  have hComparisonUpperBound := RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w (w.selectedPair P hPrimeInCoordinates) (hI.hfin v) hLeftFiltrationGenerated hS0
  have hBetaCubeAtLeastOne : dist (D.z v) y ^ 2 ≤ dist (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) ^ 2 +
      8 * S * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S := by
    rw [w.reduced_subspace_hom_eq_reduce hPrimeInCoordinates, w.reduced_subspace_hom_eq_reduce hPrimeInCoordinates]; exact hComparisonUpperBound.2.2
  have hcol : w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S < T / (4 * S) := hPrimeCollisionBound hPrimeInCoordinates
  have hC : 4 * S * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have hWeightDecompositionIdentity := dist_sq_eq_norm_sq_sub_pairing (D.z v) y
  have hComplementFiltrationIdentity := dist_sq_eq_norm_sq_sub_pairing (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y)
  rw [hNodeReductionNormEq, (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates y).2] at hComplementFiltrationIdentity
  have hReducedPairingLePairingAddScale : conePairing (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) ≤ conePairing (D.z v) y + T := by
    linarith only [hBetaCubeAtLeastOne, hWeightDecompositionIdentity, hComplementFiltrationIdentity, hC]
  have hdist : dist y (uniformDigitBlock.negateInput w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, hGridToleranceDef]
  have hdr : dist (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P)) ≤ dist y (uniformDigitBlock.negateInput w.W) := by
    rw [← hReduceOppositeBlock]; exact w.dist_reduced_subspace_hom_le_dist P _ _
  have hA : radialNorm (D.z v) * dist y (uniformDigitBlock.negateInput w.W) ≤ 3 / 8 := by
    have := mul_le_mul hNodeApproxBound hdist dist_nonneg (by linarith only [hQuantityNonneg])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : radialNorm (w.reducedSubspaceHom P (D.z v)) * dist (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P)) ≤ 3 / 8 := by
    rw [hNodeReductionNormEq]; exact (mul_le_mul_of_nonneg_left hdr (radial_norm_nonneg _)).trans hA
  have hNormTimesGridDistance : radialNorm (D.z v) * dist (uniformDigitBlock.negateInput w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : radialNorm (uniformDigitBlock.negateInput (w.A.res P)) * dist (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel ≤ e₁ * T := by
    rw [hOppositeBlockReductionNorm, mul_comm]; exact mul_le_mul hSupportOrDimensionBound hOppositeBlockNormLeScale hMagnitudeNonneg hPrimeDistErrNonneg
  have h2 := abs_pairing_sub_le_norm_mul_dist (uniformDigitBlock.negateInput (w.A.res P)) (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel
  rw [cone_pairing_comm (uniformDigitBlock.negateInput (w.A.res P)) (w.reducedSubspaceHom P (D.z v)), cone_pairing_comm (uniformDigitBlock.negateInput (w.A.res P)) embeddedTransferKernel] at h2
  have h4 := abs_pairing_sub_le_norm_mul_dist (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P))
  have h5 := abs_pairing_sub_le_norm_mul_dist (D.z v) (uniformDigitBlock.negateInput w.W) y
  have h2' := (abs_le.1 h2).1
  have hLocalOperationComplexity := (abs_le.1 h4).1
  have hFiveScoreLeThreeOmega := (abs_le.1 h5).1
  have hScaleErrorComparison : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hPrimeDistErrNonneg, hSummationOrLowerBound]
  linarith only [hFiberPairingGeNegMass, h2', hLocalOperationComplexity, hFiveScoreLeThreeOmega, hReducedPairingLePairingAddScale, hA', hNormTimesGridDistance, hB', hScaleErrorComparison]

open Classical in
/-- Interleaved digit profiles and separated residues yield the prime fiber Fourier comparison for a sheared interpolation direction. -/
theorem fiber_fourier_shear_interpolation (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T exclSet e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] j indexedStep
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hProfileCapGeOne : 1 ≤ exclSet)
    (profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
      b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ) {k : ℕ} (hk : 3 ≤ k)
    (profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun o i ↦ E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v ↦ (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (node_prime_approx : ∀ v, dist (w.reducedSubspaceHom P (z v))
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.reducedSubspaceHom P x)
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ w.reducedSubspaceHom P (z v)) s) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * exclSet * T + k * e := by
  classical
  have := (w.core P).dense
  have hIndexPos : 0 < k := by omega
  have hij : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
  set x' : ℤ → (w.core P).W'.M.F := shearedDigitFiltration (w.sys P h7) n b E (none, indexedStep) (some (.inr j), indexedStep) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v ↦ ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h ↦ hc (OnePoint.coe_injective h))]
    simp
  have hInftyNotMemN : OnePoint.infty ∉ N := by
    simp [hN]
  have hTermLowerNonneg : 0 < exclSet := by linarith
  have hw := shear_family_fourier_norm_bounds (w.sys P h7) b N w.explicit_digit_interval_criteria hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN (hNcard ▸ hk)
    (fun m μ hd ↦ ⟨(profile_gap_bounds m μ hd).1, by rw [hNcard]; exact (profile_gap_bounds m μ hd).2.1, (profile_gap_bounds m μ hd).2.2⟩) hTermLowerNonneg E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hWitnessNodeCondition⟩ := hw
  have hResidueEmbeddingInjective : Function.Injective fun i ↦ (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have hDigitAssemblyIdentity : ∀ t : ℤ, w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).levelSliceRel (x' t) := by
    intro t
    rw [ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice w.toRationalShuktaData P h7]
    rfl
  have he₁ := le_trans dist_nonneg (node_prime_approx ⟨0, hIndexPos⟩)
  have e1 : dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ w.reducedSubspaceHom P (z v)) s)
      (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ (w.core P).levelSliceRel (x' (c v))) s) ≤ k * e₁ := by
    unfold integerNodeProjectiveConv
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i ↦ ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v statusFlagWeight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← hDigitAssemblyIdentity]
          exact node_prime_approx _
      _ = (Finset.univ.image (fun i ↦ ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ (w.core P).levelSliceRel (x' (c v))) s)
      ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) ≤ 2 * exclSet * T := by
    rw [← level_slice_integer_node_conv (w.core P) c hResidueEmbeddingInjective, (w.core P).isometry_core_filtration_map.dist_eq,
      node_conv_eq_fourier_kernel c hc (fun v ↦ x' (c v)) x' hcong (fun v ↦ rfl) s]
    have h := hWitnessNodeCondition s
    rwa [hNcard] at h
  have hFirstDerivedBound : dist ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).levelSliceRel ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).levelSliceRel (x' s) := by
      simp only [Core.levelSliceRel]
      exact RankedSubspaceSystem.map_filtration_smul _ _ _ _
    rw [hi, ShuktaAnalyticData.reduced_subspace_hom_smul, dist_scale_cone_points, dist_comm, ← hDigitAssemblyIdentity]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ w.reducedSubspaceHom P (z v)) s) (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ (w.core P).levelSliceRel (x' (c v))) s) +
        dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ (w.core P).levelSliceRel (x' (c v))) s) ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * exclSet * T + k * e := by linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical in
theorem profile_shift_identity {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * radialNorm (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq - 2 * k * shearProfileData.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ∧
    D.divisorFiltration.degreeDefect ≤ k * shearProfileData.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt shearProfileData.profileL2NormSq ≤ g.β * sc.T ^ 3 ∧
    globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hT0 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ h1 (by omega)).trans hScaleIntegralRegime.1.2.2.2.1
  have hb := (one_le_pow₀ h1).trans hβ
  have hb0 : 0 < g.β := by linarith
  have h60 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ h1
  have hk0 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hK := h60.trans (hk ▸ Nat.le_ceil _)
  have hE := (ScaleParamBounds.interpolation_and_entropy_error_bounds (k := k) hT hβ (by nlinarith) (card_le hI) (by positivity) le_rfl).1
  obtain ⟨hP, hs, hz⟩ := node_filtration_norm_le_profile_l2 hI
  have hL := node_conv_eval_norm_sq_lower_bound hI
  have hD := node_conv_energy_le_half_norm_sq_diff D hz (p := (0, 1)) (by simp)
  have hD0 := D.divisorFiltration.degree_defect_nonneg
  have hF : 0 ≤ projectiveFanoErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound
    positivity
  unfold globalProjectiveErrorTerm at hE hL ⊢
  unfold SingleShearTransferDatum.profileL2NormSq SingleShearTransferDatum.D₁
  set e := g.β * (sc.T ^ 190)⁻¹
  set s := √(sumLogSelfPairing sc.n shearProfileData.b)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h0 : 0 ≤ e := by positivity
  have h2 : 1 ≤ g.β * sc.T ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h1)) h1
  have he : e ≤ g.β * sc.T ^ 2 * sc.T := (mul_le_of_le_one_right hb0.le (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans
    (by rw [mul_assoc]; exact le_mul_of_one_le_right hb0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h1))
  have hk2 := mul_le_mul_of_nonneg_left (show (s + e) ^ 2 ≤ sumLogSelfPairing sc.n shearProfileData.b + 3 * (g.β * sc.T ^ 2 * sc.T) * e by
    nlinarith [Real.sq_sqrt hP, mul_le_mul_of_nonneg_right hs h0, mul_le_mul_of_nonneg_right he h0]) (sq_nonneg (k : ℝ))
  have hq : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) * e := by positivity
  have hq' : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) := by positivity
  have hX2 : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T := by positivity
  have hev : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ k * (s + e) :=
    (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  have hKK : (k : ℝ) ≤ k ^ 2 := by nlinarith
  refine ⟨fun v ↦ ?_, by linarith, by linarith, ?_, hs.trans_eq (by ring), hE⟩
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radial_norm_nonneg _) (hz v) 2) (sq_nonneg (k : ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_le_mul_of_nonneg_right hKK (by positivity : (0 : ℝ) ≤ g.β * sc.T ^ 2 * sc.T),
      mul_le_mul hKK (le_mul_of_one_le_left h0 h2) h0 (sq_nonneg (k : ℝ))]

theorem beta_and_profile_floor_of_capacity {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hIntermediateComparison := hScaleIntegralRegime.1.2.2.2.1
  have hlo := hScaleIntegralRegime.1.2.2.2.2.1
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hOffDirectionBound := (pow_le_pow_right₀ hSummationOrLowerBound hSixtyTwoLeC).trans hIntermediateComparison
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hOffDirectionBound
  have hBetaMulScaleGeOne : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hOffDirectionBound, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := hBetaMulScaleGeOne
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
/-- The summed interpolation node pairing against a bounded opposite block is bounded below by the negative total profile mass minus the scaled error budget. -/
theorem neg_total_mass_le_sum_node_pairings {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sumLogTotalValuation sc.n shearProfileData.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  intro U hU
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have h0 : (0 : ℝ) < sc.T := by linarith
  have hβ := (beta_and_profile_floor_of_capacity hc hScaleIntegralRegime).1
  have hb : 0 < g.β := by linarith [one_le_pow₀ h1 (n := 62)]
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ neg_mass_sub_error_le_node_pairing hI U hU v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk' := hk ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ sc.T ^ 60)
  rw [show g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) = g.β * sc.T ^ 28 by field_simp]
  linarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * sc.T ^ 60 by linarith [one_le_pow₀ h1 (n := 60)]) (by positivity : (0 : ℝ) ≤ 10 * (g.β * (sc.T ^ 190)⁻¹ + 3) * sc.T),
    mul_le_of_le_one_right hb.le (inv_mul_le_one_of_le₀ (pow_le_pow_right₀ h1 (show 61 ≤ 190 by norm_num)) (by positivity)),
    mul_le_mul_of_nonneg_right hT (by positivity : (0 : ℝ) ≤ sc.T ^ 61),
    mul_le_mul_of_nonneg_left ((show (21 : ℝ) ≤ 100 by norm_num).trans (hT.trans (le_self_pow₀ h1 (by norm_num : 28 ≠ 0)))) hb.le]

open Classical in
/-- Every nonzero projective direction has divisor evaluation with absolute mean at most the sample count times beta divided by T to the hundredth. -/
theorem abs_node_mean_le_scaled_error {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have := CharZero.infinite L
  rw [DivisorFiltrationData.generated_fiber_mean_eq_sum D hq]
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have h : ∀ v, |(D.z v).slopeMoment| ≤ g.β / sc.T ^ 100 := by
    intro v
    obtain ⟨P, hP, hQ⟩ := (hI.node_prime_approx v).exists _ (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
    obtain ⟨E, hE⟩ := hI.exists_mod_approx P hP
    have h7 : 7 ≤ (P : ℕ) := by
      have := hI.supp_cut_le_prime P hP
      have := (beta_and_profile_floor_of_capacity hc hScaleIntegralRegime).2
      exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have hab := (ValuedFiltration.abs_slope_moment_sub_le_dist (L := (w.A.res P).M.Sub Unit) ((w.A.res P).mass) _ _).trans (hQ E hE)
    rw [(w.reduced_subspace_hom_mean_norm (hI.hω hP) (D.z v)).1] at hab
    refine ((congrArg abs (sub_eq_self.2 (ShuktaAnalyticData.multidigit_assembly_mean_zero w.toRationalShuktaData P h7 (fun α ↦ hI.hb α)
      (uniform_sheared_coords (i := ((none : Option (σ₀ ⊕ σ₁)), shearProfileData.τ)) (j := (some (.inr shearProfileData.j), shearProfileData.τ))
        (by simp) (by convert hE.1) ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n)))))).symm.le.trans hab).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))) g.base_scale_pos.le
  calc |∑ v, (D.z v).slopeMoment| ≤ ∑ v, |(D.z v).slopeMoment| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β / sc.T ^ 100 := Finset.sum_le_sum fun v _ ↦ h v
    _ = k * g.β / sc.T ^ 100 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
end
end
end
