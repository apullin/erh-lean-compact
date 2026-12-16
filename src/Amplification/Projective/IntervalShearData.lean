module

public import DigitFiltration.Fourier.PairedComparison
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Replication.RescaledBlocks
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Fourier.MidpointErrorRestriction
public import Amplification.Theta.ProfileInterlacing
public import PrimeEstimate.QuarticSmoothing
public import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Profiles.WeightedLines
public import ShuktaDegree.DivisorObjectives
public import PolynomialFiltration.CompletedActions

/-! Constructs finite node comparison data for integer intervals and expresses digit-gap pairings as logarithmic integrals. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitPairingBounds
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime]

theorem bounded_profile_smul_of_decreasing {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (c : ℝ≥0) : IsBoundedDecreasingDigitProfile n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem monotone_prefix_aggregate {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile i a) (h : i ≤ n) : IsBoundedDecreasingDigitProfile n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem log_digit_measure_real_univ : (logDigitMeasure p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (logDigitMeasure p)) Set.univ = (logDigitMeasure p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [DigitReplication.map_logDigitMeasure_log, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem digit_pairing_le_mul_log_prime {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : digitWeightPairing p f g ≤ F * G * Real.log p := by
  have := ProjectorDecomposition.log_digit_measure_finite (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := logDigitMeasure p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [log_digit_measure_real_univ, Real.norm_eq_abs] at h
  unfold digitWeightPairing
  exact (le_abs_self _).trans h

/-- Both pointwise profile bounds yield a summed pairing bound proportional to the digit count and the logarithm of the prime. -/
theorem sum_digit_pairing_le_mul_log {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ openDigitInterval p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ openDigitInterval p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) (ShuktaAnalysis.restrictToDigitInterval p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ openDigitInterval p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (ShuktaAnalysis.restrictToDigitInterval p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => digit_pairing_le_mul_log_prime (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem restricted_digit_pairing_smul_left (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c • f)) g = c * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) g := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ, mul_assoc]

theorem pairing_eq_of_cutoff_profile_formula (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    limitTowerPairing p n (c • a + c • b) C = c * limitTowerPairing p n (fun i μ => a i μ + b i μ) C := by
  unfold limitTowerPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, restricted_digit_pairing_smul_left]


theorem restricted_digit_pairing_congr_mul {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, f μ * g μ = f' μ * g μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (ShuktaAnalysis.restrictToDigitInterval p g) := by
  unfold digitWeightPairing; congr 1; funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [ShuktaAnalysis.restrictToDigitInterval, hμ]

/-- For ordered profiles the restricted gap pairing with the slope function equals the logarithmic integral of the ordinary difference times slope. -/
theorem digit_gap_pairing_eq_integral (hw : HasExplicitDigitIntervalCriteria) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ openDigitInterval p, g μ ≤ f μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (fun μ => f μ - g μ)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) = ∫ μ in openDigitInterval p, ((f μ : ℝ) - g μ) * μ ∂logDigitMeasure p := by
  unfold digitWeightPairing
  rw [← integral_indicator measurable_set_digit_interval]
  congr 1; funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · have h1 := (one_lt_and_lt_prime_of_digit_mem hw hμ).1
    simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, positivePartWeight, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [ShuktaAnalysis.restrictToDigitInterval, hμ]

theorem uniform_node_frame_of_uniform_pair {n : ℕ} {E₁ E₂ L L' : DigitSampleSpace → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsLocallyUniform (commonRefinement L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)



theorem fourier_pairing_eq_of_node_agreement {W : PrimeFiberFilteredSystem p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (PrimeFieldClosure p) → W.M.F} {ξ : FrobeniusFamilyFiltration p W.M}
    (h : ∀ v ∈ N, z (primePointEmbedding (K := PrimeFieldClosure p) p v) = z' (primePointEmbedding (K := PrimeFieldClosure p) p v)) :
    CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) z ξ = CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) z' ξ := by
  unfold CompletedFamilyFiltration.divisorDegree
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v statusFlagWeight => by rw [h v statusFlagWeight]]

end ShuktaAnalysis.DigitPairingBounds
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone Cone ShiftDigitProfiles ShiftProfilePairing DigitPairingBounds DigitProfilePairing DigitProfileIntegration ShiftedProfileRecurrence

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)


/-- A sufficiently large node set admits comparison data with error bounded by the squared scale times its inverse cardinality and the tolerance. -/
theorem exists_node_comparison_data (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  let Profile := ℕ → ℝ → ℝ≥0
  let A := pS t lam e om n
  let C := lowerShiftDigitProfile t lam e om n
  let gap := A - C
  let X := backwardShiftDigitAverage t lam e om
  let Y := forwardShiftDigitAverage e om
  let U := upperEnvelopeDigitProfile t lam e om n
  let L := lowerEnvelopeDigitProfile t lam e om n
  let R := lowerRawDigitProfile t lam e om n
  let T := truncatedUpperRawProfile t lam e om n
  let q := t.toNNReal
  let ρ := asymptoticSlope t
  let I := openDigitInterval p
  let Bounded (a : Profile) z := ∀ m μ, μ ∈ I → (a m μ : ℝ) ≤ z
  let d a b := digitWeightPairing p (restrictToDigitInterval p a) (restrictToDigitInterval p b)
  let F := Finset.range n
  let P (a b : Profile) := ∑ m ∈ F, d (a m) (b m)
  let c := (N'.card : ℝ)⁻¹
  let E := 10 * M ^ 2 * (c + δ)
  have ht0 := h.interval_scale_pos
  have hq : ↑q = t := Real.coe_toNNReal _ ht0.le
  have hn0 : n - 1 < n := by
    have := h.entropy_drop_pos
    exact Nat.sub_lt (by
      exact_mod_cast (lt_of_lt_of_le (by positivity) h.depth_ge_cutoff_add_error_margin : (0 : ℝ) < n)) zero_lt_one
  have pos {μ} (hm : μ ∈ I) := projective_grid_center_pos hw hm
  have point {μ} (hm : μ ∈ I) := pointwise_shift_conditions_of_profile h (pos hm)
  have coe {μ} (hm : μ ∈ I) m := coe_shift_digit_profiles_eq_pointwise h (pos hm) m
  have inter m {μ} (hm : μ ∈ I) := digit_profile_pairs_interlace h m (pos hm)
  obtain ⟨hA, hC, hU, hL⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨-, -, hR, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨hX, hY⟩ := shift_averages_bounded_decreasing h
  obtain ⟨hBt, hOt, hB, hT⟩ := scaled_and_augmented_profiles_bounded h
  have hO := monotone_prefix_aggregate h.prefixAggregate (cutoff_le_total_depth h)
  have hρ μ : ρ μ ≤ q := Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hρeq {μ} (hm : μ ∈ I) : ↑(ρ μ) = min μ t :=
    Real.coe_toNNReal _ (le_min (pos hm).le ht0.le)
  have hρt : Bounded (fun _ ↦ ρ) t :=
    fun _ μ _ ↦ hq ▸ NNReal.coe_le_coe.2 (hρ μ)
  have hρμ μ (hm : μ ∈ I) : (ρ μ : ℝ) ≤ μ := (hρeq hm).le.trans (min_le_left _ _)
  have hρm := (IsBoundedMeasurableWeight.asymptoticSlope t).1
  have hgap : Bounded gap 1 := by
    intro m μ hm
    obtain ⟨ha, hc, -⟩ := coe hm m
    erw [NNReal.coe_sub (inter m hm).1.1, ha, hc, ShiftedProfileRecurrence.p, add_sub_cancel_left]
    exact (matrix_defect_le_complement (point hm) m).trans (sub_le_self _ (point hm).capped_ratio_nonneg)
  have havg : Bounded (X - Y) 1 := by
    intro m μ hm
    obtain ⟨hx, hy⟩ := coe_shift_averages_eq_pointwise t lam e om m μ
    have hs := shift_average_gap_le_increment (point hm) m
    erw [NNReal.coe_sub (inter m hm).2.2.2.1, hx, hy]
    exact hs.1.trans hs.2
  have hc : 0 ≤ c := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have err {f g} (hf : Bounded f t) (hg : Bounded g 1) :
      4 * n * c * P f g + δ ≤ t * E := by
    have hz' : P f g ≤ t * M := by
      linear_combination sum_digit_pairing_le_mul_log (n := n) ht0.le zero_le_one hf hg + t * hnp
    have hm' : 4 * n * c * P f g ≤ 4 * M * c * (t * M) := by grw [hz', hn]
    dsimp [E]
    nlinarith [hm', mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ht hM2) hδ.le,
      mul_nonneg hc (by positivity : 0 ≤ t * M ^ 2)]
  have hDist {f} (hf : Bounded f 1) : c * √(2 * P f f) + δ ≤ E := by
    have hg : P f f ≤ n * (1 * 1 * Real.log p) := sum_digit_pairing_le_mul_log zero_le_one zero_le_one hf hf
    have h1 : √(2 * P f f) ≤ 10 * M ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    grw [h1]
    dsimp [E]
    nlinarith [mul_le_mul_of_nonneg_right hM2 hδ.le]
  have cutoff {a} (ha : IsBoundedDecreasingDigitProfile n a)
      {m μ b} (hb : b < a m μ) : m < n := by
    by_contra! hm
    simp [ha.2.2.2 m hm] at hb
  let G m μ := min (q * (U m μ - L m μ)) (ρ μ)
  have env {m μ} (hm : μ ∈ I) (hlt : C m μ < A m μ) :
      q * L m μ + G m μ = q * U m μ := by
    obtain ⟨ha, hc, hx, -⟩ := coe hm m
    have hi := cutoff hA hlt
    obtain ⟨hu, hl, -⟩ := hx hi
    have hlt' := NNReal.coe_lt_coe.2 hlt
    rw [ha, hc, ShiftedProfileRecurrence.p] at hlt'
    have hLU : L m μ ≤ U m μ := (inter m hm).2.1.1
    have hg : q * (U m μ - L m μ) ≤ ρ μ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hLU, hq, hu, hl, hρeq hm,
        ← short_scale_mul_ratio_eq_min h (pos hm)]
      exact mul_le_mul_of_nonneg_left (local_factor_eq_ratio_of_defect_pos (point hm) m hi (by linarith)).2 ht0.le
    simp only [G, min_eq_left hg, ← mul_add, add_tsub_cancel_of_le hLU]
  let u j := bif j then T else U
  let l j := bif j then R else L
  let a j := q • u j
  let b j := q • l j
  let g j m := bif j then ρ else G m
  have scale {a} (ha : IsBoundedDecreasingDigitProfile n a) :=
    bounded_profile_smul_of_decreasing ha q
  obtain ⟨η, hη, hfix, hdist, hlift, hnon, hneg, hdef, htest⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hA hC (fun m μ hm ↦ (inter m hm).1)
      hE hδ a b g (fun | false => scale hU | true => scale hT)
      (fun | false => scale hL | true => scale hR)
      (fun
        | false, m => ⟨(measurable_const.mul ((hU.1 m).sub (hL.1 m))).min hρm,
            fun μ hm ↦ (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (hρμ μ hm)⟩
        | true, _ => ⟨hρm, hρμ⟩)
      (fun j m μ hm hlt ↦ by
        cases j
        · exact (env hm hlt).le
        · have hi := cutoff hA hlt
          obtain ⟨-, -, hx, ha⟩ := coe hm m
          change q * R m μ + ρ μ ≤ q * T m μ
          simp [T, truncatedUpperRawProfile, hi]
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hq,
            (hx hi).2.2.2.2, ha hi.le, hρeq hm, ← short_scale_mul_ratio_eq_min h (pos hm)]
          simp only [a', c', ShiftedProfileRecurrence.p]
          linear_combination t * matrix_defect_le_complement (point hm) m)
      (fun
        | false => Or.inr fun m _ hm ↦
            (inter m hm).2.1.imp (mul_le_mul_right · q) (mul_le_mul_right · q)
        | true => Or.inl ⟨q, fun _ μ hm ↦ ⟨hρ μ, by
            change q ≤ q * T (n - 1) μ
            apply le_mul_of_one_le_right bot_le
            simp [T, truncatedUpperRawProfile, hn0]
            rw [← NNReal.coe_le_coe, (coe hm _).2.2.2 hn0.le, NNReal.coe_one, a']
            linarith [(point hm).weight_profile_nonneg (n - 1),
              (shift_bounds_interlace (point hm) (n - 1)).1]⟩⟩)
  obtain ⟨ζ, hζ, hfix', hdist', hlift', hnon', hneg', hdef', htest'⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hX hY (fun m μ hm ↦ (inter m hm).2.2.2)
      hE hδ (fun _ : Unit => scaledAugmentedProfile t om n) (fun _ ↦ scaledDigitProfile t om) (fun _ _ ↦ ρ)
      (fun _ ↦ hBt) (fun _ ↦ hOt) (fun _ _ ↦ ⟨hρm, hρμ⟩)
      (fun _ m μ _ hlt ↦ by
        simp only [scaledAugmentedProfile, ite_eq_left (cutoff hX hlt), mul_add, mul_one]
        exact add_le_add le_rfl (hρ μ))
      (fun _ ↦ Or.inl ⟨q, fun _ μ _ ↦ ⟨hρ μ, by
        simp only [scaledAugmentedProfile, ite_eq_left hn0]
        exact le_mul_of_one_le_right bot_le le_add_self⟩⟩)
  let asm := assemblePrimePowerDigitFiltration exteriorLabel n
  have smulBox {a b} (ha : IsBoundedDecreasingDigitProfile n a)
      (hb : IsBoundedDecreasingDigitProfile n b) {s l r}
      (hf : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s l r) :
      asm (q • a) l ⊞₂ asm (q • b) r = q • (asm a l ⊞₂ asm b r) := by
    dsimp only [asm]
    have hu := uniform_node_frame_of_uniform_pair hE hf
    rw [assemble_prime_power_smul exteriorLabel ha q hu.joint_uniform_fst,
      assemble_prime_power_smul exteriorLabel hb q hu.snd, smul_box_distrib]
  let J (a b : Profile) := ∑ i ∈ F, ∫ μ in I, ((a i μ : ℝ) - b i μ) * μ ∂logDigitMeasure p
  have moment {a b : Profile} (hab : ∀ i μ, μ ∈ I → b i μ ≤ a i μ) :
      J a b = P (a - b) (fun _ ↦ positivePartWeight) :=
    Finset.sum_congr rfl fun i _ ↦ (digit_gap_pairing_eq_integral hw (hab i)).symm
  have mom := moment (fun m μ hm ↦ (inter m hm).1.1)
  have pairScale j : P (a j + b j) C = t * P (u j + l j) C :=
    hq ▸ pairing_eq_of_cutoff_profile_formula n q (u j) (l j) C
  have sliceScale a b : d (q • a) b = t * d a b :=
    hq ▸ restricted_digit_pairing_smul_left q a _
  have gapPair j :
      P (b j + g j) gap = t * P (bif j then R else U) gap + (bif j then P (g j) gap else 0) := by
    cases j
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, add_zero, P, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      funext m
      rw [← sliceScale]
    · exact restricted_digit_pairing_congr_mul fun μ hm ↦
        mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hz ↦
          env hm (tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hz)))
    · change d (q • R m + ρ) _ = _
      simpa only [d, restrict_digit_interval_add] using! digit_weight_pairing_add_left
        (digit_weight_restrict_profile_sub hA hC m) (digit_weight_restrict_profile (scale hR) m)
        (digit_weight_restrict_of_bounded hρm q hρ)
  let score j := P (a j + b j) C + P (b j + g j) gap - 4 * n * c * P (g j) gap
  have hlong := congrArg (· * E) h.long_scale_eq_count_mul_short
  refine ⟨⟨⟨η, hη, hfix, fun s ↦ (hdist s).trans (hDist hgap), hlift, hnon, hneg, hdef⟩,
    ⟨ζ, hζ, hfix', fun s ↦ (hdist' s).trans (hDist havg), hlift', hnon', hneg', hdef'⟩, ?_, ?_, ?_⟩⟩
  · intro s hs l r hf
    have key := htest {s} (Finset.disjoint_singleton_left.2 hs) (fun _ ↦ true) (fun _ ↦ l) (fun _ ↦ r)
      (fun v hv ↦ (Finset.mem_singleton.1 hv).symm ▸ hf)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · change t * (P (T + R) C + P R gap) - t * E ≤ score true - J A C - δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      linarith! only [err hρt hgap, pairing_capped_weight_gap_eq_linear (p := p) hw h]
    · congr 1
      funext
      exact smulBox hT hR hf
  all_goals intro N hN hcard l r hf
  · refine le_trans ?_ ((htest N hN (fun _ ↦ false) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ k * score false - J A C - k * δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      simp only [Bool.cond_false, add_zero]
      linarith! only [hlong, envelope_pairing_eq_shift_pairing (p := p) hw h,
        mul_le_mul_of_nonneg_left (err (f := G)
          (fun _ μ _ ↦ hq ▸ NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hρ μ))) hgap) (Nat.cast_nonneg k)]
    · refine fourier_pairing_eq_of_node_agreement fun v hv ↦ ?_
      simpa only [ProjectiveDigit.invFun_prime_field_point_apply] using! smulBox hU hL (hf v hv)
  · refine le_trans ?_ ((htest' N hN (fun _ ↦ ()) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ _ - J X Y - _
      rw [moment (a := X) (b := Y) (fun m μ hm ↦ (inter m hm).2.2.2.1)]
      linarith! only [hlong, eventually_le_rank_bound (p := p) hw h,
        mul_le_mul_of_nonneg_left (err hρt havg) (Nat.cast_nonneg k)]
    · have hBq : scaledAugmentedProfile t om n = q • augmentedDigitProfile om n := by
        funext i μ
        simp [scaledAugmentedProfile, augmentedDigitProfile, q, mul_ite]
      refine fourier_pairing_eq_of_node_agreement fun v hv ↦ ?_
      simp only [ProjectiveDigit.invFun_prime_field_point_apply, hBq]
      exact smulBox hB hO (hf v hv)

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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

open Classical in
/-- Views a finite set of residues as finite points on the projective line. -/
def finiteResidueNodes (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (NodeProfiles.initialIndicatorProfile p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))



/-- Takes the box sum of the two coordinate filtrations assembled from a common profile. -/
def equalProfilePairFiltration (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  assemblePrimePowerDigitFiltration exteriorLabel n om firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput


/-- Evaluates the scaled error-adjusted node filtration against a Fourier kernel and subtracts the scaled comparison pairing. -/
def nodeFourierScore (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : FrobeniusFamilyFiltration p W.M)
    (s : OnePoint (PrimeFieldClosure p)) (w : FrobeniusFamilyFiltration p W.M) : ℝ :=
  CompletedFamilyFiltration.asymptoticJetPairing s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)) w - t * conePairing β w

/-- Collects the profile, comparison, edge, and error bounds for the integer interval construction. -/
structure IntervalShearEstimateData (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset RichIndex) (G : Subgroup DigitRenamingGroup) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η stabilityMargin ζ : ℝ) where
  hw : HasExplicitDigitIntervalCriteria
  hyps : HasShiftProfileConditions t lam e S k i₀ n om
  unitIntervalMeasure : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)
  T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om (finiteResidueNodes p H' k) ε₁ δ'
  base_error_le_comparison_error : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ M
  node_partition_norm_le : ∀ v : ℤ, radialNorm (kernelPartitionFiltration W (tripleAffineVariable Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (tripleAffineVariable Y N' v) (tripleAffineVariable Y N' (v + p)) η)
  center_le_prime : Y ≤ p
  prime_gap_le_window_error : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  window_and_node_count_le_prime : 4 * H' + k ≤ p
  three_le_node_count : 3 ≤ k
  node_count_mul_scale_le_prime : k * t ≤ p
  hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀
  hpr : ∀ s : ZMod p, dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
    (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤ stabilityMargin
  hη : 0 ≤ η
  support_error_nonneg : 0 ≤ stabilityMargin
  combined_error_le_total_sq : stabilityMargin + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  total_error_nonneg : 0 ≤ δ
  base_error_nonneg : 0 ≤ δ'
  window_error_nonneg : 0 ≤ ζ
  window_width_pos : 0 < H'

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
open Shukta Shukta.DigitFiltrations MetricCone

variable {Y N' H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]



namespace NodeHeightBounds





theorem moved_support_compl_has_finite_support (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : DigitRenamingGroup) :
    (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (tripleTensorSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport :=
  isAdmissibleClass_finiteSupport.move (isAdmissibleClass_finiteSupport.scale (digit_complement_input_admissible _) (by exact_mod_cast hθ)) g.2

end NodeHeightBounds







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
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

section NodeProfiles
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem projective_conv_zero_eq_integer_conv {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    projectiveConv p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = integerNodeProjectiveConv p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold integerNodeProjectiveConv
  rw [Int.cast_zero]

end NodeProfiles

variable {Y N' H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]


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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} {exteriorLabel : FiltrationMatrixInput D} {n : ℕ}
  {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset RichIndex}
  {G : Subgroup DigitRenamingGroup} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η stabilityMargin ζ : ℝ}

namespace FinitePairingEstimates




end FinitePairingEstimates


namespace IntervalShearEstimateData

variable (F : IntervalShearEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η stabilityMargin ζ)
include F










end IntervalShearEstimateData




end ShuktaAnalysis
end
end
end
