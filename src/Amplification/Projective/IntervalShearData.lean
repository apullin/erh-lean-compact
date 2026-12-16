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

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open MeasureTheory Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations Cone ShiftDigitProfiles ShiftProfilePairing DigitPairingBounds DigitProfilePairing DigitProfileIntegration ShiftedProfileRecurrence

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
  let P (a b : Profile) := ∑ m ∈ Finset.range n, d (a m) (b m)
  let c := (N'.card : ℝ)⁻¹
  let E := 10 * M ^ 2 * (c + δ)
  have ht0 := h.interval_scale_pos
  have hq : ↑q = t := Real.coe_toNNReal _ ht0.le
  have hn0 : n - 1 < n := by
    have := PointwiseShiftProfile.cutoff_le_total_depth (pointwise_shift_conditions_of_profile h one_pos)
    omega
  have point {μ} (hm : μ ∈ I) := pointwise_shift_conditions_of_profile h (projective_grid_center_pos hw hm)
  have coe {μ} (hm : μ ∈ I) m := coe_shift_digit_profiles_eq_pointwise h (projective_grid_center_pos hw hm) m
  have inter m {μ} (hm : μ ∈ I) := digit_profile_pairs_interlace h m (projective_grid_center_pos hw hm)
  obtain ⟨hA, hC, hU, hL⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨-, -, hR, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨hX, hY⟩ := shift_averages_bounded_decreasing h
  obtain ⟨hBt, hOt, hB, hT⟩ := scaled_and_augmented_profiles_bounded h
  obtain ⟨h1, h2, h3, h4⟩ := h.prefixAggregate
  have hO : IsBoundedDecreasingDigitProfile n om := ⟨h1, h2, h3, fun m hm ↦ h4 m ((cutoff_le_total_depth h).trans hm)⟩
  have hρ μ : ρ μ ≤ q := Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hρeq {μ} (hm : μ ∈ I) : ↑(ρ μ) = min μ t :=
    Real.coe_toNNReal _ (le_min (projective_grid_center_pos hw hm).le ht0.le)
  have hρt : Bounded (fun _ ↦ ρ) t :=
    by aesop
  have hρμ μ (hm : μ ∈ I) : (ρ μ : ℝ) ≤ μ := by simp_all
  have hρm := (IsBoundedMeasurableWeight.asymptoticSlope t).1
  have hgap : Bounded gap 1 := by
    intro m μ hm
    obtain ⟨ha, hc, -⟩ := coe hm m
    erw [NNReal.coe_sub (inter m hm).1.1, ha, hc, ShiftedProfileRecurrence.p, add_sub_cancel_left]
    exact (matrix_defect_le_complement (point hm) m).trans (sub_le_self _ (point hm).capped_ratio_nonneg)
  have havg : Bounded (X - Y) 1 := by
    intro m μ hm
    obtain ⟨hx, hy⟩ := coe_shift_averages_eq_pointwise t lam e om m μ
    erw [NNReal.coe_sub (inter m hm).2.2.2.1, hx, hy]
    linarith [shift_average_gap_le_increment (point hm) m]
  have hc : 0 ≤ c := by positivity
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have bnd {f g z} (hz : 0 ≤ z) (hf : Bounded f z) (hg : Bounded g 1) : P f g ≤ z * M := by
    refine (Finset.sum_le_sum fun m _ ↦ (?_ : d (f m) (g m) ≤ z * Real.log p)).trans (by simp; nlinarith)
    rw [← ProjectiveNodeScores.log_digit_measure_real_univ]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun μ ↦ ?_))
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, hz]
    nlinarith [hf m μ hμ, hg m μ hμ, (f m μ).2]
  have err {f g} (hf : Bounded f t) (hg : Bounded g 1) :
      4 * n * c * P f g + δ ≤ t * E := by
    have hm' : 4 * n * c * P f g ≤ 4 * M * c * (t * M) := by grw [bnd ht0.le hf hg, hn]
    dsimp [E]
    nlinarith [hm', mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ht hM2) hδ.le]
  have hDist {f} (hf : Bounded f 1) : c * √(2 * P f f) + δ ≤ E := by
    have hg := bnd zero_le_one hf hf
    have h1 : √(2 * P f f) ≤ 10 * M ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    nlinarith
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
    have hLU : L m μ ≤ U m μ := by grind
    have hg : q * (U m μ - L m μ) ≤ ρ μ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hLU, hq, hu, hl, hρeq hm,
        ← short_scale_mul_ratio_eq_min h (projective_grid_center_pos hw hm)]
      exact mul_le_mul_of_nonneg_left (local_factor_eq_ratio_of_defect_pos (point hm) m hi (by linarith)).2 ht0.le
    simp only [G, min_eq_left hg, ← mul_add, add_tsub_cancel_of_le hLU]
  let u j := bif j then T else U
  let l j := bif j then R else L
  let a j := q • u j
  let b j := q • l j
  let g j m := bif j then ρ else G m
  obtain ⟨η, hη, hfix, hdist, hlift, hnon, hneg, hdef, htest⟩ :=
    exists_fourier_kernel_approximation exteriorLabel hw hN' hA hC (fun m μ hm ↦ (inter m hm).1)
      hE hδ a b g (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun j ↦ bounded_decreasing_profile_smul (by cases j <;> assumption) q)
      (fun
        | false, m => ⟨(measurable_const.mul ((hU.1 m).sub (hL.1 m))).min hρm,
            fun μ hm ↦ by simp [g, G, hρμ μ hm]⟩
        | true, _ => ⟨hρm, hρμ⟩)
      (fun j m μ hm hlt ↦ by
        cases j
        · exact (env hm hlt).le
        · have hi := cutoff hA hlt
          obtain ⟨-, -, hx, ha⟩ := coe hm m
          change q * R m μ + ρ μ ≤ q * T m μ
          simp [T, truncatedUpperRawProfile, hi]
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, hq,
            (hx hi).2.2.2.2, ha hi.le, hρeq hm, ← short_scale_mul_ratio_eq_min h (projective_grid_center_pos hw hm)]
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
        bound)
      (fun _ ↦ Or.inl ⟨q, fun _ μ _ ↦ ⟨hρ μ, by
        simp only [scaledAugmentedProfile, ite_eq_left hn0]
        nlinarith⟩⟩)
  have smulBox {a b} (ha : IsBoundedDecreasingDigitProfile n a)
      (hb : IsBoundedDecreasingDigitProfile n b) {s l r}
      (hf : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s l r) :
      assemblePrimePowerDigitFiltration exteriorLabel n (q • a) l ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (q • b) r = q • (assemblePrimePowerDigitFiltration exteriorLabel n a l ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n b r) := by
    have hu := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hf hE
    rw [assemble_prime_power_smul exteriorLabel ha q hu.joint_uniform_fst,
      assemble_prime_power_smul exteriorLabel hb q hu.snd, smul_box_distrib]
  let J (a b : Profile) := ∑ i ∈ Finset.range n, ∫ μ in I, ((a i μ : ℝ) - b i μ) * μ ∂logDigitMeasure p
  have moment {a b : Profile} (hab : ∀ i μ, μ ∈ I → b i μ ≤ a i μ) :
      J a b = P (a - b) (fun _ ↦ positivePartWeight) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [I, d, digitWeightPairing, ← integral_indicator measurable_set_digit_interval]
      congr 1
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp [restrictToDigitInterval, hμ, positivePartWeight, (projective_grid_center_pos hw hμ).le]
        exact .inl (NNReal.coe_sub (hab i μ hμ)).symm
      · simp [restrictToDigitInterval, hμ]
  have mom := moment (fun m μ hm ↦ (inter m hm).1.1)
  have sliceScale a b : d (q • a) b = t * d a b := by
    simp only [d, digitWeightPairing, ← hq, ← integral_const_mul]
    congr 1
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, mul_assoc]
  have pairScale j : P (a j + b j) C = t * P (u j + l j) C := by
    simp only [P, Finset.mul_sum, ← sliceScale, a, b, ← smul_add, Pi.smul_apply]
  have gapPair j :
      P (b j + g j) gap = t * P (bif j then R else U) gap + (bif j then P (g j) gap else 0) := by
    cases j
    all_goals
      simp only [cond, add_zero, P, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      funext m
      rw [← sliceScale]
    · simp only [d, digitWeightPairing]
      congr 1
      funext μ
      by_cases hm : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem hm, ← NNReal.coe_mul]
        congr 1
        exact mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun hz ↦ env hm (tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hz)))
      · simp [restrictToDigitInterval, hm]
    · change d (q • R m + ρ) _ = _
      simpa only [d, restrict_digit_interval_add] using! digit_weight_pairing_add_left
        (digit_weight_restrict_profile_sub hA hC m) (digit_weight_restrict_profile (bounded_decreasing_profile_smul hR q) m)
        (digit_weight_restrict_of_bounded hρm q hρ)
  let score j := P (a j + b j) C + P (b j + g j) gap - 4 * n * c * P (g j) gap
  have nodes {N : Finset (OnePoint (ZMod p))} {e : _ ↪ _} {z z' : _ → W.M.F} {ξ : FrobeniusFamilyFiltration p W.M} (hz : ∀ v ∈ N, z (e v) = z' (e v)) :
      CompletedFamilyFiltration.divisorDegree (N.map e) z ξ = CompletedFamilyFiltration.divisorDegree (N.map e) z' ξ := by
    simp only [CompletedFamilyFiltration.divisorDegree, Finset.sum_map]
    exact congrArg (· - _) (Finset.sum_congr rfl fun v hv ↦ by rw [hz v hv])
  have hlong := congrArg (· * E) h.long_scale_eq_count_mul_short
  refine ⟨⟨⟨η, hη, hfix, fun s ↦ (hdist s).trans (hDist hgap), hlift, hnon, hneg, hdef⟩,
    ⟨ζ, hζ, hfix', fun s ↦ (hdist' s).trans (hDist havg), hlift', hnon', hneg', hdef'⟩, ?_, ?_, ?_⟩⟩
  · intro s hs l r hf
    have key := htest {s} (by simpa) (fun _ ↦ true) (fun _ ↦ l) (fun _ ↦ r) (by simpa)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · change t * (P (T + R) C + P R gap) - t * E ≤ score true - J A C - δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      linarith! only [err hρt hgap, pairing_capped_weight_gap_eq_linear (p := p) hw h]
    · congr 1
      funext
      bound
  all_goals intro N hN hcard l r hf
  · refine le_trans ?_ ((htest N hN (fun _ ↦ false) l r hf).trans_eq ?_)
    · simp only [Finset.sum_const, hcard, nsmul_eq_mul]
      change _ ≤ k * score false - J A C - k * δ
      dsimp only [score]
      rw [pairScale, gapPair, mom]
      simp 
      linarith! only [hlong, envelope_pairing_eq_shift_pairing (p := p) hw h,
        mul_le_mul_of_nonneg_left (err (f := G)
          (fun _ μ _ ↦ hq ▸ NNReal.coe_le_coe.2 ((min_le_right _ _).trans (hρ μ))) hgap) (Nat.cast_nonneg k)]
    · refine nodes fun v hv ↦ ?_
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
      refine nodes fun v hv ↦ ?_
      simp only [ProjectiveDigit.invFun_prime_field_point_apply, hBq]
      bound



/-- Takes the box sum of the two coordinate filtrations assembled from a common profile. -/
def equalProfilePairFiltration (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  assemblePrimePowerDigitFiltration exteriorLabel n om firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput


/-- Evaluates the scaled error-adjusted node filtration against a Fourier kernel and subtracts the scaled comparison pairing. -/
def nodeFourierScore (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : FrobeniusFamilyFiltration p W.M)
    (s : OnePoint (PrimeFieldClosure p)) (w : FrobeniusFamilyFiltration p W.M) : ℝ :=
  CompletedFamilyFiltration.asymptoticJetPairing s (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) s)) w - t * conePairing β w

section
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem projective_conv_zero_eq_integer_conv {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    projectiveConv p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = integerNodeProjectiveConv p c z 0 := by
  obtain rfl := funext hnd
  unfold integerNodeProjectiveConv
  simp

end

namespace NodeHeightBounds

theorem moved_support_compl_has_finite_support (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : DigitRenamingGroup) :
    (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (tripleTensorSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport :=
  isAdmissibleClass_finiteSupport.move (isAdmissibleClass_finiteSupport.scale (digit_complement_input_admissible _) (by simp_all)) g.2
