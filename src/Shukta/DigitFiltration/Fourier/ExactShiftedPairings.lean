module


public import Shukta.DigitFiltration.Analysis.CenteredComparisons
public import Shukta.DigitFiltration.Analysis.ResidueTowerPairings
public import Shukta.DigitFiltration.Analysis.ShiftedStepProfiles
public import Shukta.DigitFiltration.Analysis.DerivativeLowerBounds
public import Shukta.DigitFiltration.Analysis.PairedProfileSymmetry
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticTiles
public import Shukta.DigitFiltration.Analysis.TrimmedWeights
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing
/-! Bounds the projective pairing of a shifted pair-profile convolution in the zero-error case using the excess gap valuation. -/

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  ProjectiveAssemblySupport ProjectiveDerivativeLowerBound CompletedFamilyFiltration
  Finset Function BinomialFiltrationBounds Set Real NNReal

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : DigitSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

/-- Projective lift of the two-profile prime-power digit filtrations convolved with a fixed base filtration. -/
def shiftedPairProfileConv (S : FiltrationMatrixInput D) n (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  primePointComplexFourierKernel N fun w ↦ projectiveDigitPair S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

/-- Sum over digit levels of the log-digit integral of the restricted excess gap profile. -/
def excessGapTotalValuation (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) a c :=
  ∑ m ∈ range n, digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N (a - c) m))

/-- Lower-bounds the projective pairing of a shifted pair-profile convolution when the approximation error vanishes. -/
theorem pair_conv_pairing_ge_of_zero_err (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hExcessErrorZero : fourierProfileEnergyGap p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) (hy₀ : IsNonpositiveOnFixedPoints y₀ ∧ IsFixedOverVariable Z y₀) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') t {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * totalValuation p n (lowerFourierDigitProfile N a c) +
        ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) +
        N.card * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ - 3 * t * excessGapTotalValuation p n N a c / (N.card - 2) ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (shiftedPairProfileConv S n N a c y₀ E₁ E₂) := by
  choose K lowerBound using
    exists_const_projPairing_approx_lower S hW ha hc hac hk hE statusFlagWeight hF t hZ'
  unfold shiftedPairProfileConv excessGapTotalValuation ProjectiveDerivativeLowerBound.restrictedProfileDiffSum at *
  setm _ ≤ asymptoticJetPairing ?s ?x (primePointComplexFourierKernel N ?input)
  have fixed w := const (w ∈ N) hy₀.2

  -- Prove the bound for positive δ first. The final change of goal determines the error function.
  refine' le_of_sub_nonpos $ le_trans (ge_of_tendsto (_ : ContinuousWithinAt _ (Ioi 0) (0 : ℝ)) _) _
  rotate_left 2
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT zero_lt_one] with δ pos ⟨nonneg, small⟩
  choose ι finite U a' c' meas disj cover narrow profiles interleave near _ linear _ using
    exists_piecewise_linear_gap_approx hW ha hc hac pos Empty.elim nofun
  choose ha' hc' using id profiles
  choose γ φ tailZero residual gap hfin eval energy using
    exists_piecewise_projective_decomp S hW ha' hc' interleave hk hE meas disj cover
      (fun w _ ↦ linear w) integerNodeProjectiveConv fixed
  choose cellFin _ _ cellBound using
    assembled_cell_kernel_properties S hW hk hE meas disj (cover ▸ subset_iUnion U) γ tailZero residual

  -- Apply the same objective bound before and after inserting the test point.
  have obj M z := objective_add_le_box M z cellFin (prime_point_complex_kernel_properties N fun _ ↦ y₀).fin
  grewrite [← cellBound] at obj
  specialize energy v
  rewrite [← eval, norm_completed_filtration_eval] at energy
  have := le_trans energy (obj ..)
  setm _ ≤ divisorDegree ?M ?z ?trial using this
  classical
  have inserted := obj (insert s M) (update z s x)
  simp +zetaDelta [statusFlagWeight, filtration_objective_insert, mul_add, sum_add_distrib,
    projLift_const_eq_constantLift, pairing_const_family_eq_inner] at inserted

  have support := projective_limit_is_objective_support p M z
  have := support.two_objective_sub_norm_sq_le hfin
  have := (prime_point_complex_kernel_properties N input).dist_le_of_near_minimizers support
  simp [z] at this
  grewrite [dist_comm, sum_dist_pairDigit_conv_le] at this
  specialize @lowerBound ..
  -- Match the cell hypotheses first so that Lean infers both profiles in the correct order.
  rotate_left 10
  assumption'
  setm dist ?approx ?kernel ≤ ?q using this

  -- Zero energy gap identifies the exact fiber. The trial fiber is within 3q of it.
  have := half_norm_sq_sub_le_of_dist (y := trial.evaluationFiber s)
      (le_trans (dist_triple_fiber_scaled_le approx kernel s) this) $ by
    have := dist_sq_fourierKernel_pairDigit_le S hW ha hc hac hk hE integerNodeProjectiveConv fixed v
    simp [hExcessErrorZero] at this
    grw [dist_comm, prime_point_complex_kernel_eval, this, eval, dist_box_same_right_le,
      dist_combinedPairDigit_le_of_pointwise]
    -- Use the pointwise approximation to fix the tolerance δ.
    rotate_right
    assumption'
    ring_nf!
    gcongr
    norm_num
  simp [norm_completed_filtration_eval, div_le_iff₀, ← projLift_const_eq_constantLift] at this inserted
  setm _ ≤ ?R + _ using this
  have : dist trial approx ≤ √R := le_sqrt_of_sq_le $ by linarith
  change _ ≤ K * δ + R + radialNorm x * (√R + q)
  nlinarith [radial_norm_nonneg x, dist_triangle trial approx kernel,
    completed_pairing_sub_le_family_dist trial kernel s x]
  simp
  fun_prop

end ShuktaAnalysis.Cone
