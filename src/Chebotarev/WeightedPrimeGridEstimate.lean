module

public import Chebotarev.ReplicatedPrimeWeightBounds
public import Amplification.Galois.IndicatorLiftBootstrap
public import NumberFieldTransfer.Sampling.TowerCapacity
public import Amplification.Windows.InterpolationScales
public import Mathlib
public import PrimeEstimate.TiledWindowSums
public import Amplification.Lifts.ResidueTowerPairings
public import ShuktaDegree.AdelicConstruction
public import Amplification.Lifts.CenteredComparisons
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.WeightedProfileSums
public import DigitFiltration.Equivariance.PrimePowerActions
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Lifts.ShiftedStepProfiles
public import DigitFiltration.Fourier.ShiftEnergy
public import PrimeEstimate.PrimeIntervalMass
public import Amplification.Galois.ThetaWitnesses

/-! Deduces the asymptotic weighted Chebotarev prime grid estimate and controls the error from rounding the scale. -/

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open ShuktaAnalysis.LimitThresholdEstimates ShuktaAnalysis.Field.GaloisShuktaAnalysis.ChebotarevSmoothingBounds

set_option maxHeartbeats 800000 in
/-- Establishes the weighted Chebotarev prime-difference upper bound in terms of log q₀ and error O(ℓ^(2c+8) / m). -/
theorem chebotarev_weighted_prime_diff_le L [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L)
    (hRoutedPresentation : HasEquivariantProfileDecomposition L) (hC : HasAdjustedDegreeBoxEstimate L) (hR : HasLocalDigitIncrementEstimate L) (hPrimeFiberUpperPackage : HasFrobeniusDigitShiftEstimate L) :
    ∃ c c' hLimitPreservesCompatibility cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : ShuktaAnalyticData L) (m : ℕ) (q₀ : Nat.Primes)
      (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, arithmeticFrobeniusShare L σ p * Real.log p *
          (integratedQuarticKernel ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integratedQuarticKernel (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := open Nat Real Finset StepBoxUnion EquivariantLimitData PrimeDifferenceErrorBounds in by
  rcases hRoutedPresentation with ⟨c, c', hc, hExtensionProperty⟩
  rcases global_prime_weighted_ineq L hH hC hR hPrimeFiberUpperPackage with ⟨hLimitPreservesCompatibility, hineq⟩
  rcases projective_pair_exponent_of_grid_lifts L hH with ⟨cH, hMoveCoordEq⟩
  refine ⟨c, c', hLimitPreservesCompatibility, cH, hc, 10 ^ 7 * ((c : ℝ) + hLimitPreservesCompatibility + 1) ^ 2, ?_⟩
  intro w m q0 P σ
  let sc := P.sc
  have hnsc : sc.n = 2 * m := P.n_eq
  let sc1 := P.sc₁
  let g := P.g
  let η := g.η
  let ℓ := P.ℓ
  let mr : ℝ := m
  let cr : ℝ := c
  rcases hExtensionProperty w m ℓ sc sc1 g _ P.main_exponent_le_amplification P.two_le_log_budget hnsc P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.prime_window_end_le_quad_start P.main_scale_capacity P.field_constant_le_scale
    P.log_prime_window_end_le P.log_budget_le_amplification P.log_budget_pow_le_amplification
    P.log_step_le_one_fiftieth P.arity_mul_mesh_sq_le_grid_span P.four_amplified_mass_le_grid_end
    P.amplification_pow_le_scale with
    ⟨k, r, rankProfile, iA, tileEnd, F, idxType, hIndexPos, hkle, hLowerMomentComparison,
      hUpperMomentComparison, hComparisonUpperBound, hRetainedCouplingBound, h1, h0, hAuxiliaryWitnessSpec,
      hThresholdSetsMeasurable, hRestrictedWeightUpperBound, hFa, hRankProfileProductMonotone,
    hProfileBelowThreshold, hsum, hn, hCombinedLogBound⟩
  have hRlo α := (hComparisonUpperBound α).1
  have hRhi α := (hComparisonUpperBound α).2.1
  have hN α := (hComparisonUpperBound α).2.2.1
  have hTiles α := (hComparisonUpperBound α).2.2.2
  let q (Q : Primes) : ℝ := Q
  let d : ℝ := Fintype.card w.D
  have hComparisonInequality := P.two_le_log_budget.trans P.log_budget_le_amplification
  have hβ := g.base_scale_pos
  have hc1 : 1 ≤ cr := one_le_cast.2 hc
  have hm1 : 1 ≤ mr := by linarith only [hComparisonInequality]
  have hm0 := zero_lt_one.trans_le hm1
  rcases amplification_window_and_modulus_bounds P hc with
    ⟨hFirstLowerBound, hFourCutoffLeScale, hZT, hLogCutoffBound, hReferencePrimeLeCutoff, -, -,
      hGridEndExpLeNearPrimeSq, -, -, hStepIndexBound, hComponentModuliLeCommon, hCommonModulusGeOne,
      hBasisCardMulLogModulusLe, -, -, hIndexSideOfCutoff, hEtaMPowLeOne,
    hGridSpacingBound, hMeanAbsBound, hlq, hUniformConstantNonneg, hY⟩
  let β := g.β
  let vr := exp (P.Lp * η)
  have hvr1 : 1 ≤ vr := by linarith only [P.two_le_near_prime_exp]
  let j0 := β * vr
  let wd := j0 * mr ^ c
  let M := mr * wd
  let a := mr ^ 2 * wd
  let Z := (q q0 * mr ^ 2) ^ 2
  let B := ℓ ^ c
  let cm := P.commonModulus
  let N := ⌈8 * (4 * cr) * m⌉₊
  have ha0 : 0 < a := by positivity
  have hRmass α : 0 < r α * a := mul_pos (by linarith only [hRlo α]) ha0
  have hRmassLe α := mul_le_mul_of_nonneg_right (hRhi α) ha0.le
  have hmM : mr * M = a := by dsimp [M, a]; ring
  have : NeZero cm := ⟨Nat.ne_of_gt hCommonModulusGeOne⟩
  let modulusByDepth n := P.componentModulus n - 1
  have hgq n : modulusByDepth n + 1 = P.componentModulus n :=
    Nat.sub_add_cancel (P.component_modulus_pos n)
  have hDigitCardEqComponentModulus n : (↑(modulusByDepth n) + 1 : ℝ) = P.componentModulus n := by
    exact_mod_cast hgq n
  rcases component_modulus_dyadic_and_log_bounds P hc with ⟨hCutoffMem, hLogErrorTermLe, hLogMod⟩

  have tileProjectivePair α : w.HasApproximateProjectivePair sc1 1
      (modulusByDepth (rankProfile α).n + 1) (g.intervalBlockDigitProfile (iA α) (tileEnd α)) := Nonempty.some $ by
    rw [← g.interval_block_box_prefix_aggregate (hTiles α).2.2]
    have lift := hMoveCoordEq w 1 sc1 g P.T'
    simp only [sc1, P.T₁, P.e₁, P.G₁, P.τ₁, P.n₁, P.Y₁, pow_one,
      ShuktaAnalyticData.HasScaledFieldWindow, HasScaledPrimeWindow, P.lo₁, P.ω₁] at lift
    refine lift P.base_scale_le_enlarged P.inv_enlarged_scale_le_error P.enlarged_scale_grid_compatible
      P.enlarged_scale_pow_le_budget P.grid_tolerance_le_inv_enlarged_pow P.inv_grid_base_le_tolerance _ _
      (prefix_aggregate_bounded_decreasing _ ?_) (prefix_aggregate_is_log_grid_step _) (prefix_aggregate_le_one _) ?_ ?_
    · intro i
      exact ite_le_sup 1 0 _
    · simpa only [hgq] using P.enlarged_component_modulus_capacity _ (hN α)
    · rw [hgq]
      exact (mul_le_mul_of_nonneg_left (hLogMod _ (hN α)).2 (cast_nonneg _)).trans hBasisCardMulLogModulusLe
  have JB α : w.HasApproximateProjectivePair sc σ cm
      ((rankProfile α).prefixRankDropProfile (iA α)) := Nonempty.some $ by
    rw [← (rankProfile α).rank_drop_box_prefix_aggregate ((hTiles α).2.1.trans (hTiles α).2.2)]
    refine hMoveCoordEq _ _ _ _ P.T' P.base_scale_le_enlarged P.inv_enlarged_scale_le_error
      P.enlarged_scale_grid_compatible P.enlarged_scale_pow_le_budget P.grid_tolerance_le_inv_enlarged_pow
      P.inv_grid_base_le_tolerance _ _ (prefix_aggregate_bounded_decreasing _ ?_)
      (prefix_aggregate_is_log_grid_step _) (prefix_aggregate_le_one _) ?_ hBasisCardMulLogModulusLe
    · intro i
      rw [hnsc]
      exact (ite_le_sup ..).trans
        (sup_le ((Nat.sub_le ..).trans (((rankProfile α).anti (zero_le i)).trans (hN α))) (zero_le _))
    · rw [hnsc]; exact P.enlarged_common_modulus_capacity
  have hBoxes := hCombinedLogBound 1 σ cm modulusByDepth P.common_modulus_capacity P.log_common_modulus_le
  simp only [hDigitCardEqComponentModulus] at hBoxes
  rcases hBoxes
    (fun α ↦
      let h := P.component_modulus_capacity _ (hN α)
      ⟨h.1, (hgq _).trans_le (hComponentModuliLeCommon _ (hN α)), h.2⟩) tileProjectivePair JB with
    ⟨hIntermediateSubspaceLe, hGroupedBoxOrProfile⟩

  have htA α : tileEnd α < g.K := by
    by_contra! hcon
    have he : β * exp (g.K * η) ≤ β * exp (tileEnd α * η) := by
      gcongr
      exact g.log_step_pos.le
    linarith only [hRmassLe α, he, hRetainedCouplingBound α, P.four_amplified_mass_le_grid_end, ha0]
  have hj : 0 < j0 := by positivity
  have hFourStartLeHeight : 4 * j0 ≤ a :=
    mul_le_mul (by nlinarith only [hComparisonInequality]) (le_mul_of_one_le_right hj.le (one_le_pow₀ hm1))
      hj.le (sq_nonneg _)
  have hD α : DepthProfileBounds (r α) (rankProfile α).n (F α)
      (rankProfile α).limitRankIntegrand m c M j0 vr a (vr * j0) := by
    refine ⟨hRlo α, hRhi α, fun μ h ↦ (hRestrictedWeightUpperBound α μ h).1,
      fun μ h ↦ (hRestrictedWeightUpperBound α μ h).2.trans (min_le_left ..), ?_, hFa α,
      fun μ hμ μ' _ ↦ hRankProfileProductMonotone α μ μ' hμ, hThresholdSetsMeasurable α,
      limit_threshold_antitone _, fun μ ↦ (limit_threshold_nonneg_and_le_rank _ μ).1,
      fun μ ↦ (limit_threshold_nonneg_and_le_rank _ μ).2, ?_,
      fun μ h ↦ hProfileBelowThreshold α μ h.1 h.2, hj, ?_,
      hvr1, le_rfl⟩
    · intro μ h
      rw [mul_comm, ← le_div_iff₀ (hj.trans_le h)]
      exact (hRestrictedWeightUpperBound α μ h).2.trans (min_le_right ..)
    · intro μ h
      apply limit_threshold_eq_zero_above_grid _ (htA α) (h0 α)
      dsimp only [j0] at h
      rw [mul_left_comm] at h
      exact (mul_le_mul_of_nonneg_left hGridEndExpLeNearPrimeSq hβ.le).trans h
    · linarith only [mul_le_mul_of_nonneg_right (hRlo α) ha0.le, hj, hFourStartLeHeight]
  let S := (Icc N ⌊Z⌋₊).subtype Nat.Prime
  have hStridePowerMemSpan Q (hQ : Q ∈ S) : 32 * cr * m ≤ q Q ∧ q Q ≤ Z := by
    simp [S] at hQ
    exact ⟨by linarith only [le_of_ceil_le hQ.1],
      (cast_le.2 hQ.2).trans (floor_le (by positivity))⟩
  let D α Q := depth (F α) (rankProfile α).limitRankIntegrand j0 vr (r α * a / q Q)
  let s α Q := if β / sc.T ≤ D α Q then D α Q else 0
  have hDepth α (Q : Primes) :=
    depth_nonneg_and_le_min (hD α) (div_pos (hRmass α) (cast_pos.2 Q.2.pos))
  have hsRange α Q : 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / q Q := by
    unfold s
    split_ifs
    · refine ⟨(hDepth α Q).1, (hDepth α Q).2.trans ((min_le_left ..).trans ?_)⟩
      rw [← mul_div_assoc, ← mul_assoc, mul_comm mr (r α)]
      gcongr
      exact hRhi α
    · exact ⟨le_rfl, by positivity⟩
  have hStrict α {Q} :=
    sixteen_mul_top_le_prime_mul_height (Q := Q) hc1 hm0 hmM ha0
      (hRhi α) (hAuxiliaryWitnessSpec α).1 (hRetainedCouplingBound α)

  rcases exists_lifted_filtration_of_split P.base_prime_completely_split with ⟨p0, hp0⟩
  have hLogScalePowLe : 0 ≤ B := by have := P.two_le_log_budget; positivity
  have hLogSum := sum_le_sum (s := univ) fun α _ ↦
    mul_le_mul (hRmassLe α) (hLogMod _ (hN α)).2 (log_natCast_nonneg _) (by positivity)
  simp [nsmul_eq_mul] at hLogSum
  have hCost := P.amplified_grid_cost_le_budget
  have hBetaLeNormalizationScale : β ≤ a := by
    linarith only [le_mul_of_one_le_right hβ.le hvr1, hFourStartLeHeight, hβ]
  have hT1 : 1 ≤ sc.T := by linarith only [sc.hundred_le_scale]
  have hI := hineq w sc sc1 g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁
    P.aux_exponent_scale_capacity P.inv_scale_le_eta σ q0 p0 hp0 P.base_prime_completely_split P.base_prime_le_T
    _ (by simpa using hkle.trans P.amplification_pow_le_scale)
    _ rankProfile iA tileEnd P.constraint_height_mono P.exp_width_le_prime_mul_gap hTiles h1 h0
    (fun α ↦ (hN α).trans_eq hnsc.symm) P.Qs (fun Q hQ ↦ by
      rcases P.aux_primes_mem_quad_window Q hQ with ⟨hlo, hhi⟩
      refine ⟨P.aux_primes_discr_coprime Q hQ, ?_, hhi.trans hFourCutoffLeScale, fun α ↦ ?_⟩
      · rintro rfl
        exact hlo.not_ge hReferencePrimeLeCutoff
      · have h := hStrict α (P.aux_prime_window_start_ge.trans hlo.le)
        linarith only [h, hRetainedCouplingBound α, hRmass α])
    _ _ _ _ cm (d * (m * ℓ ^ 2))
    (fun α ↦ by rw [hgq, P.component_modulus_factorization, P.aux_modulus_eq_prime_prod])
    (fun α ↦ by rw [hgq]; exact hCutoffMem _ (hN α))
    (fun α ↦ by push_cast; exact P.tower_factor_lower_bound _ (hN α))
    (by rw [P.first_multiplier_eq_ceil_pow]; exact le_ceil _)
    (by rw [hnsc, ← P.aux_modulus_eq_prime_prod]; exact P.aux_prime_product_lower_bound)
    (mul_le_mul_of_nonneg_left P.log_common_modulus_le (by positivity)) P.basis_card_mul_log_budget_le_scale
    tileProjectivePair JB _ _ _ _ hIntermediateSubspaceLe hGroupedBoxOrProfile (one_le_pow₀ hm1)
    (by rw [← pow_mul]; exact P.amplification_pow_le_grid_base) (by
      nlinarith only [hkle, hLogSum, hCost, show 0 ≤ 2 * a * Real.log cm + a * B by positivity,
        show 0 ≤ mr ^ c' * (mr * M * B) by positivity]) (by
      nlinarith only [hkle, hCost, show 0 ≤ mr * M * B by positivity,
        show 0 ≤ 2 * mr ^ c' * a * Real.log cm + mr ^ c' * a * B by positivity]) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hm1)) _ (fun p hp ↦ by
      rcases (mem_frobenius_lifts σ S p).1 hp with ⟨hpS, hfr⟩
      rcases hStridePowerMemSpan _ hpS with ⟨h32, hz⟩
      refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [hz, hFirstLowerBound]) _).trans
        P.aux_window_power_le_scale, fun α ↦ hStrict α h32, fun hmem ↦ ?_⟩
      · nlinarith only [P.field_constant_le_scale, P.log_budget_le_amplification, hc1, hm0, h32]
      · exact (P.aux_primes_mem_quad_window _ hmem).1.not_ge hz)
    _ _ (fun α p ↦ by
      unfold s
      split_ifs with h
      · exact .inr ⟨h, (hDepth α p.1.P).2.trans ((min_le_right ..).trans P.depth_le)⟩
      · exact .inl rfl)
    (fun α p ↦ (hsRange α p.1.P).2) (fun _ ↦ by positivity) _ (by
      linarith only [div_le_self hβ.le hT1, hBetaLeNormalizationScale, ha0])
    P.twice_amplified_mass_le_scale (fun α ↦ (hRetainedCouplingBound α).symm.le.trans (hRmassLe α))
  simp only [← hRetainedCouplingBound, Fintype.card_fin, ← P.aux_modulus_eq_prime_prod] at hI

  have hg1 (Q : Primes) (hQ : Q ∈ S) :=
    kernel_diff_le_sum_valuation_pairings rankProfile iA tileEnd P.constraint_height_mono hTiles h1 h0
      hD rfl rfl hRetainedCouplingBound (by positivity) hm0 rfl
      ((div_nonneg hm0.le hLogScalePowLe).trans hLowerMomentComparison)
      (index_mul_start_div_scaled_start_le hc hComparisonInequality hj hUpperMomentComparison) hLogScalePowLe
      (by simpa using fun μ h ↦ (hsum μ h).1)
      (by simpa using fun μ h ↦ (hsum μ h).2)
      (by simpa using hn)
      {Q} (fun Q' hQ' α ↦ by
        rw [mem_singleton.1 hQ']
        calc 4 * (r α * a) / q Q ≤ 8 * a / (8 * cr * mr) :=
              div_le_div₀ (by positivity) (by linarith only [hRmassLe α])
                (by positivity) (by
                  nlinarith only [(hStridePowerMemSpan Q hQ).1, hc1, hm0])
          _ = M / cr := by rw [← hmM]; field_simp
          _ ≤ _ := (hAuxiliaryWitnessSpec α).1)
      (div_nonneg hβ.le (zero_le_one.trans hT1)) s
      (fun α Q' _ ↦ by
        unfold s; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  simp only [sum_singleton, Fintype.card_fin] at hg1

  have hSubgradBound (Q : Primes) := arithmetic_frobenius_share_bounds σ Q
  rcases sum_log_prime_interval_bounds N hFirstLowerBound with ⟨hSumEquality, hEnlargedRangeLe⟩
  have hWeight (Q : Primes) :=
    mul_le_of_le_one_left (log_natCast_nonneg Q) (hSubgradBound Q).2
  have hHeight := fun α ↦ And.intro (show 0 ≤ β * exp (iA α * η) by positivity) $
    (hAuxiliaryWitnessSpec α).2.trans_eq (by rw [← hmM]; field_simp : cr * M = cr * a / mr)
  refine (weighted_prime_difference_error_le hc hIndexPos P.two_le_log_budget P.log_budget_le_amplification hLowerMomentComparison ha0 hβ hBetaLeNormalizationScale hStepIndexBound
    (fun α ↦ ⟨hRlo α, hRhi α⟩) (fun α ↦ ⟨by positivity, by exact_mod_cast hN α⟩) hn
    hHeight hHeight
    hsRange hSubgradBound g.log_step_pos.le hEtaMPowLeOne (by positivity) hGridSpacingBound (by positivity) hMeanAbsBound
    (one_le_cast.2 $ by rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos) (log_natCast_nonneg q0) hlq
    (by positivity) hUniformConstantNonneg P.field_constant_le_scale (log_natCast_nonneg P.N₀) hIndexSideOfCutoff
    ((sum_le_sum fun Q _ ↦ hWeight Q).trans (hSumEquality.trans (by gcongr)))
    ((sum_le_sum fun Q _ ↦
      div_le_div_of_nonneg_right (hWeight Q) (cast_nonneg _)).trans (hEnlargedRangeLe.trans (by gcongr)))
    (add_le_add_left
      (sum_le_sum fun α _ ↦
        mul_le_mul_of_nonneg_left (hLogErrorTermLe _ (hN α)) (hRmass α).le)
      (k * a * B))
    (show (k : ℝ) * m * M * B ≤ _ by rw [mul_assoc _ mr M, hmM]) ?_
    (prime_kernel_sum_le_large_prime_sum (c := 4 * cr)
      (by positivity) hm1 (by positivity) (arithmetic_frobenius_share_bounds σ)) hY).trans
    (le_of_eq (by ring))

  have hF := sum_lifted_prime_weights_eq_share w σ S
  refine le_trans ?_ $ hI.trans $ add_le_add (add_le_add le_rfl ?_) le_rfl
  · erw [← hF, ← hF, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hQ := ((mem_frobenius_lifts σ S p).1 hp).1
    rw [Ext.normalizedPrimeLogWeight, div_eq_mul_inv (log (q p.1.P))]
    linarith only [mul_le_mul_of_nonneg_right (hg1 _ hQ) (show 0 ≤ d⁻¹ by positivity)]
  · erw [← hF]
    push_cast [hnsc]
    have hl := P.aux_modulus_window_capacity
    gcongr
    unfold Ext.normalizedPrimeLogWeight
    positivity

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open Real
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

open Finset in
/-- The weighted prime kernel difference changes by at most an explicit inverse square root error when rounding the first scale to a square. -/
theorem prime_kernel_diff_le_rounded_scale {x x' Z} {m : ℕ} {sh : ℕ → ℝ} (hSubgradBound : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (hMappedStepMeasurable : √x ≤ m) (hms : (m : ℝ) < √x + 1) (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integratedQuarticKernel (x / p) / x - integratedQuarticKernel (x' / p) / x') ≤
      ∑ p ∈ Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integratedQuarticKernel ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integratedQuarticKernel (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have hConjugatedMem := sum_prime_normalized_kernel_diff_le (κ := integratedQuarticKernel)
    (fun y₀ y₁ h₀ h₁ ↦ normalized_quartic_log_lipschitz h₀ h₁) hx0 hlo hhi integerNodeProjectiveConv
  rw [sum_prime_filter_Iic_eq_Ioc, sum_prime_filter_Iic_eq_Ioc, ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun p _ ↦ ?_) hConjugatedMem
  have hl := log_natCast_nonneg p
  obtain ⟨hPrimeShareComponentNonneg, hSmallUpper⟩ := hSubgradBound p
  set A := integratedQuarticKernel (x / p) / x
  set B := integratedQuarticKernel ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := integratedQuarticKernel (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy hPrimeShareComponentNonneg
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right hSmallUpper hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

open Real Filter

open Fintype in
/-- Proves that the cardinality of the integral-basis index type w.D equals |Gal(L/ℚ)|. -/
theorem card_basis_eq_card_galois {L} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) :
    (card w.D : ℝ) = card (L ≃ₐ[ℚ] L) := by
  have h1 := Module.finrank_eq_card_basis w.ω
  rw [NumberField.RingOfIntegers.rank] at h1
  have h2 := IsGalois.card_aut_eq_finrank ℚ L
  rw [card_eq_nat_card (α := L ≃ₐ[ℚ] L), h2, ← h1]

/-- Establishes the asymptotic Chebotarev prime-difference estimate HasPrimeGridEstimateFromDigitLifts L for a Galois number field L. -/
theorem chebotarev_asymptotic_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasPrimeGridEstimateFromDigitLifts L := by
  unfold HasPrimeGridEstimateFromDigitLifts HasTruncatedPrimeGridEstimate
  intro hW hH hRoutedPresentation hC hR hPrimeFiberUpperPackage δ hδ hδ2
  obtain ⟨c, c', hLimitPreservesCompatibility, cH, hc, C, hSplitALeS⟩ := chebotarev_weighted_prime_diff_le L hH hRoutedPresentation hC hR hPrimeFiberUpperPackage
  obtain ⟨A, hA1, hP⟩ := exists_prime_amplification_parameters L hW c c' hLimitPreservesCompatibility cH hc
  refine ⟨(A : ℝ), by exact_mod_cast hA1, fun B ↦ ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hD
  have hb : 0 < 1 / 2 - δ := by linarith
  have log_node_abs_le_sq := (isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).bound one_pos
  have h12 := (tendsto_rpow_atTop hb).eventually_ge_atTop 12
  have hSecondIndexLeA2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (2 * A - 1))
  refine ⟨|C| * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [log_node_abs_le_sq, h12, hSecondIndexLeA2, eventually_ge_atTop (max (exp 1) ((m₀ : ℝ) ^ 2)),
    eventually_ge_atTop (4 : ℝ)] with x hxl hx12 hScaleEventuallyGeFour hx hPowFourLe
  intro q hq hShiftDataOrModulusBound hModulusFactorRel σ
  have he1 := le_trans (le_max_left _ _) hx
  have hThresholdSqLeScale := le_trans (le_max_right _ _) hx
  have hx1 := le_trans (one_le_exp zero_le_one) he1
  have hx0 : 0 < x := by linarith
  have hLogScaleGeOne : 1 ≤ log x := by rw [le_log_iff_exp_le hx0]; exact he1
  have hs0 := sqrt_nonneg x
  have hs1 := one_le_sqrt.mpr hx1
  have hxx := mul_self_sqrt hx0.le
  have hsr := sqrt_eq_rpow x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have hMappedStepMeasurable := hm ▸ Nat.le_ceil _
  have hms := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hComplexSumBound : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hPowFourLe
  have hLinearFormulaBound : (m : ℝ) ≤ x := by nlinarith
  have hRoundedIndexLeTwiceSqrt : (m : ℝ) ≤ 2 * √x := by linarith
  have hXLeMeshSq : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have hRoundedIndexGeThreshold : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt hThresholdSqLeScale
    exact_mod_cast h.trans hMappedStepMeasurable
  have hqp := hq.1
  let q₀ : Nat.Primes := ⟨q, hqp⟩
  have hq₀ : ((q₀ : ℕ) : ℝ) = (q : ℝ) := rfl
  have hUpperEndpoint : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hScalarSignOrAnnihilation : (0 : ℝ) ≤ q := by linarith
  have hxA : x ^ (A : ℝ) = √x ^ (2 * A) := by
    rw [rpow_natCast, pow_mul, sq_sqrt hx0.le]
  have hlo : (m : ℝ) ^ (2 * A - 1) ≤ q₀ := by
    rw [hq₀]
    refine le_trans ?_ (le_trans (le_of_eq hxA.symm) hShiftDataOrModulusBound)
    have hA' : 2 * A = (2 * A - 1) + 1 := by omega
    calc (m : ℝ) ^ (2 * A - 1) ≤ (2 * √x) ^ (2 * A - 1) := pow_le_pow_left₀ hm0.le hRoundedIndexLeTwiceSqrt _
      _ = (2 : ℝ) ^ (2 * A - 1) * √x ^ (2 * A - 1) := mul_pow _ _ _
      _ ≤ √x * √x ^ (2 * A - 1) :=
          mul_le_mul_of_nonneg_right (hsr ▸ hScaleEventuallyGeFour) (pow_nonneg hs0 _)
      _ = √x ^ (2 * A) := by rw [← pow_succ', ← hA']
  have hxB : x ^ B ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by
    calc x ^ B ≤ x ^ ((⌈B⌉₊ : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil B)
      _ = x ^ ⌈B⌉₊ := rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ 2) ^ ⌈B⌉₊ := pow_le_pow_left₀ hx0.le hXLeMeshSq _
      _ = (m : ℝ) ^ (2 * ⌈B⌉₊) := (pow_mul _ _ _).symm
  have hhi : (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by rw [hq₀]; exact hModulusFactorRel.trans hxB
  obtain ⟨w, P, hChosenParameterLogBound⟩ := hm₀ m hRoundedIndexGeThreshold q₀ hq hlo hhi
  have hw1 := P.near_prime_exp_window.1
  have hCompanionIdentity := P.near_prime_exp_window.2
  have hxd : x * x ^ (-δ) = x ^ (1 / 2 - δ) * √x := by
    rw [hsr, ← rpow_add hx0, show (1 : ℝ) / 2 - δ + 1 / 2 = 1 + -δ by ring, rpow_add hx0, rpow_one]
  have hTerminalRelation : (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 6 * m) := by
    field_simp
  have h4 : (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 4 * m) := by
    field_simp
  have hSquaredSizeComparison : ((m : ℝ) - √x) * ((m : ℝ) + √x) ≤ 1 * ((m : ℝ) + √x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hProductDimensionBound : (m : ℝ) ^ 2 - 4 * m ≤ x := by nlinarith
  have hDimensionLeSixRadius : x - x * x ^ (-δ) ≤ (m : ℝ) ^ 2 - 6 * m := by
    rw [hxd]
    have hSqrtErrorLeScalePower := mul_le_mul_of_nonneg_right hx12 hs0
    linarith
  have hOriginalCutoffLeRoundedCutoff :=
    pow_le_pow_left₀ (mul_nonneg hScalarSignOrAnnihilation hx0.le) (mul_le_mul_of_nonneg_left hXLeMeshSq hScalarSignOrAnnihilation) 2
  refine ⟨((q : ℝ) * (m : ℝ) ^ 2) ^ 2, hOriginalCutoffLeRoundedCutoff, exp (P.Lp * P.g.η) * (m : ℝ) ^ 2, ?_, ?_, ?_⟩
  · calc (q : ℝ) * x * (1 - x ^ (-δ)) = q * (x - x * x ^ (-δ)) := by ring
      _ ≤ q * ((m : ℝ) ^ 2 - 6 * m) := mul_le_mul_of_nonneg_left hDimensionLeSixRadius hScalarSignOrAnnihilation
      _ = (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 := hTerminalRelation.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  · calc exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCompanionIdentity (sq_nonneg _)
      _ = q * ((m : ℝ) ^ 2 - 4 * m) := h4
      _ ≤ q * x := mul_le_mul_of_nonneg_left hProductDimensionBound hScalarSignOrAnnihilation
  have hSubgradBound : ∀ p, 0 ≤ arithmeticFrobeniusShare L σ p ∧ arithmeticFrobeniusShare L σ p ≤ 1 := fun p ↦
    ⟨(arith_frob_share_distribution L).1 σ p,
      le_trans (Finset.single_le_sum (fun c _ ↦ (arith_frob_share_distribution L).1 c p) (Finset.mem_univ σ))
        ((arith_frob_share_distribution L).2.1 p)⟩
  have hFirstLowerBound : 1 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ (q : ℝ) * (m : ℝ) ^ 2 := mul_le_mul hUpperEndpoint (one_le_pow₀ hm1) zero_le_one hScalarSignOrAnnihilation
    exact one_le_pow₀ h1
  have hConjugatedMem := prime_kernel_diff_le_rounded_scale (x' := exp (P.Lp * P.g.η) * (m : ℝ) ^ 2) hSubgradBound hx1 hMappedStepMeasurable hms hFirstLowerBound
  have hat : ∑ p ∈ Finset.Iic ⌊((q : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, arithmeticFrobeniusShare L σ p * log p *
          (integratedQuarticKernel ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integratedQuarticKernel (exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * log q + C * P.ℓ ^ (2 * c + 8) / m := hSplitALeS w m q₀ P σ
  rw [card_basis_eq_card_galois w] at hat
  have hLogTwoLeMajorant : 2 ≤ P.ℓ := P.two_le_log_budget
  have hLogErrorPowerNonneg : 0 ≤ P.ℓ ^ (2 * c + 8) := pow_nonneg (by linarith) _
  have hParameterLogLeLogCutoff : P.ℓ ≤ |D| * log x :=
    hChosenParameterLogBound.trans (mul_le_mul (le_abs_self D) (log_le_log hm0 hLinearFormulaBound) (log_nonneg hm1) (abs_nonneg D))
  have hL : log x ^ (2 * c + 8) ≤ x ^ (1 / 2 - δ) := by
    have hRatioLogPos : 0 ≤ log x := by linarith
    rw [rpow_natCast, norm_eq_abs, norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg hRatioLogPos _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have hPowerOrMembershipBound : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 8) ≤ (|D| * log x) ^ (2 * c + 8) := pow_le_pow_left₀ (by linarith) hParameterLogLeLogCutoff _
      _ = |D| ^ (2 * c + 8) * log x ^ (2 * c + 8) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hsplit : ∀ a : ℝ, a * x ^ (1 / 2 - δ) / √x = a * x ^ (-δ) := by
    intro a
    rw [hsr, mul_div_assoc, ← rpow_sub hx0, show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
  have hArgumentRePos : 0 < √x := by linarith
  have hRealTermsNonneg : C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by
    calc C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * P.ℓ ^ (2 * c + 8) / √x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLogErrorPowerNonneg) hm0.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) hLogErrorPowerNonneg) hArgumentRePos hMappedStepMeasurable)
      _ ≤ |C| * (|D| ^ (2 * c + 8) * x ^ (1 / 2 - δ)) / √x := by gcongr
      _ = |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by rw [← mul_assoc, hsplit]
  have hqm : (q : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := hModulusFactorRel.trans hxB
  have hLogRoundedCutoffLe : log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ (4 * ⌈B⌉₊ + 4) * log x := by
    have hFiberCardinalityBound : ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by
      calc ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) ^ (2 * ⌈B⌉₊) * (m : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg _)) 2
        _ = (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by ring
    calc log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ log ((m : ℝ) ^ (4 * ⌈B⌉₊ + 4)) :=
          log_le_log (by linarith) hFiberCardinalityBound
      _ = (4 * ⌈B⌉₊ + 4) * log m := by rw [log_pow]; push_cast; ring
      _ ≤ (4 * ⌈B⌉₊ + 4) * log x := mul_le_mul_of_nonneg_left (log_le_log hm0 hLinearFormulaBound) (by positivity)
  have hLogScaleLeDecayPower : log x ≤ x ^ (1 / 2 - δ) := (le_self_pow₀ hLogScaleGeOne (by omega)).trans hL
  have hComplexTermsNonneg : 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := by
    calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
          24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) / √x := by
          refine div_le_div_of_nonneg_right ?_ hs0
          have hB0 : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
          have hb' : (8 * (⌈B⌉₊ : ℝ) + 10) * log x = 2 * ((4 * ⌈B⌉₊ + 4) * log x) + 2 * log x := by ring
          have ha : 2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2 ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * log x := by
            rw [hb']
            linarith
          have hb2 : (8 * (⌈B⌉₊ : ℝ) + 10) * log x ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_left hLogScaleLeDecayPower (by positivity)
          calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) ≤
                24 * ((8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ)) := by linarith
            _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) := by ring
      _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := hsplit _
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
