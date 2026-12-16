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

@[expose] public section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open LimitThresholdEstimates ChebotarevSmoothingBounds Real Finset Filter

/-- Establishes the weighted Chebotarev prime-difference upper bound in terms of log q₀ and error O(ℓ^(2c+8) / m). -/
theorem chebotarev_weighted_prime_diff_le L [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L)
    (hRoutedPresentation : HasEquivariantProfileDecomposition L) (hC : HasAdjustedDegreeBoxEstimate L) (hR : HasLocalDigitIncrementEstimate L) (hPrimeFiberUpperPackage : HasFrobeniusDigitShiftEstimate L) :
    ∃ c c' hLimitPreservesCompatibility cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ShuktaAnalyticData L) m q₀ (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀) σ,
      ∑ p ∈ Iic ⌊((q₀ : ℝ) * m ^ 2) ^ 2⌋₊ with p.Prime, arithmeticFrobeniusShare L σ p * log p *
          (integratedQuarticKernel (m ^ 2 / p) / m ^ 2 -
            integratedQuarticKernel (exp (P.Lp * P.g.η) * m ^ 2 / p) / (exp (P.Lp * P.g.η) * m ^ 2)) ≤
        4 / Fintype.card w.D * log q₀ + C * P.ℓ ^ (2 * c + 8) / m := open Nat StepBoxUnion EquivariantLimitData PrimeDifferenceErrorBounds in by
  rcases hRoutedPresentation with ⟨c, c', hc, hExtensionProperty⟩
  rcases global_prime_weighted_ineq L hH hC hR hPrimeFiberUpperPackage with ⟨hLimitPreservesCompatibility, hineq⟩
  rcases projective_pair_exponent_of_grid_lifts L hH with ⟨cH, hMoveCoordEq⟩
  refine ⟨c, c', hLimitPreservesCompatibility, cH, hc, 10 ^ 7 * ((c : ℝ) + hLimitPreservesCompatibility + 1) ^ 2, by positivity, ?_⟩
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
  choose hRlo hRhi hN hTiles using hComparisonUpperBound
  choose hW1 hW2 using hRestrictedWeightUpperBound
  choose hs1 hs2 using hsum
  choose hAW1 hAW2 using hAuxiliaryWitnessSpec
  let q (Q : Primes) : ℝ := Q
  let d : ℝ := Fintype.card w.D
  have hComparisonInequality := P.two_le_log_budget.trans P.log_budget_le_amplification
  have hβ := g.base_scale_pos
  have hc1 : 1 ≤ cr := by bound
  have hm1 : 1 ≤ mr := by linarith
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
  have hmM : mr * M = a := by linarith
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
    · rw [hnsc]
      exact P.enlarged_common_modulus_capacity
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
    refine ⟨hRlo α, hRhi α, hW1 α,
      fun μ h ↦ (hW2 α μ h).trans (min_le_left ..), ?_, hFa α,
      fun μ hμ μ' _ ↦ hRankProfileProductMonotone α μ μ' hμ, hThresholdSetsMeasurable α,
      limit_threshold_antitone _, fun μ ↦ (limit_threshold_nonneg_and_le_rank _ μ).1,
      fun μ ↦ (limit_threshold_nonneg_and_le_rank _ μ).2, ?_,
      fun μ h ↦ hProfileBelowThreshold α μ h.1 h.2, hj, ?_,
      hvr1, le_rfl⟩
    · intro μ h
      rw [mul_comm, ← le_div_iff₀ (hj.trans_le h)]
      exact (hW2 α μ h).trans (min_le_right ..)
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
      bound
    bound
  have hStrict α {Q} :=
    sixteen_mul_top_le_prime_mul_height (Q := Q) hc1 hm0 hmM ha0
      (hRhi α) (hAW1 α) (hRetainedCouplingBound α)

  rcases exists_lifted_filtration_of_split P.base_prime_completely_split with ⟨p0, hp0⟩
  have hLogScalePowLe : 0 ≤ B := by have := P.two_le_log_budget
                                    positivity
  have hLogSum := sum_le_sum (s := univ) fun α _ ↦
    mul_le_mul (hRmassLe α) (hLogMod _ (hN α)).2 (log_natCast_nonneg _) (by positivity)
  simp [nsmul_eq_mul] at hLogSum
  have hCost := P.amplified_grid_cost_le_budget
  have hBetaLeNormalizationScale : β ≤ a := by
    linarith only [le_mul_of_one_le_right hβ.le hvr1, hFourStartLeHeight, hβ]
  have hT1 : 1 ≤ sc.T := by linarith
  have hI := hineq w sc sc1 g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁
    P.aux_exponent_scale_capacity P.inv_scale_le_eta σ q0 p0 hp0 P.base_prime_completely_split P.base_prime_le_T
    _ (by simpa using hkle.trans P.amplification_pow_le_scale)
    _ rankProfile iA tileEnd P.constraint_height_mono P.exp_width_le_prime_mul_gap hTiles h1 h0
    (fun α ↦ (hN α).trans_eq hnsc.symm) P.Qs (fun Q hQ ↦ by
      rcases P.aux_primes_mem_quad_window Q hQ with ⟨hlo, hhi⟩
      refine ⟨P.aux_primes_discr_coprime Q hQ, ?_, hhi.trans hFourCutoffLeScale, fun α ↦ ?_⟩
      · bound
      · have h := hStrict α (P.aux_prime_window_start_ge.trans hlo.le)
        linarith only [h, hRetainedCouplingBound α, hRmass α])
    _ _ _ _ cm (d * (m * ℓ ^ 2))
    (fun α ↦ by rw [hgq, P.component_modulus_factorization, P.aux_modulus_eq_prime_prod])
    (fun α ↦ by rw [hgq]
                exact hCutoffMem _ (hN α))
    (fun α ↦ by push_cast
                exact P.tower_factor_lower_bound _ (hN α))
    (by rw [P.first_multiplier_eq_ceil_pow]
        bound)
    (by rw [hnsc, ← P.aux_modulus_eq_prime_prod]
        exact P.aux_prime_product_lower_bound)
    (mul_le_mul_of_nonneg_left P.log_common_modulus_le (by positivity)) P.basis_card_mul_log_budget_le_scale
    tileProjectivePair JB _ _ _ _ hIntermediateSubspaceLe hGroupedBoxOrProfile (one_le_pow₀ hm1)
    (by rw [← pow_mul]
        exact P.amplification_pow_le_grid_base) (by
      nlinarith only [hkle, hLogSum, hCost, show 0 ≤ 2 * a * Real.log cm + a * B by positivity,
        show 0 ≤ mr ^ c' * (mr * M * B) by positivity]) (by
      nlinarith only [hkle, hCost, show 0 ≤ mr * M * B by positivity,
        show 0 ≤ 2 * mr ^ c' * a * Real.log cm + mr ^ c' * a * B by positivity]) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hm1)) _ (fun p hp ↦ by
      rcases (mem_frobenius_lifts σ S p).1 hp with ⟨hpS, hfr⟩
      rcases hStridePowerMemSpan _ hpS with ⟨h32, hz⟩
      refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        P.aux_window_power_le_scale, fun α ↦ hStrict α h32, fun hmem ↦ ?_⟩
      · nlinarith only [P.field_constant_le_scale, P.log_budget_le_amplification, hc1, hm0, h32]
      · exact (P.aux_primes_mem_quad_window _ hmem).1.not_ge hz)
    _ _ (fun α p ↦ by
      unfold s
      split_ifs with h
      · exact .inr ⟨h, (hDepth α p.1.P).2.trans ((min_le_right ..).trans P.depth_le)⟩
      simp)
    (fun α p ↦ (hsRange α p.1.P).2) (fun _ ↦ by positivity) _ (by
      linarith only [div_le_self hβ.le hT1, hBetaLeNormalizationScale, ha0])
    P.twice_amplified_mass_le_scale (fun α ↦ (hRetainedCouplingBound α).symm.le.trans (hRmassLe α))
  simp only [← hRetainedCouplingBound, Fintype.card_fin, ← P.aux_modulus_eq_prime_prod] at hI

  have hg1 (Q : Primes) (hQ : Q ∈ S) :=
    kernel_diff_le_sum_valuation_pairings rankProfile iA tileEnd P.constraint_height_mono hTiles h1 h0
      hD rfl rfl hRetainedCouplingBound (by positivity) hm0 rfl
      ((div_nonneg hm0.le hLogScalePowLe).trans hLowerMomentComparison)
      (index_mul_start_div_scaled_start_le hc hComparisonInequality hj hUpperMomentComparison) hLogScalePowLe
      (by simpa using hs1)
      (by simpa using hs2)
      (by simpa)
      {Q} (fun Q' hQ' α ↦ by
        rw [mem_singleton.1 hQ']
        calc 4 * (r α * a) / q Q ≤ 8 * a / (8 * cr * mr) :=
              div_le_div₀ (by positivity) (by linarith only [hRmassLe α])
                (by positivity) (by
                  nlinarith only [(hStridePowerMemSpan Q hQ).1, hc1, hm0])
          _ = M / cr := by rw [← hmM]
                           field_simp
          _ ≤ _ := hAW1 α)
      (div_nonneg hβ.le (zero_le_one.trans hT1)) s
      (fun α Q' _ ↦ by
        unfold s
        split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  simp only [sum_singleton, Fintype.card_fin] at hg1

  have hSubgradBound (Q : Primes) := arithmetic_frobenius_share_bounds σ Q
  rcases sum_log_prime_interval_bounds N hFirstLowerBound with ⟨hSumEquality, hEnlargedRangeLe⟩
  have hWeight (Q : Primes) :=
    mul_le_of_le_one_left (log_natCast_nonneg Q) (hSubgradBound Q).2
  have hHeight := fun α ↦ And.intro (show 0 ≤ β * exp (iA α * η) by positivity) $
    (hAW2 α).trans_eq (by rw [← hmM]; field_simp : cr * M = cr * a / mr)
  refine (weighted_prime_difference_error_le hc hIndexPos P.two_le_log_budget P.log_budget_le_amplification hLowerMomentComparison ha0 hβ hBetaLeNormalizationScale hStepIndexBound
    (fun α ↦ ⟨hRlo α, hRhi α⟩) (fun α ↦ ⟨by positivity, by exact_mod_cast hN α⟩) hn
    hHeight hHeight
    hsRange hSubgradBound g.log_step_pos.le hEtaMPowLeOne (by positivity) hGridSpacingBound (by positivity) hMeanAbsBound
    (one_le_cast.2 $ by rw [← Module.finrank_eq_card_basis w.b]
                        exact Module.finrank_pos) (log_natCast_nonneg q0) hlq
    (by positivity) hUniformConstantNonneg P.field_constant_le_scale (log_natCast_nonneg P.N₀) hIndexSideOfCutoff
    ((sum_le_sum fun Q _ ↦ hWeight Q).trans (hSumEquality.trans (by gcongr)))
    ((sum_le_sum fun Q _ ↦
      div_le_div_of_nonneg_right (hWeight Q) (cast_nonneg _)).trans (hEnlargedRangeLe.trans (by gcongr)))
    (add_le_add_left
      (sum_le_sum fun α _ ↦
        mul_le_mul_of_nonneg_left (hLogErrorTermLe _ (hN α)) (hRmass α).le)
      (k * a * B))
    (show (k : ℝ) * m * M * B ≤ _ by linarith) ?_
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


/-- Establishes the asymptotic Chebotarev prime-difference estimate HasPrimeGridEstimateFromDigitLifts L for a Galois number field L. -/
theorem chebotarev_asymptotic_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasPrimeGridEstimateFromDigitLifts L := by
  intro hW hH hRP hC hR hPF δ hδ hδ2
  unfold HasTruncatedPrimeGridEstimate
  obtain ⟨c, c', e, cH, hc, C, hC0, hS⟩ := chebotarev_weighted_prime_diff_le L hH hRP hC hR hPF
  obtain ⟨A, hA1, hP⟩ := exists_prime_amplification_parameters L hW c c' e cH hc
  refine ⟨A, by exact_mod_cast hA1, fun B ↦ ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  have hb : 0 < 1 / 2 - δ := by linarith
  refine ⟨C * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [(isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).eventuallyLE,
    (tendsto_rpow_atTop hb).eventually_ge_atTop 12, tendsto_sqrt_atTop.eventually_ge_atTop (2 ^ (2 * A - 1)),
    (tendsto_nat_ceil_atTop.comp tendsto_sqrt_atTop).eventually hD, tendsto_sqrt_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with x hxl hx12 hx2 hm₀ hs2 hlx hx0
  intro q hq hqA hqB σ
  have hm := Nat.le_ceil (√x)
  have hms := Nat.ceil_lt_add_one (sqrt_nonneg x)
  simp only [Function.comp_apply] at hm₀
  generalize ⌈√x⌉₊ = m at hm hms hm₀
  have hxx := mul_self_sqrt hx0.le
  have hs : 0 < √x := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hxm := (sqrt_le_left hm0.le).1 hm
  have hmx : (m : ℝ) ≤ x := by linarith [mul_le_mul_of_nonneg_right hs2 hs.le]
  have hP2 := mul_le_mul_of_nonneg_right hms.le (add_nonneg hm0.le hs.le)
  have hsplit : x ^ (1 / 2 - δ) = x ^ (-δ) * √x := by rw [sqrt_eq_rpow, ← rpow_add hx0]; ring_nf
  rw [norm_of_nonneg (rpow_nonneg hx0.le _), rpow_natCast, hsplit] at hxl
  have hL := (le_norm_self _).trans hxl
  rw [hsplit] at hx12
  have hlogm := log_le_log hm0 hmx
  have hlogE := (le_self_pow₀ hlx (by omega)).trans hL
  have hqm : (q : ℝ) ≤ m ^ (2 * ⌈B⌉₊) := hqB.trans <| (rpow_le_rpow_of_exponent_le (by linarith)
    (Nat.le_ceil B)).trans <| by rw [rpow_natCast, pow_mul]; gcongr
  obtain ⟨w, P, hℓ⟩ := hm₀ ⟨q, hq.1⟩ hq (by
    calc (m : ℝ) ^ (2 * A - 1) ≤ √x * √x ^ (2 * A - 1) :=
        (pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) ≤ 2 * √x) _).trans (by rw [mul_pow]; gcongr)
      _ = x ^ (A : ℝ) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * A), pow_mul, sq_sqrt hx0.le, rpow_natCast]
      _ ≤ q := hqA) hqm
  have hw := P.near_prime_exp_window
  simp only [one_sub_div hm0.ne', mul_div_assoc', div_le_iff₀ hm0, le_div_iff₀ hm0] at hw
  have hat := hS w m ⟨q, hq.1⟩ P σ
  simp only [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank, ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, sum_prime_filter_Iic_eq_Ioc] at hat
  have hℓ2 := P.two_le_log_budget
  have hℓk : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * (x ^ (-δ) * √x) :=
    (pow_le_pow_left₀ (by positivity) (hℓ.trans (mul_le_mul (le_abs_self D) hlogm (log_nonneg hm1) (abs_nonneg D))) _).trans
      ((mul_pow ..).trans_le (by gcongr))
  have hZ1 : (1 : ℝ) ≤ ((q : ℝ) * m ^ 2) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq.1.pos) (one_le_pow₀ hm1))
  have key (s l a b y : ℝ) (h : 0 ≤ s ∧ s ≤ 1) (hl : 0 ≤ l) : s * l * (a - y) ≤ s * l * (b - y) + l * |b - a| := by
    nlinarith [abs_nonneg (b - a), neg_abs_le (b - a), mul_nonneg h.1 hl, mul_nonneg (sub_nonneg.2 h.2) hl]
  refine ⟨((q : ℝ) * m ^ 2) ^ 2, by gcongr, exp (P.Lp * P.g.η) * m ^ 2, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hw.1 hm0.le, mul_le_mul_of_nonneg_left
      (show x - x * x ^ (-δ) ≤ m ^ 2 - 6 * m by linarith [mul_le_mul_of_nonneg_right hx12 hs.le, (by rw [mul_assoc, hxx, mul_comm] : x * x ^ (-δ) = x ^ (-δ) * √x * √x)]) (Nat.cast_nonneg q)]
  · linarith [mul_le_mul_of_nonneg_right hw.2 hm0.le, mul_le_mul_of_nonneg_left
      (show (m : ℝ) ^ 2 - 4 * m ≤ x by linarith) (Nat.cast_nonneg q)]
  rw [sum_prime_filter_Iic_eq_Ioc]
  have hk := sum_prime_normalized_kernel_diff_le (κ := integratedQuarticKernel)
    (fun _ _ ↦ normalized_quartic_log_lipschitz) hx0 hxm (by rw [mul_add, mul_one, mul_div_left_comm, div_sqrt]; linarith) hZ1
  refine le_trans ?_ ((add_le_add hat hk).trans ?_)
  · refine (sum_le_sum fun p _ ↦ ?_).trans_eq sum_add_distrib
    exact key _ _ _ _ _ (arithmetic_frobenius_share_bounds σ p) (log_natCast_nonneg p)
  rw [add_assoc, add_mul]
  gcongr
  · rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left hℓk hC0, mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C * |D| ^ (2 * c + 8) * x ^ (-δ))]
  · rw [div_le_iff₀ hs]
    have h := log_le_log (by linarith) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg (m : ℝ))) 2)
    rw [← pow_add, ← pow_mul, log_pow (m : ℝ)] at h
    push_cast at h
    linarith [mul_le_mul_of_nonneg_left (hlogm.trans hlogE) (Nat.cast_nonneg ⌈B⌉₊)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
