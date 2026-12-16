module

public import ERH.Amplification.FrobeniusProjectiveDerivativeBounds
public import Mathlib

/-! Constructs split-prime residue towers, uses replicated digit witnesses to bound prime-weighted pairings, and deduces the asymptotic Chebotarev grid estimate with scale-rounding error. -/

section
@[expose] public section

open scoped NumberField NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field
open Real
open Finset hiding card card_fin
open Fintype (card card_prod card_fun card_fin)
open GaloisShuktaAnalysis.ShuktaAnalyticData
open Nat (Primes cast_nonneg cast_le cast_pos one_le_cast le_ceil cast_pow cast_mul ceil_pos ceil_lt_add_one)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Bounds the inner product of the combined Galois evaluation with a coprime mod-N0 reduction by 1 / sc.T. -/
theorem tower_pairing_le_inv_scale (hH : HasStepDigitPatternLifts L) (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) sc g,
    w.HasAccurateFieldWindow c sc g →
    ∀ p0 : LiftedFiltration L, (p0.1.P : ℕ) ∈ completelySplitPrimeSet L → (p0.1.P : ℝ) ≤ sc.T →
    ∀ R (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ C : ShiftedLatticeFiltration g sc.n R τ₀ τ₁ ((p0.1.P : ℝ) * (1 - 1 / sc.T)),
    ∀ N0 u : ℕ, 1 ≤ N0 → Nat.Coprime N0 p0.1.P →
      sc.T ^ c * (p0.1.P : ℝ) ^ ((R : ℝ) / card w.D) ≤ u →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N0 * u : ℕ) : ℝ) →
      card w.D * log ((N0 * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N0 * u)] (J : w.GaloisProjectiveLiftFamily sc (N0 * u) fun tau => (C.S R tau).prefixAggregate) (X : DigitSampleSpace → _),
      IsLocallyUniform X →
      conePairing (w.boxGaloisLifts J X) (kernelPartitionFiltration w.W fun o => reduceBasisCoords (w.binaryFormBasisPolynomial 1) N0 (w.liftBasisVariable 1 X o)) ≤ 1 / sc.T :=
  open GaloisShuktaAnalysis.ResidueTowerConstruction ShuktaAnalysis.ResidueTowerConstruction
    PrimePowerResidueTower CombinedEvaluationBounds in
  by
    obtain ⟨cH, hF⟩ := projective_pair_exponent_of_grid_lifts L hH
    obtain ⟨c0, tower⟩ := tower_inner_prod_le_inv_two_T hR
    let k0 := c0 + 2
    set a := 20 * k0 + 5 with ha
    set aH := a * cH with haH
    set capExp := aH + a + 200 with hCapExp
    let c := 1000 * (c0 + capExp)
    refine ⟨c, ?_⟩
    intro w sc g hwin p0 hsplit hq R tau0 tau1 hRank hRankPos C0 N0 u hN0 hcop hu hTargetSize hTargetLog _ J X hX
    obtain ⟨⟨⟨he, hInvBetaLeTolerance⟩, hK, hGridSpacingBound, hScalePowLeBeta, hlo, hMass, hPrimeSupportData, hShortPrimeSupport, hSecondLowerBound⟩, -, hGridPrimeWindow, hConstPow⟩ := hwin
    let t := sc.T
    let b := g.β
    let ta := t ^ a
    let ba := b * ta
    set d := (card w.D : ℝ)
    set f := w.fieldConstant
    let p := p0.1.P
    let m := N0 * u
    let bt := b * t
    have hHundred : 100 ≤ t := sc.hundred_le_scale
    have ht : 1 ≤ t := by linarith
    have htPos := zero_lt_one.trans_le ht
    have hb : 1 ≤ b := (one_le_pow₀ ht).trans hScalePowLeBeta
    have hbt := one_le_mul_of_one_le_of_one_le hb ht
    have hTimeExponentControl (m : ℕ) (hm : m ≤ c) := (pow_le_pow_right₀ ht hm).trans hScalePowLeBeta
    have hYBounds := lower_le_Y_and_seven_le_Y sc
    have hY : 1 ≤ sc.Y := by linarith
    have hTa : t ≤ ta := by bound
    have hT20 : t ≤ t ^ 20 := le_self_pow₀ ht (by norm_num)
    have hT20One := one_le_pow₀ (n := 20) ht
    have hBasis := w.uniform_field_degree_estimates.binary_form_basis_height_bound 1
    have hField : 1 ≤ f := hBasis.one_le
    have hFieldT : f ≤ t := (le_self_pow₀ hField (by decide)).trans hConstPow
    have hd : 1 ≤ d := one_le_cast.mpr w.card_basis_index_pos
    have hdT : d ≤ t := hBasis.card_le.trans hFieldT
    have hnT : (sc.n : ℝ) ≤ t := cast_levels_le_scaleT sc
    have hpOne : 1 ≤ (p : ℝ) := mod_cast p.2.one_lt.le
    have hRT : (R : ℝ) ≤ t + 1 := (cast_le.mpr hRank).trans (by push_cast
                                                                gcongr)
    obtain ⟨generator, hGeneratorHouseBound, hKernelGeneratorCondition, hConstructedSpanNormLe⟩ := exists_tower_coefficients_of_split w p0 hsplit R hRankPos tau0 tau1
    let V := f ^ 4 * (f ^ 2 * (p : ℝ) ^ 2)
    let C := c0 + aH
    let E := (t ^ 20) ^ C
    let D := 8 * ((R : ℝ) + 1) * d * b
    have hHouseBound : 1 ≤ f ^ 2 * (p : ℝ) ^ 2 := by bound
    have hV1 : 1 ≤ V := by bound
    have hD : 1 ≤ D := by bound
    have hE : 1 ≤ E := by bound
    obtain ⟨e, R', B0, he1, hFactorPos, hBasePos, hdvd, hPowerLower, -, hModulusLower, hScaledModulusLeBase, hInitialLeTarget, hGap⟩ :=
      exists_tower_moduli_near_target p hRankPos ht hq (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hV1) hD)
        (by positivity) hV1 hd hb
        (tower_modulus_requirement_le_target (c₁ := C) hHundred hb hY
          hField hFieldT hpOne hq hd hdT
          hRank hnT (by omega) hTargetSize)
    have := NeZero.mk hBasePos.ne'
    have := NeZero.mk hFactorPos.ne'
    change E * V * D ≤ _ at hPowerLower
    obtain ⟨G, hTowerPrimeEq, rfl, rfl, hCeil, rfl, rfl, rfl, -, -⟩ :=
      exists_uniform_indep_of_local p e R ⌈t ^ 8⌉₊ B0 R' generator _
        hBasis he1 hHouseBound hGeneratorHouseBound (hPowerLower.trans' ((le_mul_of_one_le_left (by positivity) hE).trans (le_mul_of_one_le_right (by positivity) hD))) hScaledModulusLeBase hdvd _ (DigitProbability.local_const_variable ())
    rw [← hTowerPrimeEq] at hInitialLeTarget hGap hPowerLower hScaledModulusLeBase hModulusLower
    change G.M 0 ≤ m at hInitialLeTarget
    change _ * ((m : ℝ) - G.M 0) ≤ _ at hGap
    have base_le i := Nat.le_mul_of_pos_left G.B₀ (pow_pos G.q₀.2.pos i)
    have hTargetLeTwiceMZero : (m : ℝ) ≤ 2 * G.M 0 := by
      have h4 : (4 : ℝ) ≤ 4 * d * b := by
        linarith [one_le_mul_of_one_le_of_one_le hd hb]
      linarith [cast_nonneg (α := ℝ) (G.M 0), mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr (cast_le.mpr hInitialLeTarget))]
    have hRModulusLeBaseReal : (G.rModulus : ℝ) ≤ G.B₀ :=
      (le_mul_of_one_le_left (by positivity) hV1).trans hScaledModulusLeBase
    let B := b * t ^ 20
    let W := 32 * ((G.n : ℝ) + 1) * d * b
    let Y := sc.Y ^ sc.n
    change W * Y * B ^ C ≤ (G.rModulus : ℝ) at hModulusLower
    have lower {z : ℝ} (hz : z ≤ B ^ C) (hz0 : 0 ≤ z) : Y * z ≤ (G.rModulus : ℝ) := by
      refine hModulusLower.trans' ?_
      nth_rw 1 [← one_mul Y]
      gcongr
      linarith
    have lift {x} (hx : t ≤ x) {i j k : ℕ} (hi : 1 ≤ i) (hk : i * j ≤ k) :
        (b * t ^ i) ^ j ≤ (b * x) ^ k := by
      refine le_trans ?_ (pow_le_pow_right₀ (by bound) hk)
      rw [pow_mul]
      gcongr
      exact (const_mul_pow_le_of_gap_bound hb htPos.le hi).trans (by gcongr)
    have hOneLeBetaMulTPow := one_le_mul_of_one_le_of_one_le hb (ht.trans hTa)
    obtain ⟨hTLeLiftG, hLiftErrorLeInvT, hInvBetaLeLiftFourth, hLiftRatioPowLeLambda, hLiftGLeProductPow⟩ := lift_scale_ratio_and_power_bounds
      hHundred hScalePowLeBeta hMass haH (by omega) (by omega) (by omega)
    let err := ta⁻¹
    let err' := (t ^ (20 * k0))⁻¹
    let cap := ba ^ (cH + 1)
    let cap' := max sc.G (bt ^ capExp)
    let scale (x e G : ℝ) (ht : t ≤ x) (he : 0 < e)
        (h : x ≤ G ∧ e ≤ 1 / x ∧ b⁻¹ ≤ (e / x) ^ 4 ∧ (G / e) ^ 20 ≤ sc.ω.Λ) : DigitApproximationScales :=
      ⟨sc.ω, sc.n, x, e, b⁻¹, G, sc.lo, sc.Y, sc.has_bounded_filtration_support, sc.one_le_digit_depth,
        sc.depth_mul_log_endpoint_le.trans ht, hHundred.trans ht, h.1, he, h.2.1, by positivity, h.2.2.1, h.2.2.2⟩
    let projectiveScale := scale t err cap le_rfl (by positivity) ⟨hTLeLiftG, hLiftErrorLeInvT, hInvBetaLeLiftFourth, hLiftRatioPowLeLambda⟩
    have invPow {i j : ℕ} (h : i ≤ j) := inv_anti₀ (pow_pos htPos i) (pow_le_pow_right₀ ht h)
    have hee : sc.e ≤ err' := he.trans (invPow (by omega))
    let sc' := scale (t ^ 20) err' cap' hT20 (by positivity)
      (enlarged_scale_max_capacity_bounds hHundred hScalePowLeBeta hMass sc.scale_le_size_bound
        sc.entropy_drop_pos sc.weight_normalizer_ge_error_ratio hee (by omega) (by omega) (by omega) (by omega))
    have hLiftTPowerLeBase : (t ^ a) ^ cH ≤ t ^ c := by
      rw [← pow_mul]
      gcongr
      omega
    have window (k : ℕ) x (ht : t ≤ x) (hp : x ^ k ≤ t ^ c)
        (hb : (b * x) ^ k ≤ bt ^ c) : w.HasScaledFieldWindow k sc g x :=
      have hx := htPos.trans_le ht
      have hi := by bound
      ⟨⟨hK.trans ht, hGridSpacingBound.trans ht, hp.trans hScalePowLeBeta, hb.trans hlo, hb.trans hMass, hPrimeSupportData,
        short_interval_prime_support_mono hShortPrimeSupport hi, hSecondLowerBound⟩,
        HasTripleDivisorWindow.mono w hi hGridPrimeWindow, hConstPow.trans ht⟩
    let pair q [NeZero q] (h1 : G.B₀ ≤ q) (h2 : q ≤ G.M 0) r τ :=
      Classical.choice (hF w τ projectiveScale g ta hTa le_rfl
        (window _ _ hTa hLiftTPowerLeBase (lift le_rfl (by omega) (by omega)))
        (pow_le_pow_right₀ hOneLeBetaMulTPow (by omega))
        (inv_anti₀ (by positivity) (hLiftTPowerLeBase.trans hScalePowLeBeta)) le_rfl _ q
        (StepBoxUnion.prefix_aggregate_bounded_decreasing _ (C0.final_family_le_partition r τ))
        (StepBoxUnion.prefix_aggregate_is_log_grid_step _) (StepBoxUnion.prefix_aggregate_le_one _)
        ((lower (lift hT20 (by omega) (by omega)) (by positivity)).trans
          (hRModulusLeBaseReal.trans (mod_cast h1)))
        ((mul_le_mul_of_nonneg_left (log_le_log (mod_cast NeZero.pos q) (mod_cast h2.trans hInitialLeTarget))
          (by positivity)).trans hTargetLog))
    let input r k τ := pair (G.inputModulus k) (base_le _) (input_modulus_le_initial G hRankPos k) r τ
    let large r k τ := pair (G.M k) (base_le _) (level_modulus_le_initial G k) r τ
    obtain ⟨hTowerCardLeT20, hNewShareBound, hNewTotalLiftError, hTowerStrongError, hTowerLogRatioLeT20, hNewLiftCapacity, hNewTwoStageCapacity, hTowerKappaBound, hTowerErrorLeQuarterInvT, hNewErrorLeInvSquare⟩ :=
      tower_capacity_and_error_estimates (R := G.n) hHundred hb hd hdT hField
        hFieldT hRankPos hRT hY (hlo.trans hYBounds.1) sc.one_le_digit_depth sc.depth_mul_log_endpoint_le ha haH hCapExp (by omega) (by omega)
    have hNewWindow := window c0 _ hT20
      (by rw [← pow_mul]
          gcongr
          omega) (lift le_rfl (by omega) (by omega))
    choose J' hChosenTowerEval using fun τ => (large G.n 0 τ).rescaleRank w (sc' := sc') rfl rfl rfl rfl
      hT20 (invPow (by omega))
      (le_max_of_le_right (hLiftGLeProductPow.trans (pow_le_pow_right₀ hbt (by omega)))) le_rfl (large G.n 0 τ).hat
    have hN2 : (G.N : ℝ) ≤ 2 * t ^ 8 := by
      rw [hCeil]
      linarith [ceil_lt_add_one (pow_nonneg htPos.le 8), one_le_pow₀ (n := 8) ht]
    let A := (p : ℝ) ^ ((G.n : ℝ) / d)
    change t ^ c * A ≤ (u : ℝ) at hu
    have hAdm : G.IsAdmissiblePartitionPair w c0 sc' g p0 tau0 tau1 cap err err :=
      ⟨⟨⟨⟨by
            change _ ≤ ((t ^ 20) ^ c0)⁻¹
            rw [← pow_mul]
            exact invPow (by omega), le_rfl⟩, hNewWindow.1⟩, hNewWindow⟩,
        hTowerPrimeEq.symm,
        hKernelGeneratorCondition,
        hTowerPrimeEq ▸ hq.trans hT20,
        hRank,
        hTowerCardLeT20,
        hPowerLower.trans' ((pow_le_pow_right₀ hT20One (by omega)).trans ((le_mul_of_one_le_right (by positivity) hV1).trans (le_mul_of_one_le_right (by positivity) hD))),
        by
          have hu0 : (0 : ℝ) < G.u := cast_pos.mpr (pow_pos G.q₀.2.pos _)
          change _ ≤ b⁻¹
          field_simp
          exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hE hV1)).trans hPowerLower,
        by
          intro P hP
          have hP' := (sc.has_bounded_filtration_support P hP).2
          have hr : (0 : ℝ) < G.rModulus := cast_pos.mpr (NeZero.pos _)
          change _ ≤ b⁻¹ / 8
          field_simp
          have h : (P : ℝ) ^ sc.n ≤ Y := by unfold Y
                                            gcongr
          calc
            _ = W * (P : ℝ) ^ sc.n * 1 := by unfold W
                                             ring
            _ ≤ _ := hModulusLower.trans' (by
              gcongr
              bound),
        lower (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hb hT20One) (by omega)) (by positivity),
        tower_log_size_le_T_pow_twenty G hHundred hRT (by positivity) hInitialLeTarget (cast_le.mp hRModulusLeBaseReal) hTargetLog,
        by positivity,
        hNewShareBound,
        hNewTotalLiftError,
        one_le_pow₀ hOneLeBetaMulTPow,
        hTowerLogRatioLeT20,
        le_max_of_le_right hNewLiftCapacity,
        hTowerStrongError,
        le_max_of_le_right hNewTwoStageCapacity⟩
    have hStep : (p0.1.P : ℝ) * (1 - 1 / sc.T) ≤ (G.q₀ : ℝ) * (1 - 1 / sc'.T) := by
      rw [hTowerPrimeEq]
      gcongr
    have : NeZero N0 := ⟨by omega⟩
    have logBound {q : ℕ} [NeZero q] (h : q ≤ m) : d * log q ≤ t :=
      (mul_le_mul_of_nonneg_left (log_le_log (mod_cast NeZero.pos q) (mod_cast h)) (by positivity)).trans hTargetLog
    have hLog := logBound (Nat.le_of_dvd (NeZero.pos m) (dvd_mul_right N0 u))
    have hcard : log (card (modularBasisCoordinates w.D N0)) ≤ t := by
      simpa
    let basis := w.binaryFormBasisPolynomial 1
    let red := reduceBasisCoords basis N0
    have hU := G.uniform_large_coords (Nat.zero_le G.n)
    have hLift := G.lift_reduce_large_eq (Nat.zero_le G.n)
    have hloc : Loc (red ∘ G.has_nontrivial_field_element 0) := by
      rw [← hLift]
      exact hU.1.comp (red ∘ liftModularBasisVector basis)
    have hPair := tower w sc sc' g p0 tau0 tau1 G (C0.mono hStep) cap err err hAdm
      rfl (hCeil ▸ le_ceil _) hN2 (hTimeExponentControl 20 (by omega)) hNewErrorLeInvSquare
      hRankPos (logBound hInitialLeTarget)
      (fun r k τ => (input r k τ).toDigitPatternLiftFamily)
      (fun r k τ => (large r k τ).toDigitPatternLiftFamily)
      (fun r k τ _ => (input r k τ).radial_norm_le_support_radius w)
      N0 (by rwa [hTowerPrimeEq]) hLog (by
        refine ⟨A, by positivity, ?_, ?_⟩
        · rw [← rpow_natCast _ (card w.D), ← rpow_mul (by positivity),
            div_mul_cancel₀ _ ((zero_lt_one.trans_le hd).ne'), rpow_natCast]
          simpa [weightedSuffixSum, suffixProduct, hTowerPrimeEq, pow_mul] using
            (cast_le (α := ℝ)).mpr (hConstructedSpanNormLe G.e he1)
        · have hpow : 4 * t ^ 50 ≤ t ^ c := by
            calc
              _ ≤ t ^ 51 := by rw [pow_succ' t 50]
                               gcongr
                               linarith
              _ ≤ _ := pow_le_pow_right₀ ht (by omega)
          calc
            _ ≤ (2 * t ^ 8) * t ^ 2 * A * N0 * t ^ 40 := by gcongr
            _ ≤ _ := by
              have h := (mul_le_mul_of_nonneg_right hpow (show 0 ≤ A by positivity)).trans hu
              change ((N0 * u : ℕ) : ℝ) ≤ _ at hTargetLeTwiceMZero
              rw [cast_mul] at hTargetLeTwiceMZero
              linarith [mul_le_mul_of_nonneg_right h (cast_nonneg N0)])
      (100 * err * t) (by positivity) hTowerKappaBound (fun k _ hk τ => by
        rw [cone_pairing_comm]
        exact (large _ _ τ).pairing_bound_for_projective_box w hFieldT
          (G.uniform_large_coords hk.le) hloc ((ShuktaAnalysis.entropy_le_log_fintype_card hloc).trans hcard))
    have hTau := sc'.mismatch_tolerance_pos
    have hSize := (large G.n 0 1).hat.trans
      (mul_le_mul_of_nonneg_left (cast_le.mpr hInitialLeTarget) hTau.le)
    choose J1 hJ1 using fun τ => (J τ).rescaleRank w (sc' := sc') rfl rfl rfl rfl hT20 hee
      (le_max_left _ _) hInvBetaLeTolerance hSize
    obtain ⟨X', hX', hpr⟩ := exists_uniform_smaller_modulus_coupling basis hInitialLeTarget X hX
    have hRhoBound : uniformEventProb (fun o => w.liftBasisVariable 1 X o ≠ w.liftBasisVariable 1 X' o) ≤ sc'.τ / 4 := by
      refine hpr.trans ((div_le_iff₀ (cast_pos.mpr (NeZero.pos m))).2 ?_)
      change d * ((m : ℝ) - G.M 0) ≤ b⁻¹ / 4 * (m : ℝ)
      field_simp
      linarith
    -- Transfer from the coupled modulus. Only the first box norm enters the Fano error.
    let x := w.boxGaloisLifts J X
    let y := w.boxGaloisLifts J' X'
    let P := kernelPartitionFiltration w.W (red ∘ w.liftBasisVariable 1 X)
    let Q := kernelPartitionFiltration w.W (red ∘ w.liftBasisVariable 1 X')
    have hL := (w.local_lift_modular_basis_variable 1 hX.1).comp red
    have hL' := (w.local_lift_modular_basis_variable 1 hX'.1).comp red
    have hF : dist P Q ≤ 2 * fanoBound (sc'.τ / 4) (t ^ 20) :=
      ShuktaAnalysis.dist_partitionFiltration2_le_two_fano w.W hL hL'
        (le_trans (DigitProbability.uniform_event_prob_mono fun o h => by
          intro h'
          apply h
          simp only [Function.comp_apply, h']) hRhoBound)
        (by linarith [LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc'])
        (hcard.trans hT20)
    have h1 : conePairing x P - conePairing x Q ≤ 1 / (4 * t) := by
      have hn := combined_norm_le_card_mul_two_sqrt w J hX
      rw [card_galois_eq_card_basis w] at hn
      have hs : √t ≤ t := sqrt_le_iff.mpr ⟨htPos.le, le_self_pow₀ ht (by decide)⟩
      have hNorm : radialNorm x ≤ t * (2 * t) := hn.trans (by gcongr)
      have hTauBound : sc'.τ ≤ (t ^ 40)⁻¹ := inv_anti₀ (by positivity) (hTimeExponentControl 40 (by omega))
      have hf := fano_bound_le_two_inv_pow_ten hHundred (x := sc'.τ / 4) (by positivity) (by linarith)
      refine (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist x P Q).trans
        ((mul_le_mul hNorm (hF.trans (mul_le_mul_of_nonneg_left hf (by norm_num))) dist_nonneg
          (by positivity)).trans ?_))
      have h7 := hHundred.trans (le_self_pow₀ ht (by decide : 7 ≠ 0))
      field_simp
      linarith
    have h2 : conePairing x Q - conePairing y Q ≤ 1 / (4 * t) := by
      have hq : radialNorm Q ≤ √(t ^ 20) := by
        unfold Q
        rw [← sqrt_sq (radial_norm_nonneg _), norm_sq_partitionFiltration hL']
        exact sqrt_le_sqrt ((ShuktaAnalysis.entropy_le_log_fintype_card hL').trans (hcard.trans hT20))
      have hd' : dist x y ≤ d * (20 * sc'.e) := by
        have hsame : w.boxGaloisLifts J1 X = x := by simp only [x, boxGaloisLifts, hJ1]
        rw [← hsame]
        refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
        refine (sum_le_sum fun τ _ =>
          HasApproximateProjectivePair.projectivePair_radialNorm_bound w
            (J1 τ) (hFieldT.trans hT20) (J' τ) hX hX' ?_).trans_eq ?_
        · refine le_trans (DigitProbability.uniform_event_prob_mono fun o h => ?_) (hRhoBound.trans (by linarith))
          intro h'
          exact h (by rw [lift_basis_variable_eq_galois_smul w τ X o,
            lift_basis_variable_eq_galois_smul w τ X' o, h'])
        · rw [sum_const, card_univ, nsmul_eq_mul, card_galois_eq_card_basis w]
      rw [cone_pairing_comm x Q, cone_pairing_comm y Q]
      refine (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist Q x y).trans
        ((mul_le_mul hq hd' dist_nonneg (by positivity)).trans (le_trans ?_ hTowerErrorLeQuarterInvT)))
      change √(t ^ 20) * (d * (20 * err')) ≤ _
      have h : 20 * d ≤ 100 * d ^ 2 := by nlinarith only [hd]
      rw [mul_comm, ← mul_assoc, mul_comm d]
      gcongr
    have h3 : conePairing y Q ≤ 1 / (2 * t) := by
      refine (combined_pairing_eq_of_uniform w J' hX' hU (red ∘ liftModularBasisVector basis)).trans_le ?_
      rw [cone_pairing_comm]
      have heq := congrArg (fun f => red ∘ f) hLift
      simp only [boxGaloisLifts, hChosenTowerEval]
      erw [heq]
      exact hPair
    change conePairing x P ≤ 1 / t
    linarith [(show 1 / (2 * t) + 1 / (4 * t) + 1 / (4 * t) = 1 / t by ring)]
/-- Constructs a step chain whose final profiles agree with the combined tile and equivariant limit profiles. -/
theorem exists_step_chain_for_limit_profile {g : IsScaledIntegral} {Lp : ℕ} (t : EquivariantLimitData g Lp) (σ : L ≃ₐ[ℚ] L) {n iA tileEnd : ℕ}
    (hK : g.K ≤ 2 * Lp) (hTileStart : Lp ≤ iA) (hTileOrder : iA ≤ tileEnd) (hTileEnd : tileEnd ≤ g.K)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : ShiftedLatticeFiltration g n (t.n + 1) 1 σ (exp ((Lp : ℝ) * g.η)),
      ∀ tau, (C.S (t.n + 1) tau).f = (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (t.rankDropPrefixBox iA) tau).f := by
  classical
  have hft : ∀ i, t.rankProfile i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.rankProfile i ≤ r := fun r => ⟨g.K, by simp [t.zero g.K le_rfl]⟩
  let h r := Nat.find (hex r)
  have hlt (r i) : r < t.rankProfile i ↔ i < h r :=
    ⟨fun hi => lt_of_not_ge fun e => (hi.trans_le (t.anti e)).not_ge (Nat.find_spec (hex r)),
      fun hi => lt_of_not_ge (Nat.find_min (hex r) hi)⟩
  refine ⟨⟨fun r tau => ⟨fun _ => 1,
      fun i => (if tau = 1 then (if t.n < r then (if iA ≤ i ∧ i < tileEnd then 1 else 0) else 0) else 0) +
        (if tau = σ then (if i < iA then min (t.rankProfile i) r - min (t.rankProfile (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else tileEnd - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · grind
  · simp
  · intro r _
    have := g.log_step_pos
    gcongr
    grind
  · intro r hr i
    have a3 := t.anti (Nat.le_add_right i Lp)
    obtain hrn | rfl : r < t.n ∨ r = t.n := by omega
    · rw [stepAutomorphism, ite_eq_right (by omega)]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      grind
    · rw [stepAutomorphism, ite_eq_left rfl]
      grind
  · intro r hr tau hTauBound
    funext i
    obtain hrn | rfl : r < t.n ∨ r = t.n := by omega
    · rw [stepAutomorphism, ite_eq_right (by omega)] at hTauBound
      grind
    · rw [stepAutomorphism, ite_eq_left rfl] at hTauBound
      grind
  · intro tau
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, EquivariantLimitData.binomialLayer]
    grind

open MeasureTheory

variable {w : ShuktaAnalyticData L} {c c1 k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {componentModulus : κ → ℕ} [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

section
open ShuktaAnalysis Shukta.DigitFiltrations.DigitProbabilityLemmas
variable (w : ShuktaAnalyticData L)

/-- A partition determined by a sample belongs to its fixed cone. -/
theorem partition_mem (h : NumberFieldLocalShuktaData L) {A B : Type}
    {U : DigitSampleSpace → A} {V : DigitSampleSpace → B} (hU : Loc U) (hv : IsDeterminedBy V U) :
    kernelPartitionFiltration h.W V ∈ replicableFixedSet h U :=
  let hV := hU.local_of_determined_by hv
  ⟨(partitionFiltration_fixed_by_stabilizer hV).mono hv, partitionFiltration_replication_bound hV⟩

theorem norm_sq_box (h : NumberFieldLocalShuktaData L) {A B : Type}
    {U : DigitSampleSpace → A} {V : DigitSampleSpace → B} {x y : h.W.M.F}
    (hi : Indep U V) (hx : x ∈ replicableFixedSet h U) (hy : IsFixedOverVariable V y) :
    radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 := by
  have := h.extended_filtered_system_is_dense
  simpa only [cone_pairing_self] using (box_product_identities_of_indep hi hx.2 hx.2
    ((replicable_fixed_set_closure h _).box _ hx _ hx).2 hx.1 hx.1 hy hy).2.1

variable {sc : DigitApproximationScales} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.GaloisProjectiveLiftFamily sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  (X : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (M k)) (V : ∀ k, DigitSampleSpace → Θ k) {Δ : Type} (Z : DigitSampleSpace → Δ)
  (S : w.W.M.F)

/-- Local digit inputs give stabilizer fixedness and replication bounds for each digit filtration and for their combined box sum. -/
theorem ShuktaAnalyticData.digit_box_component_and_joint_loci (hX : ∀ k, IsLocallyUniform (X k)) :
    (∀ k, w.boxGaloisLifts (J k) (X k) ∈ replicableFixedSet w.toNumberFieldLocalShuktaData (X k)) ∧
    w.boxGaloisLiftFamilies J X ∈ replicableFixedSet w.toNumberFieldLocalShuktaData (fun o k => X k o) := by
  let h := w.toNumberFieldLocalShuktaData
  have hk k : w.boxGaloisLifts (J k) (X k) ∈ replicableFixedSet h (X k) :=
    (replicable_fixed_set_closure h _).finsetBoxFold fun τ _ =>
      ⟨(J k τ).fix _ (hX k), (J k τ).replication_bound _ (hX k)⟩
  exact ⟨hk, (replicable_fixed_set_closure h _).finsetBoxFold fun k _ =>
    ⟨(hk k).1.mono fun _ _ e => congrFun e k, (hk k).2⟩⟩

/-- A box and a partition fixed by the same sample can interchange the partition with an independent summand. -/
theorem ShuktaAnalyticData.digit_box_partition_interchange {A : Type} {U : DigitSampleSpace → A}
    {x y : w.W.M.F} (hi : Indep U Z) (hx : IsFixedOverVariable U x) (hy : IsFixedOverVariable U y)
    (hs : IsNonpositiveOnFixedPoints S) (hz : IsFixedOverVariable Z S) :
    (x ⊞₂ y) ⊞₂ S = (x ⊞₂ S) ⊞₂ y := by
  have := w.toNumberFieldLocalShuktaData.extended_filtered_system_is_dense
  rw [cone_box_comm _ S, (box_dist_assoc_of_indep hi.symm hs hz hx hy).2, cone_box_comm S]

/-- Component polynomial partition pairing bounds give a joint pairing bound after adding the residual partition and an independent filtration. -/
theorem ShuktaAnalyticData.digit_box_partition_pairing_le (hU : IsLocallyUniform fun o k => (X k o, V k o))
    (hi : Indep (fun o k => (X k o, V k o)) Z) (hS : IsFixedOverVariable Z S)
    {Γ : Type} {Y : κ → DigitSampleSpace → Γ} (hy : ∀ k, IsDeterminedBy (Y k) (X k)) {θ : ℝ}
    (hTheta : ∀ k, conePairing (w.boxGaloisLifts (J k) (X k)) (kernelPartitionFiltration w.W (Y k)) ≤ θ) :
    conePairing ((w.boxGaloisLiftFamilies J X ⊞₂ kernelPartitionFiltration w.W (fun o k => V k o)) ⊞₂ S)
      (kernelPartitionFiltration w.W (fun o k => (Y k o, V k o))) ≤
      ∑ k, log (card (Θ k)) + card κ * θ := by
  let h := w.toNumberFieldLocalShuktaData
  have := h.extended_filtered_system_is_dense
  obtain ⟨hu, he⟩ := locally_uniform_pi_iff.mp hU
  have hx (k) := locally_uniform_fst_of_pair (E := X k) (E' := V k) (hu k)
  have hbox := (w.digit_box_component_and_joint_loci J X hx).1
  let W k := commonRefinement (X k) (V k)
  let R k := commonRefinement (Y k) (V k)
  have hv (k) : IsDeterminedBy (V k) (W k) := by grind [IsDeterminedBy]
  have hr (k) : IsDeterminedBy (R k) (W k) := by grind [IsDeterminedBy]
  have hV k := (hu k).1.local_of_determined_by (hv k)
  have ha (k) : w.boxGaloisLifts (J k) (X k) ∈ replicableFixedSet h (W k) :=
    ⟨(hbox k).1.mono (fun _ _ e => congrArg Prod.fst e), (hbox k).2⟩
  have hb k := partition_mem h (hu k).1 (hv k)
  have hc k := partition_mem h (hu k).1 (hr k)
  have hp := (finset_box_independent_cones (W := h.W) he hi (fun k => replicable_fixed_set_closure h (W k))
    (fun _ _ hy => ⟨hy.2, hy.1⟩) (fun k => (replicable_fixed_set_closure h _).box _ (ha k) _ (hb k))
    hc hS (y' := 0) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2.2.1
  rw [box_zero_right, cone_pairing_zero_right, add_zero] at hp
  rw [← (finset_box_partition_eq_joint h (jointly_indep_of_factors he hr)
    (fun k => (hu k).1.local_of_determined_by (hr k))), ← finset_box_partition_eq_joint h (jointly_indep_of_factors he hv) hV]
  unfold boxGaloisLiftFamilies
  rw [box_finset_boxes_of_indep h he _ _ ha hb, hp]
  have hk (k) : conePairing (w.boxGaloisLifts (J k) (X k) ⊞₂ kernelPartitionFiltration h.W (V k))
      (kernelPartitionFiltration h.W (R k)) ≤ θ + log (card (Θ k)) := by
    have hi := IsLocallyUniform.indep_generated_of_disjoint_supports (E := X k) (E' := V k) (hu k)
    have hY := partition_mem h (hx k).1 (hy k)
    have hfix := partitionFiltration_fixed_by_stabilizer (W := h.W) (hV k)
    rw [(partition_joint_eq_box_of_indep (W := h.W) (hi.mono (hy k) (fun _ _ e => e))).1,
      (box_product_identities_of_indep hi (hbox k).2 hY.2
        ((replicable_fixed_set_closure h _).box _ (hbox k) _ hY).2 (hbox k).1 hY.1 hfix hfix).2.1,
      cone_pairing_self, norm_sq_partitionFiltration (hV k)]
    exact add_le_add (hTheta k) (entropy_le_log_fintype_card (hV k))
  refine (sum_le_sum fun k _ => hk k).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_comm]

end

open AuxiliaryPairingBounds

namespace ReplicatedDigitPairingData

/-- Combines the four component box-sums evaluated on the sample family X for a data package D. -/
def combinedBoxSum (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus) (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) : w.W.M.F :=
  (w.boxDigitPatternLifts (fun i => D.tileProjectivePair i.1) (fun i o => lowerFrameTruncation (componentModulus i.1) (X i o)) ⊞₂
      (w.boxDigitPatternLifts (fun i => D.JB i.1) X ⊞₂ kernelPartitionFiltration w.W (fun o i => tailDigits (componentModulus i.1) (D.v' i.1) (X i o)))) ⊞₂
    kernelPartitionFiltration w.W (fun o i => truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (X i o))

theorem card_mul_le_scale (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus)
    (hk : 20 * c1 + 2 ≤ k) : (card κ : ℝ) * D.N ≤ D.refinedScale.T := by
  have hT := D.sc.hundred_le_scale
  have ht : 1 ≤ D.sc.T := by linarith
  have hu := D.aux_weight_size_bound
  rw [D.inner'.2.2.2.2.1, ← pow_mul] at hu
  rw [D.power_scale_extension.2.2.2.2.1]
  refine (mul_le_mul D.card_le hu (by positivity) (zero_le_one.trans ht)).trans
    (le_trans ?_ (pow_le_pow_right₀ ht hk))
  rw [pow_add, pow_two, mul_comm _ (D.sc.T * D.sc.T), mul_assoc]
  gcongr
  nlinarith only [hT, one_le_pow₀ (n := 20 * c1) ht]

end ReplicatedDigitPairingData

open ShuktaAnalysis
def ReplicatedDigitPairingData.CompensatorBound (cG : ℕ) : Prop :=
    ∀ {w c c1 k κ} [Fintype κ] [DecidableEq κ] {componentModulus}
      [∀ α, NeZero (componentModulus α)] {commonModulus} [NeZero commonModulus] (D : ReplicatedDigitPairingData (L := L) w c c1 k κ componentModulus commonModulus), cG ≤ c1 → 20 * c1 + 2 ≤ k →
      k * c1 + 1 ≤ c →
    ∀ X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus, IsLocallyUniform (fun o i => X i o) →
    ∃ (ŷ compensator : w.W.M.F) (correctionSampleType : Type) (_ : Fintype correctionSampleType) (Z : DigitSampleSpace → correctionSampleType),
      IsLocallyUniform (fun o => ((fun i => X i o), Z o)) ∧
      IsNonpositiveOnFixedPoints ŷ ∧ ŷ.slopeMoment = 0 ∧ IsFixedOverVariable (fun o i => X i o) ŷ ∧
      dist (D.combinedBoxSum X) ŷ ≤ (D.refinedScale.T ^ 5)⁻¹ * sqrt (card κ * D.N) ∧
      IsNonpositiveOnFixedPoints compensator ∧ compensator.slopeMoment = 0 ∧ IsFixedOverVariable Z compensator ∧
      w.HasNearbyRationalFiltration compensator (D.refinedScale.T ^ cG) (D.g.β * D.refinedScale.T ^ cG) (D.refinedScale.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.toPlaceEmbedding p).b (ŷ ⊞₂ compensator) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (log (p.1.P : ℕ) + log (Nat.card (D.RemainingCoordinates i.1)) + 3 * D.g.η) +
          200 * D.sc.n * log (D.g.β * D.refinedScale.T) * (D.g.β * exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.refinedScale.T) ∧
      conePairing (ŷ ⊞₂ compensator) (D.auxResidueFiltration X) ≤ ∑ i : κ × Fin D.N, log (Nat.card (D.RemainingCoordinates i.1)) +
        card κ * D.N / D.refinedScale.T ∧
      radialNorm (ŷ ⊞₂ compensator) ^ 2 ≤ D.refinedScale.T ^ 9

open Classical in
/-- Constructs an approximation ŷ to combinedBoxSum and a rational-approximable compensator with prime-fiber and norm bounds. -/
theorem ReplicatedDigitPairingData.exists_approx_and_compensator (hH : HasStepDigitPatternLifts L) (hR : HasLocalDigitIncrementEstimate L) (hPrimeFiberUpperPackage : HasFrobeniusDigitShiftEstimate L) :
    ∃ cG, ReplicatedDigitPairingData.CompensatorBound (L := L) cG := by
  obtain ⟨cc, hcap⟩ := hPrimeFiberUpperPackage
  obtain ⟨cf, hcf⟩ := tower_pairing_le_inv_scale hH hR
  let a := cc + cf + 20
  obtain ⟨base, compare⟩ := core_map_comparison hH a
  refine ⟨base + 4 * a + 4, ?_⟩
  intro w c c1 k κ _ _ componentModulus _ commonModulus _ D hCompatX hk hc X hX
  have hExponent : 20 ≤ a := by omega
  have := ne_zero_base_modulus_of_pairing D
  obtain ⟨s, s1, sU, hs, hs1, hU⟩ := exists_compatible_pairing_scales D a hExponent (by omega) hk
  obtain ⟨-, hsn, -, hsY, hScale, -, -, hError, hAccurate⟩ := id hs
  have hOuterError := hU.2.2.2.2.2.2.1
  have hn : s.n = D.sc.n := hsn.trans D.power_scale_extension.2.1
  have hy : s.Y = D.sc.Y := hsY.trans D.power_scale_extension.2.2.2.1
  obtain ⟨tileProjectivePair, JB, twistedPrefixPair, J, hTilePairEvaluationPreserved, hJB⟩ := compare D (by omega) hk hc s s1 hs hs1
  have hFull α : componentModulus α = w.m0 * D.M α * D.v₁ := by
    rw [D.component_modulus_factorization]
    simp only [ReplicatedDigitPairingData.M, ReplicatedDigitPairingData.N₀, mul_assoc]
  have hsplit α : commonModulus = w.m0 * D.M α * (D.v₁ * D.v' α) := by
    refine (D.full_modulus_eq_component_mul_tail α).trans ?_
    rw [hFull, mul_assoc]
  have hComponentDigitBoxDist := dist_replicated_box_middle_eval_le D hExponent hs hs1 hU tileProjectivePair JB twistedPrefixPair J
  have hT := D.sc.hundred_le_scale
  have ht : 1 ≤ D.sc.T := by linarith
  have ht0 := zero_lt_one.trans_le ht
  have hb := D.g.base_scale_pos
  have hb1 : 1 ≤ D.g.β := (one_le_pow₀ ht).trans D.scale_capacity_bound.1.2.2.2.1
  have hTk : s.T = D.sc.T ^ k := hScale.trans D.power_scale_extension.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := hTk.symm ▸ le_self_pow₀ ht (by omega)
  have hst := ht.trans hTs
  have hcard : (card (κ × Fin D.N) : ℝ) ≤ s.T := by
    rw [card_prod, card_fin, cast_mul, hScale]
    exact D.card_mul_le_scale hk
  have hkc r (hr : r ≤ a) : k * r ≤ c :=
    by nlinarith
  have hSize α {r n : ℕ} (hr : r ≤ a) (hn' : n ≤ s.n + 2) :
      s.Y ^ s.n * (D.g.β * s.T) ^ (r * n) ≤ (D.M α : ℝ) := by
    refine le_trans ?_ (D.aux_prime_product_lower_bound.trans (cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos (D.M α)) (dvd_mul_right D.N₀ (D.u α)))))
    rw [hy, hn, hTk]
    have hY := D.sc.seven_le_upperY
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hb1 ht)
      (Nat.mul_le_mul (hkc r hr) (show n ≤ D.sc.n + 2 by omega)))
    rw [mul_assoc k, pow_mul _ k, mul_pow _ _ k]
    bound
  have hlog {q : ℕ} [NeZero q] (hq : q ∣ commonModulus) : (card w.D : ℝ) * log q ≤ s.T :=
    (mul_le_mul_of_nonneg_left (log_le_log (cast_pos.mpr (NeZero.pos q))
      (cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) hq))) (by positivity)).trans
        (D.dim_mul_log_full_modulus_le_z.trans (D.entropy_cap_le_T.trans hTs))
  have hRem (i : κ × Fin D.N) : log (card (D.RemainingCoordinates i.1)) ≤ s.T := by
    have e : card (D.RemainingCoordinates i.1) = (D.v₁ * D.v' i.1 * w.m0) ^ card w.D := by
      simp [ReplicatedDigitPairingData.RemainingCoordinates, modularBasisCoordinates, mul_pow]
    rw [e, cast_pow, log_pow]
    exact hlog (⟨D.M i.1, (hsplit i.1).trans (by ring)⟩)
  have hLocal α (Y : DigitSampleSpace → modularBasisCoordinates w.D (D.M α)) (hu : IsLocallyUniform Y) :
      conePairing (w.boxGaloisLifts (J α) Y) (kernelPartitionFiltration w.W fun o =>
        reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀ (w.liftBasisVariable 1 Y o)) ≤ 1 / s.T := by
    obtain ⟨hTileStart, hTileOrder, hTileEnd⟩ := D.tiles α
    obtain ⟨C, hC⟩ := exists_step_chain_for_limit_profile (D.rankProfile α) D.σ (n := s.n) D.constraint_height_mono hTileStart hTileOrder hTileEnd
      (by rw [hn]
          exact D.profile_depth_le_scale_depth α) s.one_le_digit_depth
    have hst : ∀ tau, (galoisIndexedStepBoxes D.σ (D.g.intervalBlockBox (D.iA α) (D.tileEnd α)) ((D.rankProfile α).rankDropPrefixBox (D.iA α)) tau).prefixAggregate =
        (C.S ((D.rankProfile α).n + 1) tau).prefixAggregate := by
      intro tau
      funext m μ
      unfold StepBoxUnion.prefixAggregate
      refine sum_congr rfl fun i _ => ?_
      rw [hC tau, C.field_equiv_apply_eq_pow]
      rfl
    have : NeZero (D.N₀ * D.u α) := ne_zero_level_modulus D α
    choose J' hJ' using fun τ => HasApproximateProjectivePair.of_scale_bounds w (J α τ) (hst τ)
    have hEq : w.boxGaloisLifts J' Y = w.boxGaloisLifts (J α) Y := by simp only [boxGaloisLifts, hJ']
    rw [← hEq]
    refine hcf w s D.g (HasAccurateFieldWindow.mono w (by omega) hAccurate)
      D.p₀ ?_ ?_ _ 1 D.σ ?_ (Nat.succ_pos _) (C.mono (by
      rw [D.lifted_base_prime_eq]
      refine D.exp_width_le_prime_mul_gap.trans (mul_le_mul_of_nonneg_left ?_ (cast_nonneg _))
      bound)) D.N₀ (D.u α) NeZero.one_le ?_ ?_
      (hSize α (by omega) le_rfl) (hlog ⟨w.m0 * (D.v₁ * D.v' α), (hsplit α).trans (by change _ = D.M α * _
                                                                                      ring)⟩) J' Y hu
    all_goals try rw [D.lifted_base_prime_eq]
    · exact D.base_prime_completely_split
    · exact D.base_prime_le_T.trans hTs
    · have := D.profile_depth_le_scale_depth α
      omega
    · exact Nat.Coprime.prod_left fun Q hQ =>
        (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.aux_prime_conditions Q hQ).2.1 (Subtype.ext h)
    · refine le_trans ?_ (D.tower_factor_lower_bound α)
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (cast_nonneg _) _)
      rw [hTk, ← pow_mul]
      exact pow_le_pow_right₀ ht (hkc cf (by omega))

  -- Split the sample and apply the Frobenius estimate.
  let e := Equiv.piCongrRight fun i : κ × Fin D.N => Equiv.ofBijective _
    (ModularSampleArithmetic.bijective_middle_outer_digits w.D _ _ _ (hsplit i.1))
  have hJoint : IsLocallyUniform (fun o i => (projectedComponent D X i o, D.replicatedOuterDigits X i o)) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hX e
  obtain ⟨correctionSampleType, sampleFintype, _, Z, compensator, hU,
    hCompensatorNonpos, hCompensatorFixedByAux, hSn, hSA, hPointwiseUpperBound⟩ :=
    hcap w s D.g (HasAccurateFieldWindow.mono w (by omega) hAccurate)
      ((inv_anti₀ ht0 hTs).trans D.inv_scale_le_eta) D.σ (κ × Fin D.N) hcard
      (fun i => D.iA i.1) (fun i => D.tileEnd i.1) (fun i => (D.tiles i.1).2)
      (fun i => (D.rankProfile i.1).rankDropPrefixBox (D.iA i.1)) (fun _ _ => rfl)
      (fun i j => by
        change (if j < D.iA i.1 then (D.rankProfile i.1).binomialLayer j else 0) ≤ _
        rw [hn]
        split
        · exact (Nat.sub_le _ _).trans (((D.rankProfile i.1).anti (Nat.zero_le j)).trans (D.profile_depth_le_scale_depth i.1))
        simp)
      (fun i j hj => ite_eq_right (not_lt.mpr hj)) (fun i => D.M i.1) (fun i => hSize i.1 (by omega) (by omega))
      (fun i => J i.1) (fun i => D.RemainingCoordinates i.1) hRem (projectedComponent D X) (D.replicatedOuterDigits X)
      hJoint D.Ps (fun p hp => by
        obtain ⟨h1, h2, h3, h4, -⟩ := D.frobenius_prime_conditions p hp
        refine ⟨h1, h2, h3.trans hTs, fun i => ?_⟩
        rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
        exact le_of_mul_le_mul_left (by linarith [h4 i.1]) hb)
      (fun i => D.s i.1) (fun i p => by
        rcases D.weight_eq_zero_or_in_range i.1 p with h | ⟨h1, h2⟩
        · rw [h]
          bound
        · exact ⟨(div_nonneg hb.le ht0.le).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs hb.le)⟩)
  have hFamilyCompatibility := (locally_uniform_pair_iff.mp hU).2.2
  have hXZ : IsLocallyUniform (fun o => ((fun i => X i o), Z o)) := by
    have hE : ∀ o, e.symm (fun i => (projectedComponent D X i o, D.replicatedOuterDigits X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using (DigitProbabilityLemmas.locally_uniform_comp_equiv hU (e.symm.prodCongr (Equiv.refl correctionSampleType)))
  let lifts := fun i : κ × Fin D.N => J i.1
  let U := projectedComponent D X
  let V := D.replicatedOuterDigits X
  let localData := w.toNumberFieldLocalShuktaData
  obtain ⟨huv, heuv⟩ := locally_uniform_pi_iff.mp hJoint
  have hmid i := DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := U i)
    (E' := V i) (huv i)
  obtain ⟨hlift, hbox⟩ := w.digit_box_component_and_joint_loci lifts U hmid
  have hu : IsDeterminedBy (fun o i => U i o) (fun o i => (U i o, V i o)) :=
    fun _ _ e => funext fun i => congrArg Prod.fst (congrFun e i)
  have hv : IsDeterminedBy (fun o i => V i o) (fun o i => (U i o, V i o)) :=
    fun _ _ e => funext fun i => congrArg Prod.snd (congrFun e i)
  have hV := hJoint.1.local_of_determined_by hv
  have hpart := partition_mem localData hJoint.1 hv
  have hfixed := (replicable_fixed_set_closure localData _).box _ ⟨hbox.1.mono hu, hbox.2⟩ _ hpart
  have hswap := w.digit_box_partition_interchange Z compensator hFamilyCompatibility
    (hbox.1.mono hu) hpart.1 hCompensatorNonpos hCompensatorFixedByAux
  have := D.refinedScale.hundred_le_scale
  have hRhoBound : 50 * s.e + 50 * sU.e ≤ (D.refinedScale.T ^ 5)⁻¹ := by
    rw [hOuterError, hError, hScale]
    rw [← mul_assoc, ← add_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ D.refinedScale.T) (by omega : 8 ≤ a))
    have h : 50 + 50 * D.refinedScale.T ^ 2 ≤ D.refinedScale.T ^ 3 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  refine ⟨_, compensator, correctionSampleType, sampleFintype, Z, hXZ, hfixed.2, hfixed.2.slopeMoment,
    hfixed.1.mono (fun _ _ eq => congrArg e eq), ?_, hCompensatorNonpos, hCompensatorNonpos.slopeMoment,
    hCompensatorFixedByAux, ?_, ?_, ?_, ?_⟩
  · -- Combine the component estimates by summing squared distances.
    obtain ⟨hu, he⟩ := locally_uniform_pi_iff.mp hX
    let I := κ × Fin D.N
    let tail (i : I) := tailDigits (componentModulus i.1) (D.v' i.1) (D := w.D) (q := commonModulus)
    let frame (i : I) := truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (D := w.D) (q := commonModulus)
    let outer (i : I) := outerDigits w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (D := w.D) (q := commonModulus)
    have cone (i : I) := replicable_fixed_set_closure localData (X i)
    have ha (i : I) : (tileProjectivePair i.1).Y (fun o => lowerFrameTruncation (componentModulus i.1) (X i o)) ∈
        replicableFixedSet localData (X i) := by
      have h := DigitProbabilityLemmas.locally_uniform_fst_of_pair
        (uniform_prefix_tail_digits (hFull i.1) (D.full_modulus_eq_component_mul_tail i.1) (hu i))
      exact ⟨((tileProjectivePair i.1).fix _ h).mono fun _ _ e => congrArg (lowerFrameTruncation _) e,
        (tileProjectivePair i.1).replication_bound _ h⟩
    have hb (i : I) : (JB i.1).Y (X i) ∈ replicableFixedSet localData (X i) :=
      ⟨(JB i.1).fix _ (hu i), (JB i.1).replication_bound _ (hu i)⟩
    have hm (i : I) : w.boxGaloisLifts (lifts i) (U i) ∈ replicableFixedSet localData (X i) :=
      let h := hlift i
      ⟨h.1.mono fun _ _ e => congrArg (middleDigits w.m0 (D.M i.1)) e, h.2⟩
    have part (i : I) {A : Type} (f : modularBasisCoordinates w.D commonModulus → A) :=
      partition_mem localData (V := fun o => f (X i o)) (he.1 i) fun _ _ e => congrArg f e
    have fold {A : I → Type} (f : ∀ i, modularBasisCoordinates w.D commonModulus → A i) :=
      (finset_box_partition_eq_joint localData (V := fun i o => f i (X i o))
        (IsIndependentDigitFamily.of_coordwise_factors he (fun i _ _ e => congrArg (f i) e)) (fun i => (he.1 i).comp (f i))).symm
    have hbt (i : I) := (cone i).box _ (hb i) _ (part i (tail i))
    have hab (i : I) := (cone i).box _ (ha i) _ (hbt i)
    simp only [ReplicatedDigitPairingData.combinedBoxSum, boxDigitPatternLifts,
      boxGaloisLiftFamilies, ← hTilePairEvaluationPreserved, ← hJB]
    erw [fold outer]
    rw [fold tail, fold frame, box_finset_boxes_of_indep localData he _ _ hb (fun i => part i (tail i)),
      box_finset_boxes_of_indep localData he _ _ ha hbt, box_finset_boxes_of_indep localData he _ _ hab (fun i => part i (frame i)),
      box_finset_boxes_of_indep localData he _ _ hm (fun i => part i (outer i))]
    have hsq := dist_sq_finset_box_of_indep localData he _ _
      (fun i => (cone i).box _ (hab i) _ (part i (frame i))) (fun i => (cone i).box _ (hm i) _ (part i (outer i)))
    have hle := hsq.le.trans (sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg ((hComponentDigitBoxDist i.1 (X i) (hu i)).trans hRhoBound) 2)
    rw [sum_const, card_univ, nsmul_eq_mul, card_prod, card_fin, cast_mul] at hle
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    exact hle
  · rw [← hScale]
    have hpow := pow_le_pow_right₀ hst (show cc ≤ base + 4 * a + 4 by omega)
    exact HasNearbyRationalFiltration.mono w hSA hpow (mul_le_mul_of_nonneg_left hpow hb.le) le_rfl
  · intro p hp
    rw [hswap, ReplicatedDigitPairingData.ν, local_family_of_finset_apply_of_mem _ (mem_union_left _ hp),
      ReplicatedDigitPairingData.localProbeFiltration, ite_eq_left hp]
    simpa only [hn, hScale, Nat.card_eq_fintype_card, mul_assoc] using! hPointwiseUpperBound p hp
  · have h := w.digit_box_partition_pairing_le lifts U V Z compensator hJoint hFamilyCompatibility
      hCompensatorFixedByAux
      (Y := fun i o => reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀ (w.liftBasisVariable 1 (U i) o))
      (fun i _ _ eq => by simp only [liftBasisVariable, eq])
      (θ := 1 / s.T) (fun i => hLocal i.1 (U i) (hmid i))
    rw [hScale] at h
    refine h.trans (le_of_eq ?_)
    simp only [Nat.card_eq_fintype_card, card_prod, card_fin]
    push_cast
    ring
  · rw [norm_sq_box localData hFamilyCompatibility hfixed hCompensatorFixedByAux,
      norm_sq_box localData (indep_pi_of_jointly_indep_factors heuv (A := U) (B := V) (fun _ _ _ e => congrArg Prod.fst e)
        (fun _ _ _ e => congrArg Prod.snd e) (fun i =>
          IsLocallyUniform.indep_generated_of_disjoint_supports (E := U i) (E' := V i) (huv i))) hbox (partitionFiltration_fixed_by_stabilizer hV),
      norm_sq_partitionFiltration hV, add_right_comm, ← hScale]
    have hS := pow_le_pow_left₀ (radial_norm_nonneg _) hSn 2
    rw [← pow_mul, show 4 * 2 = 8 by rfl] at hS
    have hNorm : radialNorm (w.boxGaloisLiftFamilies lifts U) ^ 2 ≤ 4 * s.T ^ 5 := by
      have hD : (card (L ≃ₐ[ℚ] L) : ℝ) ≤ s.T := by
        rw [PrimePowerResidueTower.card_galois_eq_card_basis w]
        exact (w.card_basis_index_le_field_constant.trans
          ((le_self_pow₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by decide)).trans D.scale_capacity_bound.2.2.2)).trans hTs
      have hN := (ZeroWeightPairingBounds.radial_norm_finset_box_le_sum w univ
        (fun i => w.boxGaloisLifts (lifts i) (U i))).trans (sum_le_sum fun i _ =>
          CombinedEvaluationBounds.combined_norm_le_card_mul_two_sqrt w (lifts i) (hmid i))
      rw [sum_const, card_univ, nsmul_eq_mul] at hN
      refine (pow_le_pow_left₀ (radial_norm_nonneg _) hN 2).trans ?_
      calc
        _ ≤ (s.T * (s.T * (2 * √s.T))) ^ 2 := by gcongr
        _ = _ := by simp only [mul_pow, sq_sqrt (ht0.le.trans hTs)]
                    ring
    have hH : H (fun o i => V i o) ≤ s.T ^ 2 := by
      refine (entropy_le_log_fintype_card hV).trans ?_
      rw [Fintype.card_pi, Nat.cast_prod, log_prod (fun i _ => by positivity)]
      refine (sum_le_sum fun i _ => hRem i).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, pow_two]
      bound
    have h8 : 0 ≤ s.T ^ 8 := by positivity
    linarith [pow_le_pow_right₀ hst (by decide : 5 ≤ 8), pow_le_pow_right₀ hst (by decide : 2 ≤ 8), mul_le_mul_of_nonneg_left s.hundred_le_scale h8]

namespace EquivariantRankArrow
variable (w : ShuktaAnalyticData L)

theorem gridBoxEstimate {firstRationalApproximation secondRationalApproximation boxA boxB phi1 phi2 : w.W.M.F} {R B B1 δ E degreeA degreeB : ℝ} (ν : w.PrimeLocalPointFamily)
    (hA : w.IsRat firstRationalApproximation R B) (hB : w.IsRat secondRationalApproximation R B) (hFirstDegree : w.localPointAdjustedFiltrationDegree ν firstRationalApproximation ≤ degreeA) (hSecondDegree : w.localPointAdjustedFiltrationDegree ν secondRationalApproximation ≤ degreeB)
    (hFirstDist : dist firstRationalApproximation boxA ≤ E) (hSecondDist : dist secondRationalApproximation boxB ≤ E) (hFirstRemainderCentered : phi1.slopeMoment = 0) (hSecondRemainderCentered : phi2.slopeMoment = 0)
    (hPhi1 : w.HasNearbyRationalFiltration phi1 R B1 δ) (hPhi2 : w.HasNearbyRationalFiltration phi2 R B1 δ) (hR : 1 ≤ R) (hDelta : 0 < δ) (hDelta1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B1 + 100 * w.fieldConstant * R * log (100 * R / δ)) ∧
      dist y ((boxA ⊞₂ (boxB ⊞₂ phi1)) ⊞₂ phi2) ≤ 2 * E + 30 * δ ∧
      w.localPointAdjustedFiltrationDegree ν y ≤ degreeA + degreeB + 2 * B1 - digitBoxSum ν phi1 - digitBoxSum ν phi2 + 100 * w.fieldConstant * R * log (100 * R / δ) +
        30 * δ * w.weightedLocalPointDistance ν := by
  obtain ⟨v1, hv1, hFirstBoxOrdinaryDegree, hFirstBoxAdjustedDegree⟩ :=
    exists_finite_probe_bound w (S := R + R + 4) (E := δ + 8 * δ) hB hFirstRemainderCentered hPhi1 hDelta hDelta1 hR hR rfl rfl
  obtain ⟨v2, hv2, hSecondBoxOrdinaryDegree, hSecondBoxAdjustedDegree⟩ :=
    exists_finite_probe_bound w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv1.mean ⟨v1, ⟨hv1.fin, hv1.mean, hv1.range, le_rfl⟩, by simp⟩ hDelta hDelta1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, hNormSqUpper⟩ :=
    exists_finite_probe_bound w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv2 hSecondRemainderCentered hPhi2 hDelta hDelta1
      (by linarith) hR rfl rfl
  have hc : 0 < w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have penalty (t : ℝ) (ht : 0 < t) (ht' : 2 * t ≤ 100 * R) : w.fieldConstant * t * log (2 * t / δ) ≤ w.fieldConstant * t * log (100 * R / δ) := by
    gcongr
  have h1 := penalty (R + R + 4) (by linarith) (by linarith)
  have h2 := penalty (R + 2 * (R + R + 4) + 4) (by linarith) (by linarith)
  have h3 := penalty (2 * (R + 2 * (R + R + 4) + 4) + R + 4) (by linarith) (by linarith)
  have hK : 0 ≤ w.fieldConstant * log (100 * R / δ) * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le (log_nonneg (by rw [le_div_iff₀ hDelta]
                                                                                                                    linarith))) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv1.ht]
  · have step {x y z u v : w.W.M.F} {a b c : ℝ} (h : dist x (y ⊞₂ z) ≤ a)
        (hy : dist y u ≤ b) (hz : dist z v ≤ c) :=
      (dist_triangle x _ (u ⊞₂ v)).trans (add_le_add h
        ((dist_box_le_sum_dist y z u v).trans (add_le_add hy hz)))
    exact (step hdy (step hSecondBoxOrdinaryDegree hFirstDist (step hFirstBoxOrdinaryDegree hSecondDist (dist_self phi1).le)) (dist_self phi2).le).trans (by linarith)
  · have hd1 : w.localPointAdjustedFiltrationDegree ν v1 = w.numberFieldFiltrationDegree v1 - digitBoxSum ν v1 := rfl
    linarith [hFirstBoxAdjustedDegree ν, hSecondBoxAdjustedDegree ν, hNormSqUpper ν, mul_nonneg hDelta.le (GaloisShuktaAnalysis.filtration_bound_of_equivariant_arrow ν)]

end EquivariantRankArrow

namespace ReplicatedDigitPairingData

open Classical in
def RationalBound (cChain : ℕ) : Prop :=
    ∀ {w c c1 k κ} [Fintype κ] [DecidableEq κ] {componentModulus}
      [∀ α, NeZero (componentModulus α)] {commonModulus} [NeZero commonModulus] (D : ReplicatedDigitPairingData (L := L) w c c1 k κ componentModulus commonModulus), cChain ≤ c1 → 20 * c1 + 1 ≤ c →
    ∀ X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus, IsLocallyUniform (fun o i => X i o) →
    let R1 := (D.N * D.R * D.sc'.T) ^ cChain
    let m1 := (D.N * D.R * D.sc'.T * log (D.g.β * D.sc'.G)) ^ cChain
    ∃ firstRationalApproximation secondRationalApproximation : w.W.M.F,
      w.IsRat firstRationalApproximation R1 (D.N * D.boxBoundA + R1) ∧
      dist firstRationalApproximation (w.boxDigitPatternLifts (fun i => D.tileProjectivePair i.1) (fun i o => lowerFrameTruncation (componentModulus i.1) (X i o))) ≤
        4 * w.fieldConstant * (D.ε + 1 / D.sc'.T) * sqrt (card κ * D.N) ∧
      w.localPointAdjustedFiltrationDegree (D.ν X) firstRationalApproximation ≤ D.N * (D.boxBoundA - ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * ∑ α,
        ((D.g.intervalBlockBox (D.iA α) (D.tileEnd α)).valuationFiltrationPairingSum (D.g.β * exp (D.tileEnd α * D.g.η)) (D.extendedLocalWeight α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.fieldConstant * D.ε * D.extendedWeightCap p * sqrt D.z)) + m1 ∧
      w.IsRat secondRationalApproximation R1 (D.N * D.boxBoundB + R1) ∧
      dist secondRationalApproximation (w.boxDigitPatternLifts (fun i => D.JB i.1) X) ≤
        4 * w.fieldConstant * (D.ε + 1 / D.sc'.T) * sqrt (card κ * D.N) ∧
      w.localPointAdjustedFiltrationDegree (D.ν X) secondRationalApproximation ≤ D.N * (D.boxBoundB - ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * ∑ α,
        (((D.rankProfile α).rankDropPrefixBox (D.iA α)).valuationFiltrationPairingSum (D.g.β * exp (D.iA α * D.g.η)) (D.extendedLocalWeight α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.fieldConstant * D.ε * D.extendedWeightCap p * sqrt D.z)) + m1

open Classical in
/-- Rational witnesses for the two replicated digit boxes satisfy approximation and adjusted degree bounds at a common radius. -/
theorem exists_rational_digit_box_witnesses (hC : HasAdjustedDegreeBoxEstimate L) :
    ∃ cChain, RationalBound (L := L) cChain := by
  rcases hC with ⟨r, F⟩
  use r
  intro w c d k κ _ _ q _ m _ E hr hc X hX
  -- Keep the bundled data for the lemmas about moduli and local probes.
  let D := E
  cases E with
  | mk s s1 g n1 w1 T1 e1 t1 G1 l1 Y1 cap0 _ σ _ _ _ _ _ hc0
      _ profile ia tile _ _ til _ _ dep qs aux _ v _ z fact fq _ rad prod total budget tj jb
      _ _ _ _ ap aj ro rb ag bg en el ps fp _ _ wg wc cp _ low high
      _ S u _ _ inner _ un uw ut ue uv uG ul uy =>
    rcases inner with ⟨hw, hn, hl, hy, ht, hu, hv, _, herr, he, hg, hcost, hwin⟩
    have two := D.two_le_pairing_scale_T
    have t := le_trans one_le_two two
    have t0 := lt_of_lt_of_le zero_lt_one t
    have tt := le_trans (le_self_pow₀ t (by decide)) ht.ge
    have t' := le_trans t tt
    have b := D.one_le_pairing_beta
    have b0 := g.base_scale_pos
    have y : 1 ≤ s.Y := by bound [s.seven_le_upperY]
    have yn := le_self_pow₀ y (ne_of_gt s.one_le_digit_depth)
    have P := one_le_pow₀ t' (n := d)
    have e := le_trans (le_mul_of_one_le_left s.entropy_drop_pos.le P) he
    have G := le_trans (le_mul_of_one_le_left (le_trans t0.le s.scale_le_size_bound) P) hg
    -- If d were zero, the error would be 1, contradicting the scale bound.
    -- Thus the original exponent r suffices even when r is zero.
    have hd : d ≠ 0 := by
      rintro rfl
      have h := inv_lt_one_of_one_lt₀ $ lt_of_lt_of_le one_lt_two $ le_trans two tt
      simpa [herr, h.not_ge] using S.error_le_scale_bound
    have hR := le_trans (le_self_pow₀ ro (by omega)) $ le_trans rb $
      le_trans (le_self_pow₀ b hd) $ le_trans (by bound) hcost

    -- Use the product of auxiliary primes to bound each component modulus.
    have tau := S.mismatch_tolerance_pos
    have nz := OuterDigitEntropy.middle_tail_moduli_ne_zero D
    have vn i := NeZero.mk (nz i).2
    have qm i : (q i : ℝ) ≤ m := by rw [fq]
                                    exact_mod_cast Nat.le_mul_of_pos_right _ NeZero.one_le
    have N i := le_trans prod $ cast_le.mpr $ Nat.le_of_dvd (NeZero.pos (q i)) $ by
      rw [fact]
      iterate 2 apply dvd_mul_of_dvd_left
      simp
    have om i := Nat.mul_pos w.uniform_field_degree_estimates.clearing_integer_pos $ Nat.pos_of_ne_zero (nz i).1
    have htau i : 10 * card w.D * s.Y ^ s.n ≤ S.τ * q i := by
      apply le_trans _ (mul_le_mul hv (N i) (by positivity) tau.le)
      rw [le_inv_mul_iff₀ b0, mul_comm (10 * _), mul_left_comm]
      gcongr
      apply le_trans _ (le_self_pow₀ (by bound) (by simp
                                                    omega))
      gcongr
      have h := w.uniform_field_degree_estimates.hundred
      apply le_trans _ cap0.2.2.2
      apply le_trans _ (pow_le_pow_right₀ (by bound) (by decide : 2 ≤ 10))
      nlinarith only [h, w.card_basis_index_le_field_constant]

    -- Rescaling each pair preserves its projective coordinates.
    let A i := g.intervalBlockBox (ia i) (tile i)
    let B i := (profile i).rankDropPrefixBox (ia i)
    have pairA i : ∃ J : w.HasApproximateProjectivePair u 1 (q i) (A i).prefixAggregate,
        J.Y = (tj i).Y := by
      rw [g.interval_block_box_prefix_aggregate (til i).2.2]
      apply (tj i).rescaleRank w
      all_goals simp [*, -fact, -ht, -herr]
      · simpa
      exact le_trans (by gcongr) (htau i)
    have pairB i : ∃ J : w.HasApproximateProjectivePair S σ m (B i).prefixAggregate,
        J.Y = (jb i).Y := by
      rcases til i with ⟨_, a,b⟩
      rw [(profile i).rank_drop_box_prefix_aggregate (a.trans b)]
      apply (jb i).rescaleRank w
      any_goals assumption
      rw [hy, hn]
      apply le_trans (htau i)
      bound
    choose J hJ using pairA
    choose K hK using pairB

    have W := hwin.mono w hr
    have FA := F _ _ _ (W.of_compatible_scale w uw ut ue uv ul uy) 1 κ
    have FB := F _ _ _ W σ κ
    simp only [ut, uG, uy, un, pow_one, hy, hn] at FA FB
    have card := le_trans hc0 tt
    have hz := le_trans budget tt
    have := g.log_step_pos
    let H (j : ℕ) := g.β * exp (j * g.η)
    rcases D.exists_small_divisors_of_probe_ideals hc with ⟨f, hf⟩
    have size := le_trans (pow_le_pow_right₀ t' hr) D.aux_weight_lower_bound

    -- Both estimates use the same prime, ideal, weight and replication bounds.
    refine' (fun (large : ∀ i, _ ≤ (q i : ℝ)) oq hP I hwts cap pos nb ↦
      let ⟨x, rx, dx, gx⟩ := FA card A (by simp [A, IsScaledIntegral.intervalBlockBox, apply_ite (· ≤ 1)])
        (H ∘ tile) _
        q z (fun i ↦ le_trans (by gcongr) (large i)) _ hz
        J _ _ _ (HasRationalDigitBoxApproximation.mono_digit_box_approximation_bounds _ hJ ap)
        ro hR (le_trans ag G) en el
        _ om oq
        _ hP f D.probeIdeal I D.extendedLocalWeight D.extendedWeightCap hwts cap pos _ size nb
        (fun i ↦ w.D → ZMod (v i)) _ _ _
        (DigitProbabilityLemmas.locally_uniform_comp_equiv hX $ Equiv.piCongrRight fun k ↦ Equiv.ofBijective _ $
          ModularSampleArithmetic.bijective_prefix_tail_digits _ _ _ (fq k.1))
        (D.ν X) rfl _
      let ⟨x', rx'⟩ := FB card B (by
          intro i j
          have := le_trans ((profile i).anti (Nat.zero_le j)) (dep i)
          simp [B, EquivariantLimitData.rankDropPrefixBox, EquivariantLimitData.binomialLayer]
          split <;> omega)
        (H ∘ ia) _
        _ z (fun i ↦ le_trans (large i) (qm i)) (fun _ ↦ total) hz
        K _ _ _ (HasRationalDigitBoxApproximation.mono_digit_box_approximation_bounds _ hK aj)
        ro hR (le_trans bg G) en el
        _ om (fun i ↦ le_trans (oq i) (qm i))
        _ hP _ _ I _ _ hwts cap pos _ size nb
        (fun _ ↦ Unit) (fun _ ↦ by simpa using D.entropy_cap_nonneg) _ _
        (DigitProbabilityLemmas.locally_uniform_comp_equiv hX $ Equiv.piCongrRight fun _ ↦ (Equiv.prodPUnit _).symm)
        _ rfl _
      by
        simp only [boxDigitPatternLifts, hJ, hK] at dx rx'
        exact ⟨x, x', rx, dx, gx, rx'⟩) _ _ _ _ _ _ _ _

    -- Prove those shared bounds first, then group the two boxes' remaining goals.
    rotate_left 4
    · intro i
      apply le_trans _ (N i)
      rw [mul_pow, mul_pow, ht, ← pow_mul]
      gcongr 3 <;> nlinarith only [hr,hc]
    · intro i
      rw [PrefixProbeFiltrations.component_modulus_eq_base_mul_M_mul_v D, ht, ← pow_mul]
      push_cast
      gcongr 1
      apply le_trans _ rad
      gcongr
      omega
    · intro a ha
      apply le_trans _ tt
      rcases mem_union.mp ha with h | h
      · exact le_trans (le_self_pow₀ (mod_cast a.1.P.2.one_lt.le) w.card_basis_index_pos.ne') (fp a h).2.2.1
      exact (aux _ ((mem_lifts_over_primes ..).1 h)).2.2.1
    · intro a ha
      apply (hf a ha).imp_right
      repeat apply And.imp_right
      exact fun u i ↦ le_trans (by gcongr) (u i)
    · intro i a
      unfold extendedLocalWeight
      split_ifs
      · exact (wg i a).imp_right fun h ↦ ⟨le_trans (by gcongr) h.1, le_trans h.2 (by gcongr)⟩
      · exact .inr ⟨le_trans (by gcongr) low, le_trans high (by gcongr)⟩
      simp
    · unfold extendedLocalWeight extendedWeightCap
      bound
    · intro a
      unfold extendedWeightCap
      split_ifs
      · bound
      · exact le_trans (by positivity) low
      rfl
    · apply le_trans D.aux_weight_size_bound
      apply le_trans _ cap0.1.2.2.2.1
      apply le_trans _ (pow_le_pow_right₀ t hc)
      rw [pow_succ, pow_mul, ← ht]
      nlinarith only [two,P]

    -- Bound the logarithms for the component modulus and the tail digits.
    any_goals
      intro i
      try rw [card_fun, ZMod.card, cast_pow, log_pow]
      apply le_trans _ total
      gcongr 2
      · exact_mod_cast NeZero.pos _
      first | apply qm | rw [fq]
                         exact_mod_cast Nat.le_mul_of_pos_left _ NeZero.one_le
    -- Both box heights increase with the endpoint.
    any_goals
      intro i j _ _ hf
      simp [A, B, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, H] at hf ⊢
      gcongr
      norm_cast
      omega
    all_goals
      intro a ha
      erw [ν, local_family_of_finset_apply_of_mem _ ha]
    · erw [D.box_sum_full_quotients_eq_local_probe hX ha]
    · erw [D.box_sum_prefix_quotients_eq_local_probe hX ha]

end ReplicatedDigitPairingData
theorem scalar_extension_compatibility (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus) (hc1 : 100 ≤ c1) (hk : 20 * c1 + 2 ≤ k)
    {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus} (hX : IsLocallyUniform fun o i => X i o) :
    ∃ B1 B2 : ℝ, 0 ≤ B1 ∧ B1 ≤ (D.N * D.refinedScale.T) ^ (c1 + 2) ∧ 0 ≤ B2 ∧ B2 ≤ (D.N * D.refinedScale.T) ^ (c1 + 2) ∧
      w.HasNearbyRationalFiltration (kernelPartitionFiltration w.W fun o i => tailDigits (componentModulus i.1) (D.v' i.1) (X i o)) (D.refinedScale.T ^ (c1 + 110)) B1
        (D.refinedScale.T ^ 20)⁻¹ ∧
      w.HasNearbyRationalFiltration (kernelPartitionFiltration w.W fun o i => truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (X i o)) (D.refinedScale.T ^ (c1 + 110)) B1
        (D.refinedScale.T ^ 20)⁻¹ ∧
      w.HasNearbyRationalFiltration ((⌈D.refinedScale.T ^ 10⌉₊ : ℝ).toNNReal • D.auxResidueFiltration X) (D.refinedScale.T ^ (c1 + 110)) B2 (D.refinedScale.T ^ 20)⁻¹ := by
  set S := D.refinedScale.T
  have h100 : 100 ≤ S := D.refinedScale.hundred_le_scale
  have hS1 : 1 ≤ S := by linarith
  have hS0 := zero_lt_one.trans_le hS1
  have hTS : D.sc.T ≤ S :=
    (le_self_pow₀ (by linarith [D.sc.hundred_le_scale]) (by omega : k ≠ 0)).trans_eq D.power_scale_extension.2.2.2.2.1.symm
  have data_const_le_T := ((le_self_pow₀ (by linarith [w.uniform_field_degree_estimates.hundred] : 1 ≤ w.fieldConstant)
    (by decide)).trans D.scale_capacity_bound.2.2.2).trans hTS
  have hSecondEntropyBound : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp [card_fun, card_prod, card_fin, ZMod.card, cast_pow,
   log_pow, cast_mul, pow_two]
    exact mul_le_mul (D.card_mul_le_scale hk) (D.dim_mul_log_full_modulus_le_z.trans
      (D.entropy_cap_le_T.trans hTS)) (by positivity) hS0.le
  have approx {Γ : Type} {Z : DigitSampleSpace → Γ} (hz : IsDeterminedBy Z (fun o i => X i o))
      {δ : ℝ} (hDelta : 0 < δ) (hd : δ ≤ 1) :=
    scaled_comparison_norm_le w (hX.1.local_of_determined_by hz) hS1 hDelta hd
      ((entropy_le_of_fiber_imp hX.1 hz).trans hSecondEntropyBound)
  set e : ℝ := (S ^ 20)⁻¹ with hApproxToleranceDef
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by bound
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c1 + 110) := by
    rw [hApproxToleranceDef, div_inv_eq_mul]
    calc _ ≤ S * S ^ 2 * S ^ 20 := by bound
      _ ≤ _ := by rw [← pow_succ', ← pow_add]
                  exact pow_le_pow_right₀ hS1 (by omega)
  have hLiftDegreeBound : w.fieldConstant * (S + 1) ≤ S ^ 3 := by
    nlinarith
  have hPowerOrMembershipBound : ∀ m : ℕ, m ≤ c1 + 2 → S ^ m ≤ (D.N * S) ^ (c1 + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le (one_le_cast.2 D.replicated_card_bound)) _)
  let ρ := ⌈S ^ 10⌉₊
  have hEnlargedRadiusBound : (1 : ℝ) ≤ ρ := by aesop
  have hErrorParameterBound : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    linarith [(ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le, one_le_pow₀ (n := 10) hS1]
  have hRhoNonneg : (0 : ℝ) < ρ := by linarith
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, hPowerOrMembershipBound 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ S * S ^ 10 * S ^ 3 := by gcongr
                                      nlinarith
      _ ≤ _ := by grind
  iterate 2 exact HasNearbyRationalFiltration.mono w (approx (fun _ _ h => funext fun i => congrArg _ (congrFun h i)) he0 he1) hrange hLiftDegreeBound le_rfl
  · have hz : IsDeterminedBy (fun o i => D.auxResidueProbe X i o) (fun o i => X i o) := by
      intro o o' h
      funext i
      simp [ReplicatedDigitPairingData.auxResidueProbe, ReplicatedDigitPairingData.liftedMiddleDigits,
    ReplicatedDigitPairingData.replicatedOuterDigits, liftBasisVariable,
    show X i o = X i o' from congrFun h i]
    have hA := HasNearbyRationalFiltration.smul w
      (approx hz (div_pos he0 hRhoNonneg) ((div_le_one hRhoNonneg).mpr (he1.trans hEnlargedRadiusBound))) ((ρ : ℝ).toNNReal)
    rw [coe_toNNReal _ (cast_nonneg _)] at hA
    refine HasNearbyRationalFiltration.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [hApproxToleranceDef]
        field_simp
      rw [e1]
      calc _ ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ ≤ S * S ^ 42 := by nlinarith [pow_pos hS0 42]
        _ ≤ _ := by rw [← pow_succ']
                    exact pow_le_pow_right₀ hS1 (by omega)
    · gcongr
    · exact le_of_eq (by field_simp)

/-- Bounds log (g.β * s0.G) by s0.T from scale-grid compatibility with c1 ≥ 100. -/
theorem log_beta_mul_G_le_T {s0 : DigitApproximationScales} {g : IsScaledIntegral} {c1 : ℕ} (hc1 : 100 ≤ c1) (hr : HasAccurateScaledWindow c1 s0 g) :
    log (g.β * s0.G) ≤ s0.T := by
  have hT := s0.hundred_le_scale
  have hRequiredSideCondition : 0 < s0.G := by linarith [s0.scale_le_size_bound]
  have hb := g.base_scale_pos
  have hβ := (one_le_pow₀ (by linarith : 1 ≤ s0.T)).trans hr.2.2.2.1
  have h1 := log_le_log (pow_pos (mul_pos hb (by linarith)) c1)
    (hr.2.2.2.2.2.1.trans s0.lambda_le_upperY_sq)
  rw [log_pow, log_pow, log_mul hb.ne' (by linarith)] at h1
  push_cast at h1
  have hc : (100 : ℝ) ≤ c1 := mod_cast hc1
  have hRepresentationEq := s0.twenty_mul_log_G_div_e_le
  rw [log_div hRequiredSideCondition.ne' s0.entropy_drop_pos.ne'] at hRepresentationEq
  have he := log_nonpos s0.entropy_drop_pos.le (s0.error_le_scale_bound.trans (by bound))
  rw [log_mul hb.ne' hRequiredSideCondition.ne']
  linarith [s0.log_upperY_le_scaleT, mul_le_mul_of_nonneg_right hc (log_nonneg hβ),
    mul_nonneg (cast_nonneg c1) (log_nonneg (by linarith : 1 ≤ s0.T))]

namespace ReplicatedDigitPairingData
variable (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus)

set_option maxHeartbeats 800000 in
open Classical in
/-- The replicated degree comparison and auxiliary prime pairing bounds yield the prime weighted inequality with the prescribed scale costs. -/
theorem prime_weighted_le_of_replicated_bounds {cChain cG : ℕ}
    (hRationalDigitWitnesses : RationalBound (L := L) cChain)
    (hAdjustedScaleData : CompensatorBound (L := L) cG)
    (hChainExponent : cChain ≤ c1) (hCompExponent : cG ≤ c1) (hc1 : 100 ≤ c1)
    (hk : 20 * c1 + 2 ≤ k) (hPowerBudget : k * c1 + 1 ≤ c) (hSmall : 20 * c1 + 1 ≤ c)
    (hc : 1000 * (cChain + 2) * (k + 2) * (c1 + 2) ≤ c) :
    let hi : κ → ℝ := fun α => D.g.β * exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * exp (D.tileEnd α * D.g.η)
    ∑ p ∈ D.Ps, w.normalizedPrimeLogWeight p * ∑ α,
        ((D.g.intervalBlockBox (D.iA α) (D.tileEnd α)).valuationFiltrationPairingSum (top α) (D.s α p) p.1.P +
          ((D.rankProfile α).rankDropPrefixBox (D.iA α)).valuationFiltrationPairingSum (hi α) (D.s α p) p.1.P - D.s α p * log (p.1.P : ℕ)) ≤
      D.boxBoundA + D.boxBoundB - (1 - D.g.η) * log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.normalizedPrimeLogWeight p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.fieldConstant ^ 2 * D.ε * D.primeWeightCap p * sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        card κ * (10 ^ 4 * w.fieldConstant ^ 2 * D.ε * D.a₂ * sqrt D.z *
          log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  intro hi top
  obtain ⟨E, -, -, hE, -⟩ := exists_fresh_uniform_block (κ × Fin D.N → modularBasisCoordinates w.D commonModulus) ∅
  let X := fun i o => E o i
  have hX : IsLocallyUniform fun o i => X i o := hE
  obtain ⟨firstRationalApproximation, secondRationalApproximation, hyA, hFirstDist, hFirstDegree, hyB, hSecondDist, hSecondDegree⟩ := hRationalDigitWitnesses D hChainExponent hSmall X hX
  obtain ⟨ŷ, compensator, correctionSampleType, _, Z, hJointUniform, hCombinedApproxReplicationBound, hCombinedApproxCentered, hCombinedApproxFixedBySamples, hBoxDist, hS1, hS2, hCompensatorFixed, hCompensatorNear, hcap, hip, hNormPreservation⟩ :=
    hAdjustedScaleData D hCompExponent hk hPowerBudget X hX
  obtain ⟨B1, B2, hDigitRemainderBudgetNonneg, hB1, hTargetBudgetNonneg, hB2, hPhi1, hPhi2, hScaledTargetNearbyRational⟩ := scalar_extension_compatibility D hc1 hk hX
  obtain ⟨-, -, -, -, hVeq, -⟩ := D.power_scale_extension
  set V := D.refinedScale.T
  obtain ⟨-, -, -, -, hUeq, -, -, -, -, -, hG, -⟩ := D.inner'
  have hNup := D.aux_weight_size_bound
  set U := D.sc'.T
  have hV1 : (1 : ℝ) ≤ V := by linarith [D.refinedScale.hundred_le_scale]
  have hFieldOne : 1 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hU1 : 1 ≤ U := by linarith [D.sc'.hundred_le_scale]
  have hN1 : (1 : ℝ) ≤ D.N := one_le_cast.2 D.replicated_card_bound
  let R1 : ℝ := (D.N * D.R * U) ^ cChain
  have hWitnessRadiusGeOne : 1 ≤ R1 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.one_le_box_radius) hU1)
  let radius : ℝ := max R1 (V ^ (c1 + 110))
  let budget := D.N * D.sc.G + R1 + D.g.β * V ^ c1
  have hRadius : 1 ≤ radius := le_max_of_le_left hWitnessRadiusGeOne
  have hb := D.g.base_scale_pos
  have hg0 : 0 ≤ D.sc.G := by linarith [D.sc.hundred_le_scale, D.sc.scale_le_size_bound]
  have hBudgetNonneg : 0 ≤ budget := by positivity
  have hRs : radius ≤ R1 + V ^ (c1 + 110) :=
    max_le_add_of_nonneg (by positivity) (by positivity)
  have hBs : budget ≤ D.N * D.sc.G + R1 + D.g.β * V ^ c1 := le_rfl
  have within {x : ℝ} (h : x ≤ D.sc.G) : D.N * x + R1 ≤ budget :=
    (add_le_add_left (mul_le_mul_of_nonneg_left h (cast_nonneg D.N)) _).trans (le_add_of_nonneg_right (by positivity))
  have hDelta : (0 : ℝ) < (V ^ 20)⁻¹ := by positivity
  have hDelta1 : (V ^ 20)⁻¹ ≤ 1 := by bound
  let ρ : ℝ := ⌈V ^ 10⌉₊
  have hRhoPos : 0 < ρ := by positivity
  have hLogArgumentGeOne : 0 ≤ log (100 * radius / (V ^ 20)⁻¹) := by
    apply log_nonneg
    rw [div_inv_eq_mul]
    bound
  have hTargetApproxRadiusLeCommon : V ^ (c1 + 110) ≤ 22 * radius + 56 := by
    grind
  have supported {x : w.W.M.F} {r b e r' b' : ℝ} (h : w.HasNearbyRationalFiltration x r b e)
      (hr : r ≤ r') (hb : b ≤ b') :
      ∃ y : w.W.M.F, w.IsRat y r' b' ∧ HasFiniteRenamingSupport y ∧ dist y x ≤ e :=
    let ⟨y, hy, hd⟩ := h
    ⟨y, hy.mono hr hb, Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness hy.fin, hd⟩
  have hCost : D.g.β * V ^ cG ≤ budget :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 hCompExponent)
      hb.le).trans (le_add_of_nonneg_left (by positivity))
  have hCompensatorRationalApprox := supported hCompensatorNear
    ((pow_le_pow_right₀ hV1 (by omega : cG ≤ c1 + 110)).trans hTargetApproxRadiusLeCommon)
    (show _ ≤ 2 * budget + 2 * B1 + 100 * w.fieldConstant * radius *
      log (100 * radius / (V ^ 20)⁻¹) from le_add_of_le_of_nonneg (by linarith) (by positivity))
  have hFa := supported hScaledTargetNearbyRational hTargetApproxRadiusLeCommon le_rfl
  simp only [sub_sub] at hFirstDegree hSecondDegree
  have heps := D.box_error_nonneg
  have hBoxErrorNonneg : 0 ≤ (V ^ 5)⁻¹ * sqrt (card κ * D.N) := by positivity
  have hMainAuxIndep := IsLocallyUniform.indep_generated_of_disjoint_supports hJointUniform
  have centered {A : Type} (f : (κ × Fin D.N → modularBasisCoordinates w.D commonModulus) → A) :
      (kernelPartitionFiltration w.W fun o => f (fun i => X i o)).slopeMoment = 0 :=
    (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local (hX.1.comp f))).1
  obtain ⟨y, hyR, hApproximationIdentity, hyU⟩ := EquivariantRankArrow.gridBoxEstimate w (D.ν X)
    (hyA.mono (le_max_left _ _) (within D.box_bound_a_le_G))
    (hyB.mono (le_max_left _ _) (within D.box_bound_b_le_G))
    hFirstDegree hSecondDegree hFirstDist hSecondDist
    (centered fun x (i : κ × Fin D.N) => tailDigits (componentModulus i.1) (D.v' i.1) (x i))
    (centered fun x (i : κ × Fin D.N) => truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (x i))
    (HasNearbyRationalFiltration.mono w hPhi1 (le_max_right _ _) le_rfl le_rfl)
    (HasNearbyRationalFiltration.mono w hPhi2 (le_max_right _ _) le_rfl le_rfl)
    hRadius hDelta hDelta1
  have hwt := EquivariantRankArrow.local_place_weight_nonneg w.toNumberFieldLocalShuktaData
  have ha2 : 0 ≤ D.a₂ :=
    le_trans (div_nonneg hb.le (by linarith [D.sc.hundred_le_scale])) D.replicated_log_size_le
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := local_family_of_finset_supp _ _
  have hdisj := D.disjoint_main_aux_lifts
  have hAuxProbe : ∀ p ∈ D.P₂, D.localProbeFiltration X p = D.a₂.toNNReal • D.auxResidueFiltration X := fun p hp => by
    simp only [ReplicatedDigitPairingData.localProbeFiltration, ite_eq_right (disjoint_right.mp hdisj hp)]
  obtain ⟨hF0, hReplicationBoundScaledZ, hShiftPartitionFixedByJoint⟩ := D.aux_filtration_mean_and_symmetries hX
  have key := EquivariantRankArrow.local_degree_bound_of_indep w.toNumberFieldLocalShuktaData w.uniform_field_degree_estimates hX.1 hMainAuxIndep.2.1 hMainAuxIndep (D.ν X) hdisj hsupp (D.localProbeFiltration X) (fun p hp => local_family_of_finset_apply_of_mem _ (hsupp ▸ hp))
    (fun p _ => ⟨D.local_probe_replication_bound hX p, D.local_probe_filtration_compatible hX p, D.local_probe_fixed_by_stabilizer hX p⟩) hAuxProbe hF0 hReplicationBoundScaledZ hShiftPartitionFixedByJoint le_rfl hyR (Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness hyR.fin) ((dist_triangle y (D.combinedBoxSum X) ŷ).trans (add_le_add hApproximationIdentity hBoxDist))
    hCombinedApproxReplicationBound hCombinedApproxCentered hCombinedApproxFixedBySamples hyU hS1 hS2 hCompensatorFixed
    hCompensatorRationalApprox hFa (by linarith) (by positivity) hTargetBudgetNonneg (by positivity) hDelta hDelta1
    (toNNReal_pos.mpr hRhoPos)
  rw [coe_toNNReal _ ha2, coe_toNNReal _ hRhoPos.le] at key
  have h1 := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 := sum_le_sum (s := D.P₂) fun p _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hip (div_le_div_of_nonneg_right hNormPreservation
      (show 0 ≤ 2 * ρ by positivity))) ha2) (hwt p)
  have h3 := D.outer_log_card_sum_le_digit_box_sums hX
  have main α p (hp : p ∈ D.Ps) : D.extendedLocalWeight α p = D.s α p := by grind [extendedLocalWeight]
  have aux α p (hp : p ∈ D.P₂) : D.extendedLocalWeight α p = D.a₂ := by
    simp [extendedLocalWeight, hp, disjoint_right.mp hdisj hp]
  simp +contextual only [sum_union hdisj, main, aux] at h3
  simp only [mul_add, sum_add_distrib, ← mul_sum] at h1 h2 h3
  have hmain := add_le_add (add_le_add key h3) (add_le_add h1 h2)
  have hG' : log (D.g.β * D.sc'.G) ≤ U := log_beta_mul_G_le_T hc1 D.inner'.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold R1 at hRs hBs
  have hP2 := D.sum_aux_weights_eq_log_prime_product
  have hRhoBound : V ^ 10 ≤ ρ := le_ceil _
  have hBetaC := D.scale_capacity_bound.1.2.2.2.1
  have hAT := D.scale_capacity_bound.2.2.2
  let N : ℝ := D.N
  let K : ℝ := card κ
  set Q := log D.N₀
  set T := D.sc.T
  let β := D.g.β
  let η := D.g.η
  let a2 := D.a₂
  let A := w.fieldConstant
  set wt := w.normalizedPrimeLogWeight
  set r := D.extendedWeightCap
  let ε := D.ε
  let z := sqrt D.z
  rcases isEmpty_or_nonempty κ with h | h
  · simpa +zetaDelta using add_nonneg
      (HasRationalDigitBoxApproximation.entropyProfile_nonneg w D.tile_box_approximation) (HasRationalDigitBoxApproximation.entropyProfile_nonneg w D.limit_box_approximation)
  have hK : 1 ≤ K := one_le_cast.2 Fintype.card_pos
  have hK0 : 0 ≤ K := cast_nonneg _
  have hN0 := zero_lt_one.trans_le hN1
  have hKN := one_le_mul_of_one_le_of_one_le hN1 hK
  have hT2 : 2 ≤ T := by linarith [D.sc.hundred_le_scale]
  have hT1 := one_le_two.trans hT2
  have hT0 := zero_lt_one.trans_le hT1
  have hk4 : 4 ≤ k := by omega
  have hV0 := zero_lt_one.trans_le hV1
  have hU2 : T ^ 2 ≤ U := hUeq.symm ▸ pow_le_pow_right₀ hT1 (by decide)
  have hV2 : 2 * T ^ 2 ≤ V := by
    rw [hVeq]
    refine le_trans ?_ (pow_le_pow_right₀ hT1 (by omega : 3 ≤ k))
    rw [pow_succ' T 2]
    gcongr
  have hT23 := pow_le_pow_right₀ hT1 (by decide : 2 ≤ 3)
  have hQT : Q ≤ T ^ 2 := by
    have small q hq := (D.aux_prime_conditions q hq).2.2.1
    unfold Q ReplicatedDigitPairingData.N₀
    rw [Nat.cast_prod, log_prod fun q _ ↦ by exact_mod_cast q.2.ne_zero]
    refine (sum_le_card_nsmul _ _ T fun q h ↦
      (log_le_self (cast_nonneg _)).trans (small q h)).trans ?_
    rw [nsmul_eq_mul, pow_two]
    gcongr
    exact (Nat.le_floor_iff hT0.le).1 (by simpa using card_le_card_of_injOn (s := D.Qs) Subtype.val (t := Icc 1 ⌊T⌋₊) (fun q h ↦ mem_Icc.mpr ⟨q.2.pos, Nat.le_floor (small q h)⟩) Subtype.val_injective.injOn)
  simp only [hUeq, hVeq] at hNup hG' hRs hBs hB1 hB2
  have hM := LargePrimeCostBounds.node_pairing_errors_le_budget hT2 hFieldOne hAT hBetaC D.one_le_box_radius D.box_radius_pow_le_beta hN1
    hNup (hU1.trans D.sc'.scale_le_size_bound) hG' hChainExponent hk hc hc1 hDigitRemainderBudgetNonneg hB1 hTargetBudgetNonneg hB2 hRadius hRs hBudgetNonneg
    (hBs.trans (by
      gcongr
      exact (le_mul_of_one_le_left (hT0.le.trans D.sc.scale_le_size_bound) (one_le_pow₀ hU1)).trans hG))
  have hErr := WeightedGridErrorBounds.weighted_grid_error_le_prime_budget (D.Ps ∪ D.P₂) wt r hT2 hFieldOne hAT hb.le
    hk4 hN1 hK (le_trans (by positivity) D.dim_mul_log_full_modulus_le_z) D.entropy_cap_le_T D.box_error_nonneg
    (fun p _ ↦ hwt p) (fun p _ ↦ by
      unfold r extendedWeightCap
      split_ifs <;> first | exact D.prime_cap_nonneg p | positivity)
    hBoxErrorNonneg (by rw [hVeq]) (filtration_bound_of_equivariant_arrow (D.ν X)) (D.local_family_size_le_sum_sqrt_entropy hX)
  rw [← hVeq, ← hUeq] at hM hErr
  let err r := β / U + 400 * A * ε * r * z
  let E r := 80 * A ^ 2 * ε * r * z + β / T ^ 3
  let pr (p : LiftedFiltration L) : ℕ := p.1.P
  let s := D.extendedLocalWeight
  let F a p r :=
    (D.g.intervalBlockBox (D.iA a) (D.tileEnd a)).valuationFiltrationPairingSum (top a) r (pr p)
  let G a p r :=
    ((D.rankProfile a).rankDropPrefixBox (D.iA a)).valuationFiltrationPairingSum (hi a) r (pr p)
  have hp2 p (hp : p ∈ D.P₂) : r p = a2 := by
    simp [a2, r, extendedWeightCap, hp, disjoint_right.mp hdisj hp]
  simp +contextual only [sum_union hdisj, hp2, ← sum_mul, hP2] at hErr
  have hAux {p} (hp : p ∈ D.P₂) (α : κ) :
      (1 - η) * (top α - hi α) ≤ F α p (s α p) ∧ 0 ≤ G α p (s α p) := by
    rw [show s α p = D.a₂ from aux α p hp]
    exact ⟨(exp_span_le_valuation_pairing_sum _ (D.tiles α).2.2
      ((D.aux_prime_conditions _ ((mem_lifts_over_primes ..).1 hp)).2.2.2 α)
      (D.replication_size_lower_bound α)).1, by
        have := D.g.log_step_pos
        unfold G StepBoxUnion.valuationFiltrationPairingSum
        positivity⟩
  have hPair := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := D.P₂) fun p hp ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun a _ ↦
        let h := hAux hp a
        let ep := err (r p)
        add_le_add (sub_le_sub_right h.1 ep) (sub_le_sub_right h.2 ep)) (hwt p)) hN0.le
  conv at hPair =>
    congr
    · simp +contextual [hp2, sum_add_distrib, sum_sub_distrib, nsmul_eq_mul,
        ← mul_sum, ← sum_mul, hP2]
    · simp only [sum_add_distrib, mul_add]
  have hRho : Q * (a2 * (K * N / V + V ^ 9 / (2 * ρ))) ≤ N * (K * a2) := by
    have hq : Q ≤ V / 2 := by linarith
    have hv : V ^ 9 / (2 * ρ) ≤ K * N / V := by
      rw [div_le_div_iff₀ (by positivity) hV0]
      linear_combination hRhoBound + 2 * ρ * hKN + hRhoPos.le
    calc
      _ ≤ V / 2 * (a2 * (K * N / V + K * N / V)) := by gcongr
      _ = _ := by field_simp
                  ring
  let C r := 10 ^ 4 * A ^ 2 * ε * r * z
  have hC {x} (hx : 0 ≤ x) : 2 * err x + E x ≤ 2 * (β / U) + β / T ^ 3 + C x := by
    nlinarith only [le_self_pow₀ hFieldOne (by decide : 2 ≠ 0), mul_nonneg (mul_nonneg D.box_error_nonneg hx) (sqrt_nonneg D.z)]
  have hBudget : Q * K * (2 * err a2 + E a2) + β + K * a2 ≤
      K * (C a2 * Q + a2 + 10 * β) := by
    have hd {t : ℝ} (ht : 0 < t) (hq : Q ≤ t) : K * (Q * (β / t)) ≤ K * β := by
      gcongr
      rw [← mul_div_assoc, div_le_iff₀ ht]
      nlinarith only [hq, hb.le]
    linarith [mul_le_mul_of_nonneg_right (hC ha2) (show 0 ≤ K * Q by positivity), le_mul_of_one_le_left hb.le hK, hd (zero_lt_one.trans_le hU1) (hQT.trans hU2), hd (pow_pos hT0 3) (hQT.trans hT23)]
  have hL : 200 * log (β * V) ≤ (c : ℝ) * log (β * T) := by
    have hck : (200 : ℝ) * k ≤ c := by
      norm_cast
      grind
    have hk1 : (1 : ℝ) ≤ k := by bound
    simp [β, hVeq, log_mul, hb.ne', hT0.ne', log_pow]
    nlinarith only [hck, log_nonneg ((one_le_pow₀ hT1).trans hBetaC), log_nonneg hT1, hk1]
  let logTerm a u α p := a * D.sc.n * log (β * u) * hi α / pr p
  have hLog α p : logTerm 200 V α p ≤ logTerm c T α p := by
    simpa only [logTerm, div_eq_mul_inv, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right hL (show 0 ≤ (D.sc.n : ℝ) * hi α / pr p by positivity)
  have hd {X} (hX : T ^ 2 ≤ X) : β / X ≤ 3 * β / T / 4 := by
    have h : 4 * T ≤ X := by nlinarith only [D.sc.hundred_le_scale, hX]
    have : 0 < X := by linarith
    field_simp
    nlinarith only [h, hT0.le, hb.le]
  have hb {r} (hr : 0 ≤ r) : 2 * err r + E r + β / V ≤ 3 * β / T + C r := by
    linarith [hC hr, hd hU2, hd hT23, hd ((le_mul_of_one_le_left (sq_nonneg T) one_le_two).trans hV2)]
  let t := D.s
  let Bsum p := (∑ α, N * (t α p * (log (pr p) + 3 * η) + logTerm 200 V α p)) + β / V
  let Csum p := ∑ α, (3 * β / T + C (D.primeWeightCap p) + 3 * η * t α p + logTerm c T α p)
  have hper p (hp : p ∈ D.Ps) :
      N * (∑ α, (F α p (t α p) + G α p (t α p) - t α p * log (pr p))) + Bsum p + N * (K * E (r p)) ≤
      N * (∑ α, (F α p (s α p) - err (r p))) + N * (∑ α, (G α p (s α p) - err (r p))) + N * Csum p := by
    have hsum := mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun a _ ↦
        add_le_add (add_le_add_right (hb (D.prime_cap_nonneg p)) (3 * η * t a p)) (hLog a p)) hN0.le
    simp +zetaDelta [extendedLocalWeight, extendedWeightCap, hp, sum_add_distrib, sum_sub_distrib,
      nsmul_eq_mul, mul_add, ← mul_sum, ← sum_mul]
      at hsum ⊢
    linarith [show β / V ≤ N * (K * (β / V)) by
      nlinarith only [hKN, (show 0 ≤ β / V by positivity)]]
  have hW := sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  simp only [mul_add, sum_add_distrib, ← mul_left_comm N, ← mul_sum] at hW
  simp only [← sum_mul (s := D.P₂), hP2, sum_union hdisj, Fintype.sum_prod_type] at hmain
  refine le_of_mul_le_mul_left ?_ hN0
  simp +zetaDelta only [ReplicatedDigitPairingData.N₀, sum_sub_distrib, sum_const, card_univ, card_fin,
    nsmul_eq_mul, ← mul_sum] at hW hM hRho hBudget hPair hErr hmain ⊢
  simp only [mul_add, sum_add_distrib, ← mul_sum] at hW hM hRho hBudget hPair hErr hmain ⊢
  linarith [mul_le_mul_of_nonneg_left hBudget hN0.le]

end ReplicatedDigitPairingData
/-- Proves the global prime-weighted inequality across Ps and Qs from the four main conditional packages. -/
theorem global_prime_weighted_ineq (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L)
    (hC : HasAdjustedDegreeBoxEstimate L) (hR : HasLocalDigitIncrementEstimate L) (hPrimeFiberUpperPackage : HasFrobeniusDigitShiftEstimate L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc sc₁ : DigitApproximationScales) (g : IsScaledIntegral),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.HasAccurateFieldWindow c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : LiftedFiltration L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ completelySplitPrimeSet L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (rankProfile : κ → EquivariantLimitData g Lp) (iA tileEnd : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1) → (∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0) →
      (∀ α, (rankProfile α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (tileEnd α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (componentModulus : κ → ℕ) [∀ α, NeZero (componentModulus α)] (commonModulus : ℕ) [NeZero commonModulus] (z : ℝ),
      (∀ α, componentModulus α = w.m0 * N₀ * u α * v₁) → (∀ α, commonModulus = componentModulus α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((rankProfile α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log commonModulus ≤ z → z ≤ sc.T →
    ∀ (tileProjectivePair : ∀ α, w.HasApproximateProjectivePair sc₁ 1 (componentModulus α) (g.intervalBlockDigitProfile (iA α) (tileEnd α)))
      (JB : ∀ α, w.HasApproximateProjectivePair sc σ commonModulus ((rankProfile α).prefixRankDropProfile (iA α))) (R boxBoundA boxBoundB ε : ℝ),
      w.HasRationalDigitBoxApproximation tileProjectivePair R boxBoundA ε → w.HasRationalDigitBoxApproximation JB R boxBoundB ε → 1 ≤ R → R ^ c ≤ g.β → boxBoundA ≤ sc.G → boxBoundB ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (LiftedFiltration L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.fieldConstant < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → LiftedFiltration L → ℝ) (primeWeightCap : LiftedFiltration L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ primeWeightCap p) →
      (∀ p, 0 ≤ primeWeightCap p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.normalizedPrimeLogWeight p * ∑ α,
          ((g.intervalBlockBox (iA α) (tileEnd α)).valuationFiltrationPairingSum (top α) (s α p) p.1.P +
            ((rankProfile α).rankDropPrefixBox (iA α)).valuationFiltrationPairingSum (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        boxBoundA + boxBoundB - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.normalizedPrimeLogWeight p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.fieldConstant ^ 2 * ε * primeWeightCap p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.fieldConstant ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨cChain, hRationalDigitWitnesses⟩ := ReplicatedDigitPairingData.exists_rational_digit_box_witnesses hC
  obtain ⟨cG, hAdjustedScaleData⟩ := ReplicatedDigitPairingData.exists_approx_and_compensator hH hR hPrimeFiberUpperPackage
  let c1 := cChain + cG + 100
  let k := 20 * c1 + 2
  obtain ⟨c', hI'⟩ := exists_power_rescaled_capacity L c1 20 (by omega) (by norm_num)
  obtain ⟨c'', hTransportedWitness⟩ := exists_power_rescaled_capacity L c1 k (by omega) (by omega)
  let A := 1000 * (cChain + 2) * (k + 2) * (c1 + 2)
  let B := k * c1
  refine ⟨c' + c'' + A + B + 20 * c1 + 2, ?_⟩
  intro w sc sc1 g h1 hWeights hT he hTauBound hG hlo hY hWeakenedScaleCond hEta σ q0 p0 hp0 hReferencePrimeCompletelySplit hq0 κ _ _ hCard Lp rankProfile iA tileEnd hK hProfileHeight hTiles
    hProfileOne hDepth hLimitTailZero d hi top Qs hQs N0 u v' v1 componentModulus _ commonModulus _ z hShiftDataOrModulusBound hModulusFactorRel hu hv1 hN0 hz hZLeT tileProjectivePair JB R boxBoundA boxBoundB ε hIntermediateSubspaceLe hGroupedBoxOrProfile
    hR1 hRadiusPowLeBeta hDA hAggregateUpperBound hEps0 hErrorLe Ps hPs s primeWeightCap hs hMaxWeightEqSup hPrimeProfileCompatibility a2 ha2 hShiftedRankApprox htop
  obtain ⟨sc', hExtendedScaleGridSpec⟩ := hI' w sc g (HasAccurateFieldWindow.mono w (by omega) hWeakenedScaleCond)
  obtain ⟨refinedScale, hPoweredScaleGridSpec⟩ := hTransportedWitness w sc g (HasAccurateFieldWindow.mono w (by omega) hWeakenedScaleCond)
  let depthOne (s : DigitApproximationScales) :=
    { s with n := 1, one_le_digit_depth := le_rfl, depth_mul_log_endpoint_le := by simpa using s.log_upperY_le_scaleT }
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c1 := one_le_pow₀ (by linarith [sc'.hundred_le_scale])
  exact ReplicatedDigitPairingData.prime_weighted_le_of_replicated_bounds ⟨sc, sc1, g, h1, hWeights, hT, he, hTauBound, hG, hlo,
      hY, hWeakenedScaleCond, hEta, σ, q0, p0, hp0, hReferencePrimeCompletelySplit,
      hq0, hCard, Lp, rankProfile, iA, tileEnd, hK, hProfileHeight,
      hTiles, hProfileOne, hDepth, hLimitTailZero, Qs, hQs, u, v',
      v1, z, hShiftDataOrModulusBound, hModulusFactorRel, hu, hv1, hN0, hz,
      hZLeT, tileProjectivePair, JB, R, boxBoundA, boxBoundB, ε, hIntermediateSubspaceLe, hGroupedBoxOrProfile,
      hR1, hRadiusPowLeBeta, hDA, hAggregateUpperBound, hEps0, hErrorLe, Ps,
      hPs, s, primeWeightCap, hs, hMaxWeightEqSup, hPrimeProfileCompatibility, a2,
      ha2, hShiftedRankApprox, htop, sc', depthOne sc', refinedScale, depthOne refinedScale,
      hExtendedScaleGridSpec, hPoweredScaleGridSpec, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ⌈sc'.T ^ c1⌉₊,
      ceil_pos.mpr (by linarith), le_ceil _,
      (ceil_lt_add_one (by linarith)).le⟩ hRationalDigitWitnesses hAdjustedScaleData
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)

section PrimePowerReductions
variable {L : Type} [Field L] [NumberField L]

/-- An unramified prime ideal of prime norm admits compatible maps to prime power residue rings with kernels equal to its powers. -/
theorem exists_compatible_prime_power_maps {P : Primes} (hp : (P : ℕ) ∈ completelySplitPrimeSet L)
    {𝔓 : Ideal (𝓞 L)} (hover : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) :
    ∃ readIndexedCoordinate : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (readIndexedCoordinate n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((readIndexedCoordinate (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = readIndexedCoordinate n a := by
  have hPp := P.2
  obtain ⟨hN, hG⟩ := abs_norm_eq_and_discr_of_split hp hover
  have := is_maximal_of_mem_primes_over_prime hPp hover
  have := hover.2
  have hq := int_map_prime_power_quotient _ hG 𝔓 ((Nat.pow_eq_self_iff hPp.one_lt).1 (by rw [← abs_norm_eq_pow_inertia_deg hover, hN]))
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by simp_all))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ x)
    have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) x = Ideal.Quotient.mk _ (k : 𝓞 L) := by
      simp_all
    simp only [RingHom.comp_apply, h1, (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp h1))), map_intCast]
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using
      map_intCast (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))) k

theorem discr_coprime_of_completely_split {P : Primes} (hP : (P : ℕ) ∈ completelySplitPrimeSet L) : IsDiscriminantCoprimePrime L P := by
  obtain ⟨_, h1⟩ := hP
  unfold arithmeticFrobeniusShare at h1
  aesop

end PrimePowerReductions

open Filter

/-- Short split prime clusters yield a prime weight distribution of controlled mass and compatible reductions on the original local Shukta data. -/
theorem exists_short_window_prime_weights (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : ShuktaAnalyticData L, C ≤ w.fieldConstant → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (Y : ℕ), w'.fieldConstant = w.fieldConstant ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.HasTripleDivisorWindow ω Y ζ ∧ ω.HasPrimeSupportInClosedInterval Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C0, m0, hC0, hm0, hEventuallyLocal⟩ := ShuktaAnalysis.exists_short_split_prime_cluster L hA
  refine ⟨B, max C0 m0, by positivity, fun w hw => ?_⟩
  obtain ⟨hClusterConstantLeDegreeConstant, hModulusLeUniformDegreeConstant⟩ := max_le_iff.1 hw
  filter_upwards [hEventuallyLocal, (tendsto_rpow_atTop hA).eventually_ge_atTop 7, eventually_gt_atTop 0] with x hx h7 hx0 ζ hZeta1 hInflatedProfileSq
  obtain ⟨Y, S, 𝔞, H, 𝔓, hLowerInterlacedEnvelopeEq, hClusterStartLePowerUpper, -, ⟨-, hBaseIdealNormEqClusterStart, -, hdvd, hEmbeddingScaleFormula, hS⟩, hTotalValuationComparison⟩ := hx ζ hZeta1 hInflatedProfileSq
  have window_error_nonneg := lt_of_lt_of_le (rpow_pos_of_pos hx0 _) hZeta1
  have hSevenLeUpperY : (7 : ℝ) ≤ Y := by linarith
  let S' : Finset Primes := S.subtype Nat.Prime
  have hs (P : Primes) (hp : P ∈ S') := hS _ (mem_subtype.mp hp)
  let Λ := ∑ P ∈ S', log (P : ℕ)
  have hPrimeWeightMassEqLogSum : Λ = ∑ P ∈ S, log (P : ℝ) :=
    sum_subtype_of_mem (fun p : ℕ => log p) (fun p hp => (hS p hp).1.1)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := by positivity
  have hMassPos : 0 < Λ := by
    rw [hPrimeWeightMassEqLogSum]
    exact lt_of_lt_of_le (div_pos hnum hC0) hTotalValuationComparison
  have h7Y : 7 ≤ Y := mod_cast hSevenLeUpperY
  let ω : PrimeWeightDistribution :=
    ⟨S', fun P => if P ∈ S' then log (P : ℕ) / Λ else 0, Λ, hMassPos,
      fun P hp => h7Y.trans (hs P hp).2.1.le,
      fun P => by positivity,
      fun P hp => ite_eq_right hp, by
        rw [sum_congr rfl (fun P hP => ite_eq_left hP), ← sum_div, div_self hMassPos.ne'],
      fun P hp => (ite_eq_left hp).le⟩
  choose red ker compat using fun P hp =>
    exists_compatible_prime_power_maps (hs P hp).1 (hs P hp).2.2.2.1
  let w' : ShuktaAnalyticData L :=
    { w with
      CoordinateSubspace := ↑S'
      coordinate_prime_discriminant_coprime := fun P hp => discr_coprime_of_completely_split (hs P hp).1
      ι := fun P hp => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (primeFieldAlgClosure P)).comp (red P hp 1)
      primePowerResidueHom := red
      residue_tower_compatible := compat
      residue_embedding_eq_level_one := fun P hp a => by
        simp only [RingHom.comp_apply, ZMod.castHom_apply]
        exact ZMod.cast_eq_val _ }
  refine ⟨w', ω, Y, rfl, rfl, hLowerInterlacedEnvelopeEq, hClusterStartLePowerUpper, ?_, ?_, ?_⟩
  · have hd : (card w'.D : ℝ) = Module.finrank ℚ L := by rw [Module.finrank_eq_card_basis w'.b]
    refine ⟨fun P hP => ⟨(hs P hP).2.1, (hs P hP).2.2.1⟩, fun P hP => hP,
      m0, H, 𝔞, hm0, hModulusLeUniformDegreeConstant, hBaseIdealNormEqClusterStart, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := hEmbeddingScaleFormula φ
      exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩
    · intro P hP
      have hSplit := hs P hP
      have hz n a : w'.readIndexedCoordinate P n a = 0 ↔ a ∈ 𝔓 (P : ℕ) ^ n := by
        rw [← ker P hP n, RingHom.mem_ker]
        simp [readIndexedCoordinate, dite_eq_left (show P ∈ w'.CoordinateSubspace from hP)]
        rfl
      obtain ⟨u, hu, hu1, hu2⟩ := hSplit.2.2.2.2.2
      exact ⟨by grind, u, hd ▸ hu, by grind, by grind⟩
  · intro P hP
    have hSplit := hs P hP
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := mod_cast hSplit.2.1
    refine ⟨h1.le, hSplit.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C0 (m0 : ℝ) ≤ Λ
    rw [hPrimeWeightMassEqLogSum]
    exact (div_le_div_of_nonneg_left hnum.le hC0 (le_max_left _ _)).trans hTotalValuationComparison

/-- Collects scales, auxiliary primes, dyadic moduli, and quantitative bounds for amplification at a split reference prime. -/
structure PrimeAmplificationParameters (w : ShuktaAnalyticData L) (c c' hLimitPreservesCompatibility cH m : ℕ) (q₀ : Nat.Primes) where
  sc : DigitApproximationScales
  sc₁ : DigitApproximationScales
  g : IsScaledIntegral
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  componentModulus : ℕ → ℕ
  commonModulus : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  aux_modulus_eq_prime_prod : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  component_modulus_factorization : ∀ n, componentModulus n = w.m0 * N₀ * 2 ^ e n * v₁
  full_modulus_eq_component_mul_tail : commonModulus = componentModulus (2 * m)
  component_modulus_pos : ∀ n, 0 < componentModulus n
  first_multiplier_eq_ceil_pow : v₁ = ⌈sc.T ^ hLimitPreservesCompatibility⌉₊
  tower_factor_lower_bound : ∀ n ≤ 2 * m, sc.T ^ hLimitPreservesCompatibility * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  dyadic_exponent_le_terminal : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  log_dyadic_modulus_factor_bound : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * hLimitPreservesCompatibility + 3) * ℓ
  main_exponent_le_amplification : c' ≤ m
  two_le_log_budget : 2 ≤ ℓ
  prime_window_end_le_quad_start : sc.Y ≤ 4 * sc.lo
  main_scale_capacity : w.HasAccurateFieldWindow c' sc g
  field_constant_le_scale : w.fieldConstant ≤ ℓ
  log_prime_window_end_le : Real.log sc.Y ≤ ℓ
  log_budget_le_amplification : ℓ ≤ m
  log_budget_pow_le_amplification : ℓ ^ c ≤ m
  log_step_le_one_fiftieth : g.η ≤ ((m : ℝ) ^ c')⁻¹
  arity_mul_mesh_sq_le_grid_span : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  four_amplified_mass_le_grid_end : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  amplification_pow_le_scale : (m : ℝ) ^ c' ≤ sc.T
  common_modulus_capacity : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus
  log_common_modulus_le : Real.log commonModulus ≤ m * ℓ ^ 2
  component_modulus_capacity : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ componentModulus n ∧ Real.exp (ℓ ^ c) ≤ componentModulus n
  aux_exponent_scale_capacity : w.HasAccurateFieldWindow hLimitPreservesCompatibility sc g
  inv_scale_le_eta : sc.T⁻¹ ≤ g.η
  base_prime_completely_split : (q₀ : ℕ) ∈ completelySplitPrimeSet L
  base_prime_le_T : (q₀ : ℝ) ≤ sc.T
  constraint_height_mono : g.K ≤ 2 * Lp
  exp_width_le_prime_mul_gap : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  near_prime_exp_window : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  aux_primes_discr_coprime : ∀ Q ∈ Qs, IsDiscriminantCoprimePrime L Q
  aux_primes_mem_quad_window : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  aux_window_power_le_scale : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  aux_prime_product_lower_bound : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (hLimitPreservesCompatibility * (2 * m + 2)) ≤ N₀
  basis_card_mul_log_budget_le_scale : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  amplification_pow_le_grid_base : (m : ℝ) ^ (c' * hLimitPreservesCompatibility) ≤ g.β
  amplified_grid_cost_le_budget : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log commonModulus +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  twice_amplified_mass_le_scale : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  base_scale_le_enlarged : sc.T ≤ T'
  inv_enlarged_scale_le_error : T'⁻¹ ≤ sc.e
  enlarged_scale_grid_compatible : w.HasScaledFieldWindow cH sc g T'
  enlarged_scale_pow_le_budget : (g.β * T') ^ cH ≤ sc.G
  grid_tolerance_le_inv_enlarged_pow : sc.τ ≤ (T' ^ cH)⁻¹
  inv_grid_base_le_tolerance : g.β⁻¹ ≤ sc.τ
  enlarged_common_modulus_capacity : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ commonModulus
  enlarged_component_modulus_capacity : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ componentModulus n
  log_reference_prime_le_mesh_add : Real.log q₀ ≤ Lp * g.η + 7 / m
  mesh_le_inv_amplification : g.η ≤ (m : ℝ)⁻¹
  split_reference_scale_bound : Real.log sc.T ≤ ℓ
  aux_modulus_window_capacity : Real.log (g.β * sc.T) ≤ ℓ
  two_le_near_prime_exp : 2 ≤ Real.exp (Lp * g.η)
  aux_prime_window_start_ge : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

open AmplificationParameterBounds

/-- Sufficiently large split primes in the prescribed power range admit amplification parameters with logarithmically bounded cost. -/
theorem exists_prime_amplification_parameters (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : HasUnboundedShuktaWitnesses L)
    (c c' hLimitPreservesCompatibility cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ completelySplitPrimeSet L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : ShuktaAnalyticData L) (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀), P.ℓ ≤ D * Real.log m := by
  set fieldDegreeNat := Module.finrank ℚ L with degree_eq
  have degree_pos : 1 ≤ fieldDegreeNat := degree_eq ▸ Module.finrank_pos
  let scaleErrorExponent := c' + hLimitPreservesCompatibility + 1
  let gridPrecisionExponent := 4 * (scaleErrorExponent + 1) + scaleErrorExponent * cH + c' * hLimitPreservesCompatibility + c' + hLimitPreservesCompatibility
  let W := (gridPrecisionExponent + scaleErrorExponent) * (c' + hLimitPreservesCompatibility + cH)
  let secondWeightBound := W + gridPrecisionExponent + c + c' + 5
  let windowWidthExponent := scaleErrorExponent * cH + scaleErrorExponent
  set massExponent := windowWidthExponent * (fieldDegreeNat + 1) with massExponent_eq
  set widthDimensionExponent := windowWidthExponent * (3 * fieldDegreeNat) with hz3
  set slackExponent := windowWidthExponent * (4 * fieldDegreeNat + 1) with hWindowSlackExponentDef
  have hMassExponentLeWindowSlack : massExponent ≤ slackExponent := by linarith
  have hWidthExponentLeWindowSlack : widthDimensionExponent ≤ slackExponent := by rw [hz3, hWindowSlackExponentDef]
                                                                                  exact Nat.mul_le_mul_left _ (by omega)
  let windowLowerExponent := (secondWeightBound + scaleErrorExponent) * 20 + slackExponent + 1
  have hA1 : 1 ≤ scaleErrorExponent := by omega
  obtain ⟨windowGrowthExponent, C, hGrowthOrNonneg, hShortPrimeSupport⟩ :=
    exists_short_window_prime_weights L (A := (windowLowerExponent : ℝ)) (cast_pos.2 (by omega))
  obtain ⟨w, hStepCostLeWidth⟩ := hW C
  let growthCeil := ⌈windowGrowthExponent⌉₊
  obtain ⟨Z₀, choosePrimes⟩ := exists_coprime_prime_prod_quad_window L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  let scaleExponent := (4 * B + 5) * fieldDegreeNat + 2 * B + c + c' + 8
  let yMod := scaleExponent * (gridPrecisionExponent + 1) + scaleExponent * (growthCeil + 1 + W) + scaleExponent + 4 * B + 2 * hLimitPreservesCompatibility + 20
  use yMod
  have hAmplificationScaleTendsto : Tendsto (fun m : ℕ => (m : ℝ) ^ scaleExponent) atTop atTop :=
    (tendsto_pow_atTop (by omega : scaleExponent ≠ 0)).comp tendsto_natCast_atTop_atTop
  have grows : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hAmplificationScaleTendsto.eventually (hShortPrimeSupport w hStepCostLeWidth),
    eventually_log_mul_pow_le_nat (yMod : ℝ) c, eventually_ge_atTop (200 + 8 * c + c' + fieldDegreeNat + 8 * w.m0),
    grows.eventually_ge_atTop (w.fieldConstant ^ 10), grows.eventually_ge_atTop C,
    grows.eventually_ge_atTop Z₀, grows.eventually_ge_atTop (exp w.fieldConstant)]
    with m hxm hlc hmN hFieldPow hClt hAuxPrimeThresholdLeAmplification hExpDegreeConstantLeAmplification
  intro q0 hsplit hReferencePrimePowerLower hReferencePrimePowerUpper
  have hHundredScaleCondition : (200 : ℝ) ≤ m := by norm_cast
                                                    omega
  have hEightDegreeLeAmplification : 8 * (c : ℝ) ≤ m := by norm_cast
                                                           omega
  have hdm : (fieldDegreeNat : ℝ) ≤ m := by norm_cast
                                            omega
  have hEightBaseModulusLeAmplification : 8 * (w.m0 : ℝ) ≤ m := by norm_cast
                                                                   omega
  have hu1 : (1 : ℝ) ≤ m := by norm_cast
                               omega
  have hu0 := zero_lt_one.trans_le hu1
  have hLowerPos := pow_pos hu0
  have hLogOne : 1 ≤ log m := (le_log_iff_exp_le hu0).2 (by linarith [exp_one_lt_d9])
  have hm4 : (4 : ℝ) ≤ m := by norm_cast
                               omega
  set T := (m : ℝ) ^ scaleExponent with hT
  have hTOne : 1 ≤ T := one_le_pow₀ hu1
  have hTpos := zero_lt_one.trans_le hTOne
  have hProfileLeT (i j : ℕ) (h : i ≤ j) := pow_le_pow_right₀ hTOne h
  have hTimeScalePos := pow_pos hTpos
  have hTimeScaleRelation (n : ℕ) (h : n ≤ scaleExponent) : (m : ℝ) ^ n ≤ T := pow_le_pow_right₀ hu1 h
  have hAmplificationLeBaseScale : (m : ℝ) ≤ T := le_self_pow₀ hu1 (by omega)
  have hScaleGeTwoHundred := hHundredScaleCondition.trans hAmplificationLeBaseScale
  have hAmplificationCubeLeScale := hTimeScaleRelation 3 (by omega)
  have hqPos : (0 : ℝ) < q0 := mod_cast q0.2.pos
  have hReferencePrimeCastGeOne : (1 : ℝ) ≤ q0 := mod_cast q0.2.one_lt.le
  have hScaledIntegral : (q0 : ℝ) ≤ T := hReferencePrimePowerUpper.trans (hTimeScaleRelation _ (by omega))
  have hReferencePrimeGeGrowthPower := (pow_le_pow_right₀ hu1 (by omega : c + c' + 4 ≤ _)).trans hReferencePrimePowerLower
  have hLogModulusUpper := (log_le_log hqPos hReferencePrimePowerUpper).trans_eq (log_pow _ _)
  have hScaledPowerDominated : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    refine le_trans ?_ (hTimeScaleRelation (c' + 2) (by omega))
    rw [pow_succ' _ (c' + 1)]
    gcongr
    linarith
  obtain ⟨η, Lp, K, hEtaPos, hMeshLeOneFiftieth, hMeshLeInvParameterPow, hMeshLeInvParameter, hInvScaleLeEta, hNearPrimeExpLower, hNearPrimeExpUpper, hCoordinateRealization, hLogPrimeLeMeshIndexAdd, hMainPowerLeNearPrimeExp, hNearPrimeExpGeTwo, hKL, htop, hGridEndExpUpper,
    hGridLengthUpper⟩ := exists_scaled_exp_window_near_prime c c' hHundredScaleCondition hScaledPowerDominated hReferencePrimeGeGrowthPower
  have hExpLePrime : exp (Lp * η) ≤ q0 :=
    by grind
  have hExpUpper : exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith
  obtain ⟨hExpGridEndpointLeScale, hScaleProductEstimate⟩ := exp_endpoint_and_index_le_scale hHundredScaleCondition hqPos hReferencePrimePowerUpper
    (hTimeScaleRelation _ (by omega)) (hTimeScaleRelation _ (by omega)) hGridEndExpUpper hGridLengthUpper
  set ℓ := (yMod : ℝ) * log m with hEll
  have hLogAmplificationMulLeBudget : ∀ N : ℕ, N ≤ yMod → (N : ℝ) * log m ≤ ℓ := fun N h => by
    rw [hEll]
    gcongr
  have hNatBudgetLeLogBudget : ∀ N : ℕ, N ≤ yMod → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (cast_nonneg N) hLogOne).trans (hLogAmplificationMulLeBudget N h)
  have hLogTwoLeMajorant : 2 ≤ ℓ := by simpa using hNatBudgetLeLogBudget 2 (by omega)
  have hLogMajorantGeOne := one_le_two.trans hLogTwoLeMajorant
  have hBasePos := zero_le_one.trans hLogMajorantGeOne
  have hLogBudgetLeAmplification := (le_self_pow₀ hLogMajorantGeOne (by omega : c ≠ 0)).trans hlc
  have hLogAmplificationLeBudget : log m ≤ ℓ := by simpa using hLogAmplificationMulLeBudget 1 (by omega)
  have hLogScalePowerLeBudget : ∀ j : ℕ, scaleExponent * j ≤ yMod → log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, log_pow]
    exact hLogAmplificationMulLeBudget _ hj
  have hLogScaleLeTime : log T ≤ ℓ := by simpa using hLogScalePowerLeBudget 1 (by omega)
  have hLogBudgetCostLeCube := mul_sq_le_cube_of_le hBasePos hLogBudgetLeAmplification
  set ζ := (T ^ windowWidthExponent)⁻¹ with hZeta
  obtain ⟨w', ω, primeWindowStart, hUpdatedDegreeConstantEq, hUpdatedBaseModulusEq, hWindowLower, hWindowStartLeScalePower, hShortWindowWitnessCompatibility, hPrimeSupportWindow, hMass⟩ := hxm ζ (by rw [hZeta, ← degree_eq]
                                                                                                                                                                                                       exact neg_div_pow_le_inv_pow_of_mul_le hTOne degree_pos (by omega)) (inv_le_one_of_one_le₀ (one_le_pow₀ hTOne))
  rw [rpow_natCast] at hWindowLower
  rw [← degree_eq] at hMass
  have hYW : T ^ W ≤ (primeWindowStart : ℝ) := (hProfileLeT W windowLowerExponent (by omega)).trans hWindowLower
  have hWindowScalePowerGeOne : 1 ≤ T ^ W := one_le_pow₀ hTOne
  have hPrimeWindowStartGeOne : (1 : ℝ) ≤ primeWindowStart := hWindowScalePowerGeOne.trans hYW
  obtain ⟨hDoubledScaledWindowPos, hDoubledScaledWindowLePower, hDoubledWindowLeScaledWindow⟩ := twice_window_mul_pow_bounds (W := W) (EncodedSlotCoordinate := growthCeil) (by linarith) hPrimeWindowStartGeOne hWindowStartLeScalePower
    (le_ceil windowGrowthExponent)
  have hTwiceWindowStartGeOne := one_le_mul_of_one_le_of_one_le one_le_two hPrimeWindowStartGeOne
  have hLogWindowTimesPowerLe : log (2 * (primeWindowStart : ℝ) * T ^ W) ≤ ℓ :=
    (log_le_log hDoubledScaledWindowPos hDoubledScaledWindowLePower).trans (hLogScalePowerLeBudget _ (by omega))
  have hLogYUpper : log (2 * (primeWindowStart : ℝ)) ≤ ℓ :=
    (log_le_log (by linarith) hDoubledWindowLeScaledWindow).trans hLogWindowTimesPowerLe
  have hRequiredScalePowerLeMass : T ^ ((secondWeightBound + scaleErrorExponent) * 20) ≤ ω.Λ := by
    rw [hZeta, inv_pow, ← pow_mul, ← massExponent_eq] at hMass
    exact target_mass_le_norm_sq_placed_add hTOne hGrowthOrNonneg (hClt.trans hAmplificationLeBaseScale) (by omega) hWindowLower hMass
  obtain ⟨sc, sc1, g, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hSizeEq, hScaleWindowStartEq, hScaleWindowEndEq, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower,
    hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter, hBetaEq, hEtaEq, hGridLengthEq, hEnlargedScaleCompatible, hScaleIntegralRegime⟩ := AmplificationScaleConstruction.exists_paired_scales_and_grid (gridPrecisionExponent := gridPrecisionExponent) (windowWidthExponent := windowWidthExponent) w' ω hScaleGeTwoHundred hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) hPrimeSupportWindow (by push_cast
                                                                                exact two_mul_param_le_scale_of_cube_le (by linarith) (hLogYUpper.trans hLogBudgetLeAmplification) hAmplificationCubeLeScale)
    (by linarith) hRequiredScalePowerLeMass hEtaPos hMeshLeOneFiftieth hScaleProductEstimate hExpGridEndpointLeScale hYW ((hProfileLeT _ _ (by omega)).trans hRequiredScalePowerLeMass) hShortWindowWitnessCompatibility (by rw [hUpdatedDegreeConstantEq]
                                                                                                                                                                                                                             exact hFieldPow.trans hAmplificationLeBaseScale)
  have power {i j : ℕ} (hi : i ≤ scaleErrorExponent) (hj : j ≤ c' + hLimitPreservesCompatibility + cH) :
      (T ^ gridPrecisionExponent * T ^ i) ^ j ≤ T ^ W := by
    rw [← pow_add, ← pow_mul]
    exact hProfileLeT _ _ (Nat.mul_le_mul (by omega) hj)
  have hP1 := power hA1 (by omega : c' ≤ _)
  have hP2 := power hA1 (by omega : hLimitPreservesCompatibility ≤ _)
  rw [pow_one] at hP1 hP2
  have hGrowthComparison := power le_rfl (by omega : cH ≤ _)
  have hScaleLeErrorExponentPower : T ≤ T ^ scaleErrorExponent := le_self_pow₀ hTOne (by omega)
  have hEnlargedScalePowLeGridBase : (T ^ scaleErrorExponent) ^ cH ≤ T ^ gridPrecisionExponent := by rw [← pow_mul]
                                                                                                     exact hProfileLeT _ _ (by omega)
  obtain ⟨hAmplificationFourthLeAuxWindow, hAuxWindowLeAmplificationPow⟩ := prime_scaled_fourth_pow_bounds hm4 hReferencePrimeCastGeOne hReferencePrimePowerUpper
  set Z := ((q0 : ℝ) * (m : ℝ) ^ 2) ^ 2 with hZeq
  have hmZ := (le_self_pow₀ hu1 (by decide)).trans hAmplificationFourthLeAuxWindow
  set X := (2 * (primeWindowStart : ℝ) * T ^ W) ^ (2 * m + 2) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hTwiceWindowStartGeOne hWindowScalePowerGeOne)
  have hAmplifiedTargetLogLe : log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, log_pow]
    push_cast
    gcongr
  obtain ⟨Qs, hQs, hBaseNonnegative, hNX⟩ := choosePrimes Z X (hAuxPrimeThresholdLeAmplification.trans hmZ) hX1 (linear_log_budget_le_window hm4 hLogBudgetLeAmplification hAmplifiedTargetLogLe hAmplificationFourthLeAuxWindow)
  set N0 := ∏ Q ∈ Qs, (Q : ℕ) with hN0
  have hAuxPrimeProductPos : 0 < N0 := prod_pos fun Q _ => Q.2.pos
  obtain ⟨hPrimeProductDominatesScaledWindow, hPrimeProductDominatesFullWindow, hProductLower, hExpLeProduct⟩ :=
    product_budget_bounds_of_large_target (N := (N0 : ℝ)) hTOne hPrimeWindowStartGeOne (by simpa)
  have hcard : (card w'.D : ℝ) = fieldDegreeNat := mod_cast w'.card_basis_index_eq_finrank.trans degree_eq.symm
  have hBasisCardCastGeOne : (1 : ℝ) ≤ card w'.D := one_le_cast.mpr w'.card_basis_index_pos
  have hBaseModulusCastGeOne : (1 : ℝ) ≤ w'.m0 := mod_cast w'.uniform_field_degree_estimates.clearing_integer_pos
  obtain ⟨e, v1, componentModulus, hv1, hShiftDataOrModulusBound, hComponentModulusPos, hDyadicFactorLower, hDyadicExponentMonotone, hLogDyadicFactorBound, hAuxModulusLeComponentModulus, hComponentModulusCastFactor⟩ :=
    exists_dyadic_modulus_schedule (a := hLimitPreservesCompatibility) hBasisCardCastGeOne hTOne hReferencePrimeCastGeOne w'.uniform_field_degree_estimates.clearing_integer_pos hAuxPrimeProductPos ((log_le_log (by linarith) (by rw [hUpdatedBaseModulusEq]
                                                                                                                                                                                                                                    exact hEightBaseModulusLeAmplification)).trans hLogAmplificationLeBudget) hLogScaleLeTime
  let commonModulus := componentModulus (2 * m)
  have hAuxPrimeProductLeCommonModulus : (N0 : ℝ) ≤ commonModulus := hAuxModulusLeComponentModulus _
  have hCommonModulusLogBound : log commonModulus ≤ m * ℓ ^ 2 := by
    have hComponentIdentity : (0 : ℝ) < v1 := by rw [hv1]
                                                 exact_mod_cast ceil_pos.2 (hTimeScalePos _)
    have h3 := hLogDyadicFactorBound (2 * m)
    push_cast at h3
    unfold commonModulus
    rw [hComponentModulusCastFactor]
    exact log_modulus_product_le_of_window (by positivity) (by positivity) (by linarith) hX1 hBasisCardCastGeOne hNX hAuxWindowLeAmplificationPow
      (by rw [log_pow]
          exact hLogAmplificationMulLeBudget _ (by omega)) hAmplifiedTargetLogLe (log_nonneg hReferencePrimeCastGeOne) (hLogModulusUpper.trans (hLogAmplificationMulLeBudget _ (by omega))) hu1 h3 (by simpa using hNatBudgetLeLogBudget (2 * hLimitPreservesCompatibility + 11) (by omega))
  have hLogCommonModulusLeScale : log commonModulus ≤ T := (hCommonModulusLogBound.trans hLogBudgetCostLeCube).trans hAmplificationCubeLeScale
  refine ⟨w', ⟨
      sc, sc1, g, Lp, ℓ, T ^ scaleErrorExponent, Qs, N0, e,
      v1, componentModulus, commonModulus,
      hScaleDimensionEq, hProjectiveDepthEqOuter, hProjectiveWeightsEqOuter ▸ hScalePrimeWeightsEq ▸ rfl, hInvTBound ▸ hBaseScaleEq ▸ rfl,
      hProjectiveErrorFormula ▸ hInitialScaleErrorBound ▸ rfl, hProjectiveToleranceEqInner ▸ hScaleGridToleranceEq ▸ rfl, hProjectiveCapacityLower ▸ hSizeEq ▸ rfl,
      hProjectiveFloorEqOuter ▸ hScaleWindowStartEq ▸ rfl, hProjectiveModulusBaseEqOuter ▸ hScaleWindowEndEq ▸ rfl,
      hN0, hShiftDataOrModulusBound, rfl, hComponentModulusPos, hBaseScaleEq ▸ hv1,
      fun n _ => hBaseScaleEq ▸ hDyadicFactorLower n, fun n hn => hDyadicExponentMonotone hn,
      fun n _ => hLogDyadicFactorBound n, by omega, hLogTwoLeMajorant,
      by linarith, hScaleIntegralRegime c' (by omega) hP1,
      by rw [hUpdatedDegreeConstantEq]
         exact (log_exp _).symm.trans_le ((log_le_log (exp_pos _) hExpDegreeConstantLeAmplification).trans hLogAmplificationLeBudget), hScaleWindowEndEq ▸ hLogYUpper, hLogBudgetLeAmplification, hlc,
      hEtaEq ▸ hMeshLeInvParameterPow, hEtaEq ▸ hMainPowerLeNearPrimeExp,
      by
        rw [hBetaEq, hEtaEq, hGridLengthEq]
        linear_combination mul_le_mul_of_nonneg_left htop (hTimeScalePos gridPrecisionExponent).le,
      hBaseScaleEq ▸ hTimeScaleRelation c' (by omega),
      by rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq]
         exact (hPrimeProductDominatesFullWindow _ (by positivity) hP1).trans hAuxPrimeProductLeCommonModulus, hCommonModulusLogBound,
      fun n _ => by
        rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq]
        exact ⟨(hProductLower _ (by positivity) hP1).trans (hAuxModulusLeComponentModulus n), (hExpLeProduct _ hlc).trans (hAuxModulusLeComponentModulus n)⟩,
      hScaleIntegralRegime hLimitPreservesCompatibility (by omega) hP2, hBaseScaleEq ▸ hEtaEq ▸ hInvScaleLeEta, hsplit,
      hBaseScaleEq ▸ hScaledIntegral, hGridLengthEq ▸ hKL, hEtaEq ▸ hBaseScaleEq ▸ hCoordinateRealization,
      hEtaEq ▸ ⟨hNearPrimeExpLower, hNearPrimeExpUpper⟩, fun Q hQ => (hQs Q hQ).1,
      fun Q hQ => (hQs Q hQ).2,
      by
        rw [hBaseScaleEq, ← hZeq, w'.card_basis_index_eq_finrank, ← degree_eq]
        refine (pow_le_pow_left₀ (by positivity) hAuxWindowLeAmplificationPow _).trans ?_
        rw [← pow_mul]
        exact hTimeScaleRelation _ (by omega),
      by
        rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq, pow_mul (T ^ gridPrecisionExponent * T) hLimitPreservesCompatibility]
        exact hPrimeProductDominatesScaledWindow _ (by positivity) (pow_le_pow_left₀ (by positivity) hP2 _),
      by
        rw [hBaseScaleEq, hcard]
        exact (mul_le_mul hdm hLogBudgetCostLeCube (by positivity) hu0.le).trans (by rw [← pow_succ']
                                                                                     exact hTimeScaleRelation _ (by omega)),
      by
        rw [hBetaEq]
        exact (pow_le_pow_left₀ hu0.le hAmplificationLeBaseScale _).trans (hProfileLeT _ _ (by omega)),
      by
        rw [hBetaEq, hEtaEq, hSizeEq]
        exact (amplified_grid_cost_le_scale_pow hu0.le hAmplificationLeBaseScale (by linarith) (by positivity) (hExpLePrime.trans hScaledIntegral) (log_nonneg ((one_le_cast.2 hAuxPrimeProductPos).trans hAuxPrimeProductLeCommonModulus)) hLogCommonModulusLeScale hBasePos
          (hlc.trans hAmplificationLeBaseScale)).trans (hProfileLeT _ secondWeightBound (by omega)),
      by
        rw [hBetaEq, hEtaEq, hBaseScaleEq]
        exact depth_cost_le_beta_mul_scale (a := 2 * B) (by linarith) hu0 (by positivity) (by positivity) hExpUpper (hTimeScaleRelation _ (by omega)),
      by
        rw [hBetaEq, hEtaEq, hBaseScaleEq]
        exact two_mul_le_scaled_div hm4 (by positivity) (by positivity) hExpUpper (hTimeScaleRelation _ (by omega)),
      by rwa [hBaseScaleEq], hInitialScaleErrorBound ▸ le_rfl, hEnlargedScaleCompatible cH (T ^ scaleErrorExponent) hScaleLeErrorExponentPower hEnlargedScalePowLeGridBase hGrowthComparison
        (by rw [← pow_mul T scaleErrorExponent]
            exact inv_anti₀ (hTimeScalePos _) (hProfileLeT _ _ (by omega))),
      hBetaEq ▸ hSizeEq ▸ hGrowthComparison.trans (hProfileLeT _ _ (by omega)),
      by rw [hScaleGridToleranceEq]
         exact inv_anti₀ (pow_pos (hTimeScalePos scaleErrorExponent) cH) hEnlargedScalePowLeGridBase, hBetaEq ▸ hScaleGridToleranceEq ▸ le_rfl,
      by rw [hScaleWindowEndEq, hBetaEq]
         exact (hPrimeProductDominatesFullWindow _ (by positivity) hGrowthComparison).trans hAuxPrimeProductLeCommonModulus,
      fun n _ => by rw [hScaleWindowEndEq, hBetaEq]
                    exact (hProductLower _ (by positivity) hGrowthComparison).trans (hAuxModulusLeComponentModulus n),
      hEtaEq ▸ hLogPrimeLeMeshIndexAdd, hEtaEq ▸ hMeshLeInvParameter,
      hBaseScaleEq ▸ hLogScaleLeTime, by rw [hBetaEq, hBaseScaleEq, ← pow_succ]
                                         exact hLogScalePowerLeBudget _ (by omega),
      hEtaEq ▸ hNearPrimeExpGeTwo,
      by linarith [mul_le_mul_of_nonneg_right hEightDegreeLeAmplification hu0.le, four_mul_self_le_fourth_pow hm4]⟩, hEll.le⟩

namespace ChebotarevSmoothingBounds

/-- The full weighted kernel difference is bounded by the large prime sum plus an explicit upper bound for the discarded small primes. -/
theorem prime_kernel_sum_le_large_prime_sum {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hCoordinateRealization : 0 < vr)
    (hSubgradBound : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (integratedQuarticKernel (m ^ 2 / p) / m ^ 2 - integratedQuarticKernel (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (integratedQuarticKernel (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integratedQuarticKernel (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integratedQuarticKernel
  set N := ⌈8 * c * m⌉₊
  rw [sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← sum_filter_add_sum_filter_not ((Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  rw [show ((Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) = (Icc N ⌊Z⌋₊).filter Nat.Prime by aesop]
  refine add_le_add le_rfl (le_trans ?_ (ShuktaAnalysis.sum_small_prime_kernel_le (κ := κ)
    (fun y hy => ⟨integrated_quartic_nonneg hy.le, integrated_quartic_le_four_add_log hy⟩) hc hm))
  have hK (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) :=
    div_nonneg (integrated_quartic_nonneg (div_nonneg hx hp)) hx
  refine le_trans (sum_le_sum fun p _ => ?_) (sum_le_sum_of_subset_of_nonneg (fun p hp => by
    simp at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩)
    (fun p _ _ => mul_nonneg (log_natCast_nonneg p) (hK _ _ (by positivity) (by positivity))))
  have hl := log_natCast_nonneg p
  obtain ⟨hs, hs'⟩ := hSubgradBound p
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hK _ _ (by positivity) (by positivity)))
    (mul_nonneg hs hl)).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl hs')
      (hK _ _ (by positivity) (by positivity)))

theorem arithmetic_frobenius_share_bounds (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ arithmeticFrobeniusShare L σ p ∧ arithmeticFrobeniusShare L σ p ≤ 1 := by
  obtain ⟨hPrimeShareComponentNonneg, hSmallUpper, -⟩ := arith_frob_share_distribution L
  exact ⟨hPrimeShareComponentNonneg σ p, (single_le_sum (fun c _ => hPrimeShareComponentNonneg c p) (mem_univ σ)).trans (hSmallUpper p)⟩

theorem exists_lifted_filtration_of_split {q : Nat.Primes} (hq : (q : ℕ) ∈ completelySplitPrimeSet L) : ∃ p : LiftedFiltration L, p.1.P = q := by
  have hTermBitBound := discr_coprime_of_completely_split hq
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 (by
    rw [card_residue_homs_eq_finrank (q : ℕ) hTermBitBound]
    exact Module.finrank_pos)).1
  exact ⟨⟨⟨q, ι⟩, hTermBitBound⟩, rfl⟩

/-- Grouping weighted lifted filtrations by rational prime gives a sum weighted by arithmetic Frobenius shares and prime logarithms. -/
theorem sum_lifted_prime_weights_eq_share (w : ShuktaAnalyticData L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusLifts σ S, w.normalizedPrimeLogWeight p * f p.1.P = ∑ P ∈ S, arithmeticFrobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← sum_log_weights_frobenius_lifts σ S f]
  simp [Ext.normalizedPrimeLogWeight, w.card_basis_index_eq_finrank]

theorem sixteen_mul_top_le_prime_mul_height {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hM := pos_of_mul_pos_right (ha0.trans_eq hmM.symm : 0 < m * M) hm0.le
  rw [div_le_iff₀ (by linarith)] at hhi
  nlinarith [mul_le_mul_of_nonneg_left hhi hm0.le, mul_le_mul_of_nonneg_right hr ha0.le]

theorem index_mul_start_div_scaled_start_le {idxType j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : idxType ≤ m) :
    idxType * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity), mul_comm idxType]
  exact mul_le_mul_of_nonneg_left (hκ.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hc))) hj.le

/-- Derives the cutoff, grid, modulus, and logarithmic error bounds needed for prime sum smoothing. -/
theorem amplification_window_and_modulus_bounds {w : ShuktaAnalyticData L} {c c' hLimitPreservesCompatibility cH m : ℕ} {q₀ : Nat.Primes} (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.componentModulus n ≤ P.commonModulus) ∧ 1 ≤ P.commonModulus ∧
      (Fintype.card w.D : ℝ) * Real.log (P.commonModulus : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.commonModulus ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.fieldConstant ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have hm1 : (1 : ℝ) ≤ m := by linarith [P.two_le_log_budget, P.log_budget_le_amplification]
  have hm0 := zero_lt_one.trans_le hm1
  have hq : (1 : ℝ) ≤ q₀ := mod_cast q₀.2.one_lt.le
  have hq0 := zero_lt_one.trans_le hq
  have hT := P.sc.hundred_le_scale
  have hℓ := P.two_le_log_budget
  let Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  have hqm := le_mul_of_one_le_right hq0.le (one_le_pow₀ (n := 2) hm1)
  have hqZ : (q₀ : ℝ) ≤ Z := by nlinarith
  have hZ := hq.trans hqZ
  have h4Z := (le_self_pow₀ (by linarith) w.card_basis_index_pos.ne').trans P.aux_window_power_le_scale
  have hZT : Z ≤ P.sc.T := by linarith
  have hlog := (log_le_log (zero_lt_one.trans_le hZ) hZT).trans P.split_reference_scale_bound
  have hv :=
    P.exp_width_le_prime_mul_gap.trans (mul_le_of_le_one_right hq0.le (sub_le_self _ (by positivity)))
  have hlq := (log_le_log hq0 P.base_prime_le_T).trans P.split_reference_scale_bound
  have hl := (log_le_log (exp_pos _) hv).trans hlq
  rw [log_exp] at hl
  have hK := mul_le_mul_of_nonneg_right
    (show (P.g.K : ℝ) ≤ 2 * P.Lp by exact_mod_cast P.constraint_height_mono) P.g.log_step_pos.le
  have he : exp (P.g.K * P.g.η) ≤ exp (P.Lp * P.g.η) * exp (P.Lp * P.g.η) := by
    rw [← exp_add, exp_le_exp]
    linarith
  have hm4 : (m : ℝ) ^ 4 ≤ Z := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hq) _
  have hlm := (log_le_log (by positivity) hm4).trans hlog
  rw [log_pow, Nat.cast_ofNat] at hlm
  have hc0 : 1 ≤ P.commonModulus := by rw [P.full_modulus_eq_component_mul_tail]
                                       exact P.component_modulus_pos _
  have hn : 0 < P.N₀ := by rw [P.aux_modulus_eq_prime_prod]
                           exact prod_pos fun Q _ => Q.2.pos
  have hn' : P.N₀ ≤ P.commonModulus := Nat.le_of_dvd hc0 (by
    rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  refine ⟨hZ, h4Z, hZT, hlog, hqZ, hv, hl, he, he.trans (le_trans ?_ hZT), hlm,
    (le_self_pow₀ hm1 (by decide)).trans (hm4.trans hZT), ?_, hc0,
    (mul_le_mul_of_nonneg_left P.log_common_modulus_le (by positivity)).trans P.basis_card_mul_log_budget_le_scale,
    hn, hn', (log_le_log (cast_pos.mpr hn) (cast_le.mpr hn')).trans P.log_common_modulus_le,
    ?_, by linarith, ?_, by linarith,
    by linarith [w.uniform_field_degree_estimates.hundred], ?_⟩
  · unfold Z
    rw [sq ((q₀ : ℝ) * _)]
    bound
  · intro n hn
    rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization, P.component_modulus_factorization]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (P.dyadic_exponent_le_terminal n hn)))
  · exact (mul_le_mul_of_nonneg_right P.mesh_le_inv_amplification hm0.le).trans_eq (inv_mul_cancel₀ hm0.ne')
  · exact (mul_le_mul_of_nonneg_right (w.uniform_field_degree_estimates.generated_integral_le_generic_pairing.trans P.field_constant_le_scale) (by positivity)).trans_eq (by ring)
  · apply div_le_div_of_nonneg_right _ hm0.le
    nlinarith

/-- The common modulus is a dyadic multiple of every component modulus, whose logarithm has explicit lower and upper bounds. -/
theorem component_modulus_dyadic_and_log_bounds {w : ShuktaAnalyticData L} {c c' hLimitPreservesCompatibility cH m : ℕ} {q₀ : Nat.Primes} (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.commonModulus = P.componentModulus n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.componentModulus n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (hLimitPreservesCompatibility : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.componentModulus n : ℝ) ∧ Real.log (P.componentModulus n : ℝ) ≤ Real.log (P.commonModulus : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hComponentModuliLeCommon, -⟩ := amplification_window_and_modulus_bounds P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨log_nonneg (mod_cast P.component_modulus_pos n),
    log_le_log (mod_cast P.component_modulus_pos n) (mod_cast hComponentModuliLeCommon n hn)⟩⟩
  · rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization, P.component_modulus_factorization]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.dyadic_exponent_le_terminal _ hn)
    grind
  · have h : (P.componentModulus n : ℝ) ≠ 0 := mod_cast (P.component_modulus_pos n).ne'
    rw [P.component_modulus_factorization] at h ⊢
    push_cast at h ⊢
    rw [mul_comm (w.m0 : ℝ), mul_assoc, mul_assoc] at h ⊢
    rw [log_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2, ← mul_assoc (w.m0 : ℝ)]
    linarith [P.log_dyadic_modulus_factor_bound n hn]

end ChebotarevSmoothingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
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
end
