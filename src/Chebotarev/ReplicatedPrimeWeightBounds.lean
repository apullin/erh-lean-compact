module

public import NumberFieldTransfer.Sampling.ResidueTowerRecursion
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import PrimeEstimate.QuarticSmoothing
import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Galois.FiniteProbeComparisons
public import Amplification.Galois.StepTruncationTransfer
public import NumberFieldTransfer.Nodes.DivisorReduction
public import NumberFieldTransfer.Sampling.TowerCapacity
import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import Amplification.Frobenius.CombinedDigitReductions
public import Amplification.Windows.InterpolationScales
public import Amplification.Lifts.ResidueTowerPairings
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Lifts.CenteredComparisons
public import Amplification.Frobenius.StageRealizations
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.WeightedProfileSums
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Fourier.ShiftEnergy
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import DigitFiltration.Replication.IndependentCones
public import Amplification.Frobenius.ResiduePatching
import NumberFieldTransfer.Sampling.RandomizedRadixLifts
import Filtration.Valued.MeasuredCells
public import Amplification.Windows.QuarticTiles
import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Profiles.FiberFieldExpansion
import Filtration.Geometry.CatZeroSpaces
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import Chebotarev.SplitPrimeClusters
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import PrimeEstimate.TiledWindowSums
public import Mathlib
public import ShuktaDegree.AdelicConstruction
public import PrimeEstimate.PrimeIntervalMass

/-! Constructs admissible split-prime residue towers and combines replicated digit witnesses and auxiliary local pairings into a global prime-weighted inequality. -/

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

set_option maxHeartbeats 800000 in
/-- Bounds the inner product of the combined Galois evaluation with a coprime mod-N0 reduction by 1 / sc.T. -/
theorem tower_pairing_le_inv_scale (hH : HasStepDigitPatternLifts L) (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral),
    w.HasAccurateFieldWindow c sc g →
    ∀ (p0 : LiftedFiltration L), ((p0.1.P : ℕ) ∈ ShuktaAnalysis.completelySplitPrimeSet L) → ((p0.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : ShiftedLatticeFiltration g sc.n R τ₀ τ₁ (((p0.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N0 u : ℕ), 1 ≤ N0 → Nat.Coprime N0 (p0.1.P : ℕ) →
      sc.T ^ c * ((p0.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N0 * u : ℕ) : ℝ) →
      (card w.D : ℝ) * log ((N0 * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N0 * u)] (J : w.GaloisProjectiveLiftFamily sc (N0 * u) fun tau => (C.S R tau).prefixAggregate) (X : DigitSampleSpace → modularBasisCoordinates w.D (N0 * u)),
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
    have ht : 1 ≤ t := by linarith only [hHundred]
    have htPos := zero_lt_one.trans_le ht
    have hb : 1 ≤ b := (one_le_pow₀ ht).trans hScalePowLeBeta
    have hbPos := zero_lt_one.trans_le hb
    have hbt := one_le_mul_of_one_le_of_one_le hb ht
    have hTimeExponentControl (m : ℕ) (hm : m ≤ c) := (pow_le_pow_right₀ ht hm).trans hScalePowLeBeta
    have hYBounds := lower_le_Y_and_seven_le_Y sc
    have hY : 1 ≤ sc.Y := by linarith only [hYBounds.2]
    have hnT : (sc.n : ℝ) ≤ t := cast_levels_le_scaleT sc
    have hTa : t ≤ ta := le_self_pow₀ ht (by omega)
    have hT20 : t ≤ t ^ 20 := le_self_pow₀ ht (by norm_num)
    have hT20One := one_le_pow₀ (n := 20) ht
    have hBasis := w.uniform_field_degree_estimates.binary_form_basis_height_bound 1
    have hField : 1 ≤ f := hBasis.one_le
    have hFieldT : f ≤ t := (le_self_pow₀ hField (by decide)).trans hConstPow
    have hd : 1 ≤ d := one_le_cast.mpr w.card_basis_index_pos
    have hdT : d ≤ t := hBasis.card_le.trans hFieldT
    have hpOne : 1 ≤ (p : ℝ) := mod_cast p.2.one_lt.le
    have hRT : (R : ℝ) ≤ t + 1 := (cast_le.mpr hRank).trans (by push_cast; gcongr)
    obtain ⟨generator, hGeneratorHouseBound, hKernelGeneratorCondition, hConstructedSpanNormLe⟩ := exists_tower_coefficients_of_split w p0 hsplit R hRankPos tau0 tau1
    let V := f ^ 4 * (f ^ 2 * (p : ℝ) ^ 2)
    let C := c0 + aH
    let E := (t ^ 20) ^ C
    let D := 8 * ((R : ℝ) + 1) * d * b
    have hHouseBound : 1 ≤ f ^ 2 * (p : ℝ) ^ 2 := by bound
    have hV1 : 1 ≤ V := by unfold V; bound
    have hD : 1 ≤ D := by unfold D; bound
    have hE : 1 ≤ E := by unfold E; bound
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
        hBasis he1 hHouseBound hGeneratorHouseBound (by
          change V ≤ _
          refine le_trans ?_ hPowerLower
          calc
            _ = 1 * V * 1 := by simp
            _ ≤ _ := by gcongr) hScaledModulusLeBase hdvd _ (DigitProbability.local_const_variable ())
    rw [← hTowerPrimeEq] at hInitialLeTarget hGap hPowerLower hScaledModulusLeBase hModulusLower
    change G.M 0 ≤ m at hInitialLeTarget
    change _ * ((m : ℝ) - G.M 0) ≤ _ at hGap
    have base_le i := Nat.le_mul_of_pos_left G.B₀ (pow_pos G.q₀.2.pos i)
    have hTargetLeTwiceMZero : (m : ℝ) ≤ 2 * (G.M 0 : ℝ) := by
      have h4 : (4 : ℝ) ≤ 4 * d * b := by
        linarith only [one_le_mul_of_one_le_of_one_le hd hb]
      linarith only [hGap, cast_nonneg (α := ℝ) (G.M 0),
        mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr (cast_le.mpr hInitialLeTarget))]
    have hRModulusLeBaseReal : (G.rModulus : ℝ) ≤ G.B₀ :=
      (le_mul_of_one_le_left (by positivity) hV1).trans hScaledModulusLeBase
    let B := b * t ^ 20
    let W := 32 * ((G.n : ℝ) + 1) * d * b
    let Y := sc.Y ^ sc.n
    change W * Y * B ^ C ≤ (G.rModulus : ℝ) at hModulusLower
    have hOneLeBetaMulT20 := one_le_mul_of_one_le_of_one_le hb hT20One
    have lower {z : ℝ} (hz : z ≤ B ^ C) (hz0 : 0 ≤ z) : Y * z ≤ (G.rModulus : ℝ) := by
      refine hModulusLower.trans' ?_
      nth_rw 1 [← one_mul Y]
      gcongr
      unfold W
      bound
    have lift {x : ℝ} (hx : t ≤ x) {i j k : ℕ} (hi : 1 ≤ i) (hk : i * j ≤ k) :
        (b * t ^ i) ^ j ≤ (b * x) ^ k := by
      refine le_trans ?_ (pow_le_pow_right₀ (by bound [ht.trans hx]) hk)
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
      rw [← pow_mul]; gcongr; omega
    have window (k : ℕ) (x : ℝ) (ht : t ≤ x) (hp : x ^ k ≤ t ^ c)
        (hb : (b * x) ^ k ≤ bt ^ c) : w.HasScaledFieldWindow k sc g x :=
      have hx : 0 < x := htPos.trans_le ht
      have hi := inv_anti₀ (pow_pos hx _) hp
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
      (by rw [← pow_mul]; gcongr; omega) (lift le_rfl (by omega) (by omega))
    have hJ τ := (large G.n 0 τ).rescaleRank w (sc' := sc') rfl rfl rfl rfl
      hT20 (invPow (by omega))
      (le_max_of_le_right (hLiftGLeProductPow.trans (pow_le_pow_right₀ hbt (by omega)))) le_rfl (large G.n 0 τ).hat
    choose J' hChosenTowerEval using hJ
    have hN2 : (G.N : ℝ) ≤ 2 * t ^ 8 := by
      rw [hCeil]
      linarith only [ceil_lt_add_one (pow_nonneg htPos.le 8), one_le_pow₀ (n := 8) ht]
    let A := (p : ℝ) ^ ((G.n : ℝ) / d)
    change t ^ c * A ≤ (u : ℝ) at hu
    have hAdm : G.IsAdmissiblePartitionPair w c0 sc' g p0 tau0 tau1 cap err err := by
      exact ⟨⟨⟨⟨by
            change _ ≤ ((t ^ 20) ^ c0)⁻¹
            rw [← pow_mul]
            exact invPow (by omega), le_rfl⟩, hNewWindow.1⟩, hNewWindow⟩,
        hTowerPrimeEq.symm,
        hKernelGeneratorCondition,
        hTowerPrimeEq ▸ hq.trans hT20,
        hRank,
        hTowerCardLeT20,
        by
          refine le_trans ?_ hPowerLower
          calc
            _ ≤ E := pow_le_pow_right₀ hT20One (by omega)
            _ = E * 1 * 1 := by simp
            _ ≤ _ := by gcongr,
        by
          have hu0 : (0 : ℝ) < (G.u : ℝ) := cast_pos.mpr (pow_pos G.q₀.2.pos _)
          change _ ≤ b⁻¹
          field_simp
          exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hE hV1)).trans hPowerLower,
        by
          intro P hP
          have hP' := (sc.has_bounded_filtration_support P hP).2
          have hr : (0 : ℝ) < (G.rModulus : ℝ) := cast_pos.mpr (NeZero.pos _)
          change _ ≤ b⁻¹ / 8
          field_simp
          have h : (P : ℝ) ^ sc.n ≤ Y := by unfold Y; gcongr
          calc
            _ = W * (P : ℝ) ^ sc.n * 1 := by unfold W; ring
            _ ≤ _ := hModulusLower.trans' (by
              gcongr
              bound),
        by
          have h : B ^ c0 ≤ B ^ C := pow_le_pow_right₀ hOneLeBetaMulT20 (by omega)
          exact lower h (by positivity),
        tower_log_size_le_T_pow_twenty G hHundred hRT (by positivity) hInitialLeTarget (cast_le.mp hRModulusLeBaseReal) hTargetLog,
        by positivity,
        hNewShareBound,
        hNewTotalLiftError,
        one_le_pow₀ hOneLeBetaMulTPow,
        hTowerLogRatioLeT20,
        le_max_of_le_right hNewLiftCapacity,
        hTowerStrongError,
        le_max_of_le_right hNewTwoStageCapacity⟩
    have hStep : ((p0.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hTowerPrimeEq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le htPos hT20) _) (by positivity)
    have : NeZero N0 := ⟨by omega⟩
    have logBound {q : ℕ} [NeZero q] (h : q ≤ m) : d * log q ≤ t :=
      (mul_le_mul_of_nonneg_left (log_le_log (mod_cast NeZero.pos q) (mod_cast h)) (by positivity)).trans hTargetLog
    have hLog := logBound (Nat.le_of_dvd (NeZero.pos m) (dvd_mul_right N0 u))
    have hcard : log (card (modularBasisCoordinates w.D N0)) ≤ t := by
      rw [card_fun, ZMod.card, cast_pow, log_pow]
      exact hLog
    let basis := w.binaryFormBasisPolynomial 1
    let red := reduceBasisCoords basis N0
    have hU := G.uniform_large_coords (Nat.zero_le G.n)
    have hLift := G.lift_reduce_large_eq (Nat.zero_le G.n)
    have hloc : Loc (red ∘ G.has_nontrivial_field_element 0) := by
      rw [← hLift]
      exact hU.1.comp (red ∘ liftModularBasisVector basis)
    have hEntropy := (ShuktaAnalysis.entropy_le_log_fintype_card hloc).trans hcard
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
              _ ≤ t ^ 51 := by rw [pow_succ' t 50]; gcongr; linarith only [hHundred]
              _ ≤ _ := pow_le_pow_right₀ ht (by omega)
          calc
            _ ≤ (2 * t ^ 8) * t ^ 2 * A * N0 * t ^ 40 := by gcongr
            _ ≤ _ := by
              have h := (mul_le_mul_of_nonneg_right hpow (show 0 ≤ A by positivity)).trans hu
              change ((N0 * u : ℕ) : ℝ) ≤ _ at hTargetLeTwiceMZero
              rw [cast_mul] at hTargetLeTwiceMZero
              linarith only [mul_le_mul_of_nonneg_right h (cast_nonneg N0), hTargetLeTwiceMZero])
      (100 * err * t) (by positivity) hTowerKappaBound (fun k _ hk τ => by
        rw [cone_pairing_comm]
        exact (large _ _ τ).pairing_bound_for_projective_box w hFieldT
          (G.uniform_large_coords hk.le) hloc hEntropy)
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
      linarith only [hGap]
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
          intro h'; apply h; simp only [Function.comp_apply, h']) hRhoBound)
        (by linarith only [LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc'])
        (hcard.trans hT20)
    have h1 : conePairing x P - conePairing x Q ≤ 1 / (4 * t) := by
      have hn := combined_norm_le_card_mul_two_sqrt w J hX
      rw [card_galois_eq_card_basis w] at hn
      have hs : √t ≤ t := sqrt_le_iff.mpr ⟨htPos.le, le_self_pow₀ ht (by decide)⟩
      have hNorm : radialNorm x ≤ t * (2 * t) := hn.trans (by gcongr)
      have hTauBound : sc'.τ ≤ (t ^ 40)⁻¹ := inv_anti₀ (by positivity) (hTimeExponentControl 40 (by omega))
      have hf := fano_bound_le_two_inv_pow_ten hHundred (x := sc'.τ / 4) (by positivity) (by linarith only [hTauBound, hTau])
      refine (le_abs_self _).trans ((abs_pairing_sub_le_norm_mul_dist x P Q).trans
        ((mul_le_mul hNorm (hF.trans (mul_le_mul_of_nonneg_left hf (by norm_num))) dist_nonneg
          (by positivity)).trans ?_))
      have h7 := hHundred.trans (le_self_pow₀ ht (by decide : 7 ≠ 0))
      field_simp
      linarith only [h7]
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
        · refine le_trans (DigitProbability.uniform_event_prob_mono fun o h => ?_) (hRhoBound.trans (by linarith only [hTau]))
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
    linarith only [h1, h2, h3, (show 1 / (2 * t) + 1 / (4 * t) + 1 / (4 * t) = 1 / t by ring)]
/-- Constructs a step chain whose final profiles agree with the combined tile and equivariant limit profiles. -/
theorem exists_step_chain_for_limit_profile {g : IsScaledIntegral} {Lp : ℕ} (t : EquivariantLimitData g Lp) (σ : L ≃ₐ[ℚ] L) {n iA tileEnd : ℕ}
    (hK : g.K ≤ 2 * Lp) (hTileStart : Lp ≤ iA) (hTileOrder : iA ≤ tileEnd) (hTileEnd : tileEnd ≤ g.K)
    (hn : t.n ≤ n) (h1 : 1 ≤ n) :
    ∃ C : ShiftedLatticeFiltration g n (t.n + 1) 1 σ (exp ((Lp : ℝ) * g.η)),
      ∀ tau, (C.S (t.n + 1) tau).f = (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (t.rankDropPrefixBox iA) tau).f := by
  classical
  have hft : ∀ i, t.rankProfile i ≤ t.n := fun i => t.anti (Nat.zero_le i)
  have hex : ∀ r : ℕ, ∃ i, t.rankProfile i ≤ r := fun r => ⟨g.K, by rw [t.zero g.K le_rfl]; exact Nat.zero_le r⟩
  let h r := Nat.find (hex r)
  have hlt (r i) : r < t.rankProfile i ↔ i < h r :=
    ⟨fun hi => lt_of_not_ge fun e => (hi.trans_le (t.anti e)).not_ge (Nat.find_spec (hex r)),
      fun hi => lt_of_not_ge (Nat.find_min (hex r) hi)⟩
  have hScaledKernelNormNonneg : ∀ r, (if r < t.n then min (h r) iA - (h r - Lp) else tileEnd - iA) ≤ Lp := by
    intro r
    split_ifs <;> omega
  refine ⟨⟨fun r tau => ⟨fun _ => 1,
      fun i => (if tau = 1 then (if t.n < r then (if iA ≤ i ∧ i < tileEnd then 1 else 0) else 0) else 0) +
        (if tau = σ then (if i < iA then min (t.rankProfile i) r - min (t.rankProfile (i + Lp)) r else 0) else 0),
      fun _ => le_rfl, fun _ _ => rfl⟩,
    fun r => if r < t.n then h r - Lp else iA,
    fun r => if r < t.n then min (h r) iA - (h r - Lp) else tileEnd - iA,
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r tau i
    have a1 := hft i
    dsimp only
    split_ifs <;> omega
  · intro tau i
    dsimp only
    split_ifs <;> omega
  · intro r _
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ g.log_step_pos.le
    exact_mod_cast hScaledKernelNormNonneg r
  · intro r hr i
    have a1 := hft i
    have a2 := hft (i + Lp)
    have a3 := t.anti (Nat.le_add_right i Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · rw [stepAutomorphism, ite_eq_right (by omega)]
      have e1 := hlt r i
      have e2 := hlt r (i + Lp)
      dsimp only
      by_cases a : i < h r <;> by_cases b : i + Lp < h r <;>
        simp only [a, b, iff_true, iff_false, not_lt] at e1 e2 <;> split_ifs <;> first | omega | simp_all
    · have hrN : r = t.n := by omega
      subst hrN
      rw [stepAutomorphism, ite_eq_left rfl]
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro r hr tau hTauBound
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    rcases Nat.lt_or_ge r t.n with hrn | hrn
    · rw [stepAutomorphism, ite_eq_right (by omega)] at hTauBound
      dsimp only
      split_ifs <;> omega
    · have hrN : r = t.n := by omega
      subst hrN
      rw [stepAutomorphism, ite_eq_left rfl] at hTauBound
      dsimp only
      split_ifs <;> first | omega | simp_all
  · intro tau
    funext i
    have a1 := hft i
    have a2 := hft (i + Lp)
    simp only [galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, EquivariantLimitData.binomialLayer]
    split_ifs <;> omega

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
  have hv (k) : IsDeterminedBy (V k) (W k) := fun _ _ e => congrArg Prod.snd e
  have hr (k) : IsDeterminedBy (R k) (W k) := fun _ _ e =>
    Prod.ext (hy k _ _ (congrArg Prod.fst e)) (hv k _ _ e)
  have hV k := (hu k).1.local_of_determined_by (hv k)
  have ha (k) : w.boxGaloisLifts (J k) (X k) ∈ replicableFixedSet h (W k) :=
    ⟨(hbox k).1.mono (fun _ _ e => congrArg Prod.fst e), (hbox k).2⟩
  have hb k := partition_mem h (hu k).1 (hv k)
  have hc k := partition_mem h (hu k).1 (hr k)
  have hp := (finset_box_independent_cones (W := h.W) he hi (fun k => replicable_fixed_set_closure h (W k))
    (fun _ _ hy => ⟨hy.2, hy.1⟩) (fun k => (replicable_fixed_set_closure h _).box _ (ha k) _ (hb k))
    hc hS (y' := 0) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2.2.1
  rw [box_zero_right, cone_pairing_zero_right, add_zero] at hp
  have hR := finset_box_partition_eq_joint h (jointly_indep_of_factors he hr)
    (fun k => (hu k).1.local_of_determined_by (hr k))
  change conePairing ((_ ⊞₂ kernelPartitionFiltration h.W _) ⊞₂ S)
    (kernelPartitionFiltration h.W (fun o k => R k o)) ≤ _
  rw [← hR, ← finset_box_partition_eq_joint h (jointly_indep_of_factors he hv) hV]
  unfold boxGaloisLiftFamilies
  rw [box_finset_boxes_of_indep h he _ _ ha hb, hp]
  have hk (k) : conePairing (w.boxGaloisLifts (J k) (X k) ⊞₂ kernelPartitionFiltration h.W (V k))
      (kernelPartitionFiltration h.W (R k)) ≤ θ + log (card (Θ k)) := by
    have hi := IsLocallyUniform.indep_generated_of_disjoint_supports (E := X k) (E' := V k) (hu k)
    have hY := partition_mem h (hx k).1 (hy k)
    have hfix := partitionFiltration_fixed_by_stabilizer (W := h.W) (hV k)
    unfold R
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
  (w.boxDigitPatternLifts (fun i : κ × Fin D.N => D.tileProjectivePair i.1) (fun i o => lowerFrameTruncation (componentModulus i.1) (X i o)) ⊞₂
      (w.boxDigitPatternLifts (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ kernelPartitionFiltration w.W (fun o i => tailDigits (componentModulus i.1) (D.v' i.1) (X i o)))) ⊞₂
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
    ∀ {w : ShuktaAnalyticData L} {c c1 k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {componentModulus : κ → ℕ}
      [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus), cG ≤ c1 → 20 * c1 + 2 ≤ k →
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
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, hScale, -, -, hError, hAccurate⟩ := hs'
  have hn : s.n = D.sc.n := hsn.trans D.power_scale_extension.2.1
  have hy : s.Y = D.sc.Y := hsY.trans D.power_scale_extension.2.2.2.1
  have hOuterError := hU.2.2.2.2.2.2.1
  obtain ⟨tileProjectivePair, JB, twistedPrefixPair, J, hTilePairEvaluationPreserved, hJB⟩ := compare D (by omega) hk hc s s1 hs hs1
  have hFull (α : κ) : componentModulus α = w.m0 * D.M α * D.v₁ := by
    rw [D.component_modulus_factorization]
    simp only [ReplicatedDigitPairingData.M, ReplicatedDigitPairingData.N₀, mul_assoc]
  have hsplit (α : κ) : commonModulus = w.m0 * D.M α * (D.v₁ * D.v' α) := by
    refine (D.full_modulus_eq_component_mul_tail α).trans ?_
    rw [hFull, mul_assoc]
  have hComponentDigitBoxDist := dist_replicated_box_middle_eval_le D hExponent hs hs1 hU tileProjectivePair JB twistedPrefixPair J
  -- Both the local pairings and the compensator use the same modulus bounds.
  have hT := D.sc.hundred_le_scale
  have ht : 1 ≤ D.sc.T := by linarith only [hT]
  have ht0 := zero_lt_one.trans_le ht
  have hb := D.g.base_scale_pos
  have hb1 : 1 ≤ D.g.β := (one_le_pow₀ ht).trans D.scale_capacity_bound.1.2.2.2.1
  have hTk : s.T = D.sc.T ^ k := hScale.trans D.power_scale_extension.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := hTk.symm ▸ le_self_pow₀ ht (by omega)
  have hst := ht.trans hTs
  have hcard : (card (κ × Fin D.N) : ℝ) ≤ s.T := by
    rw [card_prod, card_fin, cast_mul, hScale]
    exact D.card_mul_le_scale hk
  have hkc (r : ℕ) (hr : r ≤ a) : k * r ≤ c :=
    (Nat.mul_le_mul_left k (show r ≤ c1 by omega)).trans (by omega)
  have hSize (α : κ) {r n : ℕ} (hr : r ≤ a) (hn' : n ≤ s.n + 2) :
      s.Y ^ s.n * (D.g.β * s.T) ^ (r * n) ≤ (D.M α : ℝ) := by
    refine le_trans ?_ (D.aux_prime_product_lower_bound.trans (cast_le.mpr
      (Nat.le_of_dvd (NeZero.pos (D.M α)) (dvd_mul_right D.N₀ (D.u α)))))
    rw [hy, hn, hTk]
    have hY := D.sc.seven_le_upperY
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hb1 ht)
      (Nat.mul_le_mul (hkc r hr) (show n ≤ D.sc.n + 2 by omega)))
    rw [mul_assoc k, pow_mul _ k, mul_pow _ _ k]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_self_pow₀ hb1 (by omega)) (by positivity)) _
  have hlog {q : ℕ} [NeZero q] (hq : q ∣ commonModulus) : (card w.D : ℝ) * log q ≤ s.T :=
    (mul_le_mul_of_nonneg_left (log_le_log (cast_pos.mpr (NeZero.pos q))
      (cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) hq))) (by positivity)).trans
        (D.dim_mul_log_full_modulus_le_z.trans (D.entropy_cap_le_T.trans hTs))
  have hRem (i : κ × Fin D.N) : log (card (D.RemainingCoordinates i.1)) ≤ s.T := by
    have hq : D.v₁ * D.v' i.1 * w.m0 ∣ commonModulus :=
      ⟨D.M i.1, (hsplit i.1).trans (by ring)⟩
    have e : card (D.RemainingCoordinates i.1) = (D.v₁ * D.v' i.1 * w.m0) ^ card w.D := by
      simp [ReplicatedDigitPairingData.RemainingCoordinates, modularBasisCoordinates, mul_pow]
    rw [e, cast_pow, log_pow]
    exact hlog hq
  have hLocal (α : κ) (Y : DigitSampleSpace → modularBasisCoordinates w.D (D.M α)) (hu : IsLocallyUniform Y) :
      conePairing (w.boxGaloisLifts (J α) Y) (kernelPartitionFiltration w.W fun o =>
        reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀ (w.liftBasisVariable 1 Y o)) ≤ 1 / s.T := by
    obtain ⟨hTileStart, hTileOrder, hTileEnd⟩ := D.tiles α
    obtain ⟨C, hC⟩ := exists_step_chain_for_limit_profile (D.rankProfile α) D.σ (n := s.n) D.constraint_height_mono hTileStart hTileOrder hTileEnd
      (by rw [hn]; exact D.profile_depth_le_scale_depth α) s.one_le_digit_depth
    have hStepNonneg : exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
      rw [D.lifted_base_prime_eq]
      refine D.exp_width_le_prime_mul_gap.trans (mul_le_mul_of_nonneg_left ?_ (cast_nonneg _))
      have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le ht0 hTs
      linarith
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
      D.p₀ ?_ ?_ _ 1 D.σ ?_ (Nat.succ_pos _) (C.mono hStepNonneg) D.N₀ (D.u α) NeZero.one_le ?_ ?_
      (hSize α (by omega) le_rfl) (hlog ⟨w.m0 * (D.v₁ * D.v' α), (hsplit α).trans (by change _ = D.M α * _; ring)⟩) J' Y hu
    · rw [D.lifted_base_prime_eq]; exact D.base_prime_completely_split
    · rw [D.lifted_base_prime_eq]; exact D.base_prime_le_T.trans hTs
    · have := D.profile_depth_le_scale_depth α
      omega
    · rw [D.lifted_base_prime_eq]
      show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
      exact Nat.Coprime.prod_left fun Q hQ =>
        (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.aux_prime_conditions Q hQ).2.1 (Subtype.ext h)
    · rw [D.lifted_base_prime_eq]
      refine le_trans ?_ (D.tower_factor_lower_bound α)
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
        · exact Nat.zero_le _)
      (fun i j hj => ite_eq_right (not_lt.mpr hj)) (fun i => D.M i.1) (fun i => hSize i.1 (by omega) (by omega))
      (fun i => J i.1) (fun i => D.RemainingCoordinates i.1) hRem (projectedComponent D X) (D.replicatedOuterDigits X)
      hJoint D.Ps (fun p hp => by
        obtain ⟨h1, h2, h3, h4, -⟩ := D.frobenius_prime_conditions p hp
        refine ⟨h1, h2, h3.trans hTs, fun i => ?_⟩
        rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
        exact le_of_mul_le_mul_left (by linarith only [h4 i.1]) hb)
      (fun i p => D.s i.1 p) (fun i p => by
        rcases D.weight_eq_zero_or_in_range i.1 p with h | ⟨h1, h2⟩
        · rw [h]; exact ⟨le_rfl, mul_nonneg hb.le (ht0.le.trans hTs)⟩
        · exact ⟨(div_nonneg hb.le ht0.le).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs hb.le)⟩)
  have hFamilyCompatibility := (locally_uniform_pair_iff.mp hU).2.2
  have hXZ : IsLocallyUniform (fun o => ((fun i => X i o), Z o)) := by
    have h := DigitProbabilityLemmas.locally_uniform_comp_equiv hU ((e.symm).prodCongr (Equiv.refl correctionSampleType))
    have hE : ∀ o, e.symm (fun i => (projectedComponent D X i o, D.replicatedOuterDigits X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  let lifts := fun i : κ × Fin D.N => J i.1
  let U := projectedComponent D X
  let V := D.replicatedOuterDigits X
  let localData := w.toNumberFieldLocalShuktaData
  obtain ⟨huv, heuv⟩ := locally_uniform_pi_iff.mp hJoint
  have hmid (i : κ × Fin D.N) := DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := U i)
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
  have hHundredLeTime : (100 : ℝ) ≤ D.refinedScale.T := D.refinedScale.hundred_le_scale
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
  · have hind : Indep (fun o i => U i o) (fun o i => V i o) :=
      indep_pi_of_jointly_indep_factors heuv (A := U) (B := V) (fun _ _ _ e => congrArg Prod.fst e)
        (fun _ _ _ e => congrArg Prod.snd e) (fun i =>
          IsLocallyUniform.indep_generated_of_disjoint_supports (E := U i) (E' := V i) (huv i))
    rw [norm_sq_box localData hFamilyCompatibility hfixed hCompensatorFixedByAux,
      norm_sq_box localData hind hbox (partitionFiltration_fixed_by_stabilizer hV),
      norm_sq_partitionFiltration hV, add_right_comm, ← hScale]
    have hS := pow_le_pow_left₀ (radial_norm_nonneg _) hSn 2
    rw [← pow_mul, show 4 * 2 = 8 by rfl] at hS
    have hNorm : radialNorm (w.boxGaloisLiftFamilies lifts U) ^ 2 ≤ 4 * s.T ^ 5 := by
      have hD : (card (L ≃ₐ[ℚ] L) : ℝ) ≤ s.T := by
        rw [PrimePowerResidueTower.card_galois_eq_card_basis w]
        have h1 : 1 ≤ w.fieldConstant := by linarith only [w.uniform_field_degree_estimates.hundred]
        exact (w.card_basis_index_le_field_constant.trans
          ((le_self_pow₀ h1 (by decide)).trans D.scale_capacity_bound.2.2.2)).trans hTs
      have hN := (ZeroWeightPairingBounds.radial_norm_finset_box_le_sum w univ
        (fun i => w.boxGaloisLifts (lifts i) (U i))).trans (sum_le_sum fun i _ =>
          CombinedEvaluationBounds.combined_norm_le_card_mul_two_sqrt w (lifts i) (hmid i))
      rw [sum_const, card_univ, nsmul_eq_mul] at hN
      refine (pow_le_pow_left₀ (radial_norm_nonneg _) hN 2).trans ?_
      calc
        _ ≤ (s.T * (s.T * (2 * √s.T))) ^ 2 := by gcongr
        _ = _ := by simp only [mul_pow, sq_sqrt (ht0.le.trans hTs)]; ring
    have hH : H (fun o i => V i o) ≤ s.T ^ 2 := by
      refine (entropy_le_log_fintype_card hV).trans ?_
      rw [Fintype.card_pi, Nat.cast_prod, log_prod (fun i _ => by positivity)]
      refine (sum_le_sum fun i _ => hRem i).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, pow_two]
      exact mul_le_mul_of_nonneg_right hcard (ht0.le.trans hTs)
    have h8 : 0 ≤ s.T ^ 8 := by positivity
    linarith only [hS, hNorm, hH, h8, pow_le_pow_right₀ hst (by decide : 5 ≤ 8),
      pow_le_pow_right₀ hst (by decide : 2 ≤ 8), mul_le_mul_of_nonneg_left s.hundred_le_scale h8]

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
  have hFirstBoxNearbyRational : w.HasNearbyRationalFiltration v1 (2 * (R + R + 4)) (w.numberFieldFiltrationDegree v1) 0 :=
    ⟨v1, ⟨hv1.fin, hv1.mean, hv1.range, le_rfl⟩, by simp⟩
  obtain ⟨v2, hv2, hSecondBoxOrdinaryDegree, hSecondBoxAdjustedDegree⟩ :=
    exists_finite_probe_bound w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv1.mean hFirstBoxNearbyRational hDelta hDelta1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, hNormSqUpper⟩ :=
    exists_finite_probe_bound w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv2 hSecondRemainderCentered hPhi2 hDelta hDelta1
      (by linarith) hR rfl rfl
  have hc : 0 < w.fieldConstant := by linarith only [w.uniform_field_degree_estimates.hundred]
  set Λ := log (100 * R / δ)
  have hPenaltyNonneg : 0 ≤ Λ := log_nonneg (by rw [le_div_iff₀ hDelta]; linarith)
  have penalty (t : ℝ) (ht : 0 < t) (ht' : 2 * t ≤ 100 * R) :=
    show w.fieldConstant * t * log (2 * t / δ) ≤ w.fieldConstant * t * Λ from
    mul_le_mul_of_nonneg_left (log_le_log (div_pos (by positivity : 0 < 2 * t) hDelta)
      (div_le_div_of_nonneg_right ht' hDelta.le)) (mul_nonneg hc.le ht.le)
  have h1 := penalty (R + R + 4) (by linarith) (by linarith)
  have h2 := penalty (R + 2 * (R + R + 4) + 4) (by linarith) (by linarith)
  have h3 := penalty (2 * (R + 2 * (R + R + 4) + 4) + R + 4) (by linarith) (by linarith)
  have hK : 0 ≤ w.fieldConstant * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le hPenaltyNonneg) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv2.ht, hv1.ht]
  · have step {x y z u v : w.W.M.F} {a b c : ℝ} (h : dist x (y ⊞₂ z) ≤ a)
        (hy : dist y u ≤ b) (hz : dist z v ≤ c) :=
      (dist_triangle x _ (u ⊞₂ v)).trans (add_le_add h
        ((dist_box_le_sum_dist y z u v).trans (add_le_add hy hz)))
    have h1 := step hFirstBoxOrdinaryDegree hSecondDist (dist_self phi1).le
    have h2 := step hSecondBoxOrdinaryDegree hFirstDist h1
    exact (step hdy h2 (dist_self phi2).le).trans (by linarith)
  · have hT : 0 ≤ δ * w.weightedLocalPointDistance ν := mul_nonneg hDelta.le (GaloisShuktaAnalysis.filtration_bound_of_equivariant_arrow ν)
    have hd1 : w.localPointAdjustedFiltrationDegree ν v1 = w.numberFieldFiltrationDegree v1 - digitBoxSum ν v1 := rfl
    have k1 := hFirstBoxAdjustedDegree ν
    have k2 := hSecondBoxAdjustedDegree ν
    have k3 := hNormSqUpper ν
    linarith

end EquivariantRankArrow

namespace ReplicatedDigitPairingData

open Classical in
def RationalBound (cChain : ℕ) : Prop :=
    ∀ {w : ShuktaAnalyticData L} {c c1 k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {componentModulus : κ → ℕ}
      [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : ReplicatedDigitPairingData w c c1 k κ componentModulus commonModulus), cChain ≤ c1 → 20 * c1 + 1 ≤ c →
    ∀ X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus, IsLocallyUniform (fun o i => X i o) →
    let R1 := (D.N * D.R * D.sc'.T) ^ cChain
    let m1 := (D.N * D.R * D.sc'.T * log (D.g.β * D.sc'.G)) ^ cChain
    ∃ firstRationalApproximation secondRationalApproximation : w.W.M.F,
      w.IsRat firstRationalApproximation R1 (D.N * D.boxBoundA + R1) ∧
      dist firstRationalApproximation (w.boxDigitPatternLifts (fun i : κ × Fin D.N => D.tileProjectivePair i.1) (fun i o => lowerFrameTruncation (componentModulus i.1) (X i o))) ≤
        4 * w.fieldConstant * (D.ε + 1 / D.sc'.T) * sqrt (card κ * D.N) ∧
      w.localPointAdjustedFiltrationDegree (D.ν X) firstRationalApproximation ≤ D.N * (D.boxBoundA - ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * ∑ α,
        ((D.g.intervalBlockBox (D.iA α) (D.tileEnd α)).valuationFiltrationPairingSum (D.g.β * exp (D.tileEnd α * D.g.η)) (D.extendedLocalWeight α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.fieldConstant * D.ε * D.extendedWeightCap p * sqrt D.z)) + m1 ∧
      w.IsRat secondRationalApproximation R1 (D.N * D.boxBoundB + R1) ∧
      dist secondRationalApproximation (w.boxDigitPatternLifts (fun i : κ × Fin D.N => D.JB i.1) X) ≤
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
      simpa [herr, one_div, h.not_ge] using S.error_le_scale_bound
    have hR := le_trans (le_self_pow₀ ro (by omega)) $ le_trans rb $
      le_trans (le_self_pow₀ b hd) $ le_trans (by gcongr; bound) hcost

    -- Use the product of auxiliary primes to bound each component modulus.
    have tau := S.mismatch_tolerance_pos
    have nz := OuterDigitEntropy.middle_tail_moduli_ne_zero D
    have vn i := NeZero.mk (nz i).2
    have qm i : (q i : ℝ) ≤ m := by rw [fq]; exact_mod_cast Nat.le_mul_of_pos_right _ NeZero.one_le
    have N i := le_trans prod $ cast_le.mpr $ Nat.le_of_dvd (NeZero.pos (q i)) $ by
      rw [fact]
      iterate 2 apply dvd_mul_of_dvd_left
      apply dvd_mul_left
    have om i := Nat.mul_pos w.uniform_field_degree_estimates.clearing_integer_pos $ Nat.pos_of_ne_zero (nz i).1
    have htau i : 10 * card w.D * s.Y ^ s.n ≤ S.τ * q i := by
      apply le_trans _ (mul_le_mul hv (N i) (by positivity) tau.le)
      rw [le_inv_mul_iff₀ b0, mul_comm (10 * _), mul_left_comm]
      gcongr
      apply le_trans _ (le_self_pow₀ (by bound) (by simp; omega))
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
      · exact tt
      exact le_trans (by gcongr) (htau i)
    have pairB i : ∃ J : w.HasApproximateProjectivePair S σ m (B i).prefixAggregate,
        J.Y = (jb i).Y := by
      rcases til i with ⟨_, a,b⟩
      rw [(profile i).rank_drop_box_prefix_aggregate (a.trans b)]
      apply (jb i).rescaleRank w
      any_goals assumption
      rw [hy, hn]
      apply le_trans (htau i)
      gcongr 1
      apply qm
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
      · exact le_trans (le_self_pow₀ (by exact_mod_cast a.1.P.2.one_lt.le) w.card_basis_index_pos.ne') (fp a h).2.2.1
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
      exact .inl rfl
    · intro i a
      unfold extendedLocalWeight extendedWeightCap
      split_ifs <;> try rfl
      apply wc
    · intro a
      unfold extendedWeightCap
      split_ifs
      · exact cp a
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
      first | apply qm | rw [fq]; exact_mod_cast Nat.le_mul_of_pos_left _ NeZero.one_le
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
  have hN1 : (1 : ℝ) ≤ D.N := one_le_cast.2 D.replicated_card_bound
  have hTS : D.sc.T ≤ S :=
    (le_self_pow₀ (by linarith only [D.sc.hundred_le_scale]) (by omega : k ≠ 0)).trans_eq D.power_scale_extension.2.2.2.2.1.symm
  have data_const_le_T := ((le_self_pow₀ (by linarith only [w.uniform_field_degree_estimates.hundred] : 1 ≤ w.fieldConstant)
    (by decide)).trans D.scale_capacity_bound.2.2.2).trans hTS
  have hSecondEntropyBound : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [card_fun, card_prod, card_fin, ZMod.card, cast_pow,
      log_pow, cast_mul, pow_two]
    exact mul_le_mul (D.card_mul_le_scale hk) (D.dim_mul_log_full_modulus_le_z.trans
      (D.entropy_cap_le_T.trans hTS)) (by positivity) hS0.le
  have approx {Γ : Type} {Z : DigitSampleSpace → Γ} (hz : IsDeterminedBy Z (fun o i => X i o))
      {δ : ℝ} (hDelta : 0 < δ) (hd : δ ≤ 1) :=
    scaled_comparison_norm_le w (hX.1.local_of_determined_by hz) hS1 hDelta hd
      ((entropy_le_of_fiber_imp hX.1 hz).trans hSecondEntropyBound)
  set e : ℝ := (S ^ 20)⁻¹ with hApproxToleranceDef
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c1 + 110) := by
    rw [hApproxToleranceDef, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c1 + 110) := pow_le_pow_right₀ hS1 (by omega)
  have hLiftDegreeBound : w.fieldConstant * (S + 1) ≤ S ^ 3 := by
    calc w.fieldConstant * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right data_const_le_T (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have hPowerOrMembershipBound : ∀ m : ℕ, m ≤ c1 + 2 → S ^ m ≤ (D.N * S) ^ (c1 + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  let ρ := ⌈S ^ 10⌉₊
  have hEnlargedRadiusBound : (1 : ℝ) ≤ ρ := (one_le_pow₀ hS1).trans (le_ceil _)
  have hErrorParameterBound : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have hRhoNonneg : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := coe_toNNReal _ (cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, hPowerOrMembershipBound 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := hPowerOrMembershipBound 14 (by omega)
  · refine HasNearbyRationalFiltration.mono w (approx ?_ he0 he1) hrange hLiftDegreeBound le_rfl
    exact fun _ _ h => funext fun i => congrArg (tailDigits _ _) (congrFun h i)
  · refine HasNearbyRationalFiltration.mono w (approx ?_ he0 he1) hrange hLiftDegreeBound le_rfl
    exact fun _ _ h => funext fun i => congrArg (truncatedOuterDigits _ _ _ _) (congrFun h i)
  · have hz : IsDeterminedBy (fun o i => D.auxResidueProbe X i o) (fun o i => X i o) := by
      intro o o' h
      funext i
      simp only [ReplicatedDigitPairingData.auxResidueProbe, ReplicatedDigitPairingData.liftedMiddleDigits,
        ReplicatedDigitPairingData.replicatedOuterDigits, liftBasisVariable,
        show X i o = X i o' from congrFun h i]
    have hA := HasNearbyRationalFiltration.smul w
      (approx hz (div_pos he0 hRhoNonneg) ((div_le_one hRhoNonneg).mpr (he1.trans hEnlargedRadiusBound))) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine HasNearbyRationalFiltration.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [hApproxToleranceDef]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c1 + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left hLiftDegreeBound hRhoNonneg.le
    · exact le_of_eq (by field_simp)

/-- Bounds log (g.β * s0.G) by s0.T from scale-grid compatibility with c1 ≥ 100. -/
theorem log_beta_mul_G_le_T {s0 : DigitApproximationScales} {g : IsScaledIntegral} {c1 : ℕ} (hc1 : 100 ≤ c1) (hr : HasAccurateScaledWindow c1 s0 g) :
    log (g.β * s0.G) ≤ s0.T := by
  have hT := s0.hundred_le_scale
  have hRequiredSideCondition : 0 < s0.G := by linarith [s0.scale_le_size_bound]
  have hb := g.base_scale_pos
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : 1 ≤ s0.T)).trans hr.2.2.2.1
  have h1 := log_le_log (pow_pos (mul_pos hb (by linarith)) c1)
    (hr.2.2.2.2.2.1.trans s0.lambda_le_upperY_sq)
  rw [log_pow, log_pow, log_mul hb.ne' (by linarith)] at h1
  push_cast at h1
  have hc : (100 : ℝ) ≤ c1 := by exact_mod_cast hc1
  have hRepresentationEq := s0.twenty_mul_log_G_div_e_le
  rw [log_div hRequiredSideCondition.ne' s0.entropy_drop_pos.ne'] at hRepresentationEq
  have he1 : s0.e ≤ 1 := le_trans s0.error_le_scale_bound (by rw [div_le_one (by linarith)]; linarith)
  have he : log s0.e ≤ 0 := log_nonpos s0.entropy_drop_pos.le he1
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
  have hV1 : (1 : ℝ) ≤ D.refinedScale.T := by linarith [D.refinedScale.hundred_le_scale]
  have hFieldOne : 1 ≤ w.fieldConstant := by linarith only [w.uniform_field_degree_estimates.hundred]
  have hU1 : 1 ≤ D.sc'.T := by linarith only [D.sc'.hundred_le_scale]
  have hN1 : (1 : ℝ) ≤ D.N := one_le_cast.2 D.replicated_card_bound
  let R1 : ℝ := (D.N * D.R * D.sc'.T) ^ cChain
  have hWitnessRadiusGeOne : 1 ≤ R1 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.one_le_box_radius) hU1)
  let radius : ℝ := max R1 (D.refinedScale.T ^ (c1 + 110))
  let budget := D.N * D.sc.G + R1 + D.g.β * D.refinedScale.T ^ c1
  have hRadius : 1 ≤ radius := le_max_of_le_left hWitnessRadiusGeOne
  have hb := D.g.base_scale_pos
  have hg0 : 0 ≤ D.sc.G := by linarith only [D.sc.hundred_le_scale, D.sc.scale_le_size_bound]
  have hBudgetNonneg : 0 ≤ budget := by positivity
  have hRs : radius ≤ R1 + D.refinedScale.T ^ (c1 + 110) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have hBs : budget ≤ D.N * D.sc.G + R1 + D.g.β * D.refinedScale.T ^ c1 := le_rfl
  have within {x : ℝ} (h : x ≤ D.sc.G) : D.N * x + R1 ≤ budget :=
    (add_le_add_left (mul_le_mul_of_nonneg_left h (cast_nonneg D.N)) _).trans (le_add_of_nonneg_right (by positivity))
  have hDelta : (0 : ℝ) < (D.refinedScale.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hDelta1 : (D.refinedScale.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
  let ρ : ℝ := ⌈D.refinedScale.T ^ 10⌉₊
  have hRhoPos : 0 < ρ := cast_pos.mpr (ceil_pos.mpr (pow_pos (by linarith) _))
  have hLogArgumentGeOne : 0 ≤ log (100 * radius / (D.refinedScale.T ^ 20)⁻¹) := by
    apply log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hV1)
  have hTargetApproxRadiusLeCommon : D.refinedScale.T ^ (c1 + 110) ≤ 22 * radius + 56 := by
    have := le_max_right R1 (D.refinedScale.T ^ (c1 + 110)); linarith
  have supported {x : w.W.M.F} {r b e r' b' : ℝ} (h : w.HasNearbyRationalFiltration x r b e)
      (hr : r ≤ r') (hb : b ≤ b') :
      ∃ y : w.W.M.F, w.IsRat y r' b' ∧ HasFiniteRenamingSupport y ∧ dist y x ≤ e :=
    let ⟨y, hy, hd⟩ := h
    ⟨y, hy.mono hr hb, Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness hy.fin, hd⟩
  have hCost : D.g.β * D.refinedScale.T ^ cG ≤ budget :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 hCompExponent)
      hb.le).trans (le_add_of_nonneg_left (by positivity))
  have hCompensatorRationalApprox := supported hCompensatorNear
    ((pow_le_pow_right₀ hV1 (by omega : cG ≤ c1 + 110)).trans hTargetApproxRadiusLeCommon)
    (show _ ≤ 2 * budget + 2 * B1 + 100 * w.fieldConstant * radius *
      log (100 * radius / (D.refinedScale.T ^ 20)⁻¹) from
      hCost.trans ((by linarith only [hBudgetNonneg, hDigitRemainderBudgetNonneg] :
        budget ≤ 2 * budget + 2 * B1).trans (le_add_of_nonneg_right (by positivity))))
  have hFa := supported hScaledTargetNearbyRational hTargetApproxRadiusLeCommon le_rfl
  simp only [sub_sub] at hFirstDegree hSecondDegree
  have heps := D.box_error_nonneg
  have hBoxErrorNonneg : 0 ≤ (D.refinedScale.T ^ 5)⁻¹ * sqrt (card κ * D.N) := by positivity
  have hLocalX := hX.1
  have hMainAuxIndep := IsLocallyUniform.indep_generated_of_disjoint_supports hJointUniform
  have centered {A : Type} (f : (κ × Fin D.N → modularBasisCoordinates w.D commonModulus) → A) :
      (kernelPartitionFiltration w.W fun o => f (fun i => X i o)).slopeMoment = 0 :=
    (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local (hLocalX.comp f))).1
  obtain ⟨y, hyR, hApproximationIdentity, hyU⟩ := EquivariantRankArrow.gridBoxEstimate w (D.ν X)
    (hyA.mono (le_max_left _ _) (within D.box_bound_a_le_G))
    (hyB.mono (le_max_left _ _) (within D.box_bound_b_le_G))
    hFirstDegree hSecondDegree hFirstDist hSecondDist
    (centered fun x (i : κ × Fin D.N) => tailDigits (componentModulus i.1) (D.v' i.1) (x i))
    (centered fun x (i : κ × Fin D.N) => truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (x i))
    (HasNearbyRationalFiltration.mono w hPhi1 (le_max_right _ _) le_rfl le_rfl)
    (HasNearbyRationalFiltration.mono w hPhi2 (le_max_right _ _) le_rfl le_rfl)
    hRadius hDelta hDelta1
  have hMainApproximationDist := (dist_triangle y (D.combinedBoxSum X) ŷ).trans (add_le_add hApproximationIdentity hBoxDist)
  have hwt := EquivariantRankArrow.local_place_weight_nonneg w.toNumberFieldLocalShuktaData
  have ha2 : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.base_scale_pos.le (by linarith [D.sc.hundred_le_scale])) D.replicated_log_size_le
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := local_family_of_finset_supp _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.toPlaceEmbedding p).centeredFiltrationLift (D.localProbeFiltration X p) := fun p hp =>
    local_family_of_finset_apply_of_mem _ (hsupp ▸ hp)
  have hAuxProbe : ∀ p ∈ D.P₂, D.localProbeFiltration X p = D.a₂.toNNReal • D.auxResidueFiltration X := fun p hp => by
    have hp' : p ∉ D.Ps := disjoint_right.mp D.disjoint_main_aux_lifts hp
    simp only [ReplicatedDigitPairingData.localProbeFiltration, ite_eq_right hp']
  obtain ⟨hF0, hReplicationBoundScaledZ, hShiftPartitionFixedByJoint⟩ := D.aux_filtration_mean_and_symmetries hX
  have hyf : HasFiniteRenamingSupport y := Ext.IsFinitelyGeneratedFiltration.finite_support_of_local_fixedness hyR.fin
  have key := EquivariantRankArrow.local_degree_bound_of_indep w.toNumberFieldLocalShuktaData w.uniform_field_degree_estimates hLocalX hMainAuxIndep.2.1 hMainAuxIndep (D.ν X) D.disjoint_main_aux_lifts hsupp (D.localProbeFiltration X) hn
    (fun p _ => ⟨D.local_probe_replication_bound hX p, D.local_probe_filtration_compatible hX p, D.local_probe_fixed_by_stabilizer hX p⟩) hAuxProbe hF0 hReplicationBoundScaledZ hShiftPartitionFixedByJoint le_rfl hyR hyf hMainApproximationDist
    hCombinedApproxReplicationBound hCombinedApproxCentered hCombinedApproxFixedBySamples hyU hS1 hS2 hCompensatorFixed
    hCompensatorRationalApprox hFa (by linarith) (by positivity) hTargetBudgetNonneg (by positivity) hDelta hDelta1
    (toNNReal_pos.mpr hRhoPos)
  rw [coe_toNNReal _ ha2, coe_toNNReal _ hRhoPos.le] at key
  have h1 := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 := sum_le_sum (s := D.P₂) fun p _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hip (div_le_div_of_nonneg_right hNormPreservation
      (show 0 ≤ 2 * ρ by positivity))) ha2) (hwt p)
  have h3 := D.outer_log_card_sum_le_digit_box_sums hX
  have main α p (hp : p ∈ D.Ps) : D.extendedLocalWeight α p = D.s α p := by simp [extendedLocalWeight, hp]
  have aux α p (hp : p ∈ D.P₂) : D.extendedLocalWeight α p = D.a₂ := by
    simp [extendedLocalWeight, hp, disjoint_right.mp D.disjoint_main_aux_lifts hp]
  simp +contextual only [sum_union D.disjoint_main_aux_lifts, main, aux] at h3
  simp only [mul_add, sum_add_distrib, ← mul_sum] at h1 h2 h3
  have hmain := add_le_add (add_le_add key h3) (add_le_add h1 h2)
  have hG' : log (D.g.β * D.sc'.G) ≤ D.sc'.T := log_beta_mul_G_le_T hc1 D.inner'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hProximityUpperBound := D.local_family_size_le_sum_sqrt_entropy hX
  have hWeightedPointRadiusNonneg := filtration_bound_of_equivariant_arrow (D.ν X)
  unfold R1 at hRs hBs
  have hP2 := D.sum_aux_weights_eq_log_prime_product
  have hdisj := D.disjoint_main_aux_lifts
  have hRhoBound : D.refinedScale.T ^ 10 ≤ ρ := le_ceil _
  obtain ⟨-, -, -, -, hUeq, -, -, -, -, -, hG, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hVeq, -⟩ := D.power_scale_extension
  have hBetaC := D.scale_capacity_bound.1.2.2.2.1
  have hAT := D.scale_capacity_bound.2.2.2
  let N : ℝ := D.N
  let K : ℝ := card κ
  set Q := log D.N₀
  have hNup := D.aux_weight_size_bound
  set U := D.sc'.T
  set T := D.sc.T
  set V := D.refinedScale.T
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
  have hT2 : 2 ≤ T := by linarith only [D.sc.hundred_le_scale]
  have hT1 := one_le_two.trans hT2
  have hT0 := zero_lt_one.trans_le hT1
  have hk4 : 4 ≤ k := by omega
  have hV0 := hVeq.symm ▸ pow_pos hT0 k
  have hU2 : T ^ 2 ≤ U := hUeq.symm ▸ pow_le_pow_right₀ hT1 (by decide)
  have hV2 : 2 * T ^ 2 ≤ V := by
    rw [hVeq]
    refine le_trans ?_ (pow_le_pow_right₀ hT1 (by omega : 3 ≤ k))
    rw [pow_succ' T 2]
    gcongr
  have hT23 := pow_le_pow_right₀ hT1 (by decide : 2 ≤ 3)
  have hQT : Q ≤ T ^ 2 := by
    have small q hq := (D.aux_prime_conditions q hq).2.2.1
    have h : D.Qs.card ≤ ⌊T⌋₊ := by
      simpa using card_le_card_of_injOn (s := D.Qs) Subtype.val
        (t := Icc 1 ⌊T⌋₊)
        (fun q h ↦ mem_Icc.mpr ⟨q.2.pos, Nat.le_floor (small q h)⟩) Subtype.val_injective.injOn
    unfold Q ReplicatedDigitPairingData.N₀
    rw [Nat.cast_prod, log_prod fun q _ ↦ by exact_mod_cast q.2.ne_zero]
    refine (sum_le_card_nsmul _ _ T fun q h ↦
      (log_le_self (cast_nonneg _)).trans (small q h)).trans ?_
    rw [nsmul_eq_mul, pow_two]
    gcongr
    exact (Nat.le_floor_iff hT0.le).1 h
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
    hBoxErrorNonneg (by rw [hVeq]) hWeightedPointRadiusNonneg hProximityUpperBound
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
    have hp : 0 < ρ := (pow_pos hV0 10).trans_le hRhoBound
    have hq : Q ≤ V / 2 := by linarith only [hQT, hV2]
    have hv : V ^ 9 / (2 * ρ) ≤ K * N / V := by
      rw [div_le_div_iff₀ (by positivity) hV0]
      linear_combination hRhoBound + 2 * ρ * hKN + hp.le
    calc
      _ ≤ V / 2 * (a2 * (K * N / V + K * N / V)) := by gcongr
      _ = _ := by field_simp [hV0.ne']; ring
  let C r := 10 ^ 4 * A ^ 2 * ε * r * z
  have hC {x} (hx : 0 ≤ x) : 2 * err x + E x ≤ 2 * (β / U) + β / T ^ 3 + C x := by
    dsimp only [err, E, C]
    nlinarith only [le_self_pow₀ hFieldOne (by decide : 2 ≠ 0),
      mul_nonneg (mul_nonneg D.box_error_nonneg hx) (sqrt_nonneg D.z), sq_nonneg A]
  have hBudget : Q * K * (2 * err a2 + E a2) + β + K * a2 ≤
      K * (C a2 * Q + a2 + 10 * β) := by
    have hd {t : ℝ} (ht : 0 < t) (hq : Q ≤ t) : K * (Q * (β / t)) ≤ K * β := by
      gcongr
      rw [← mul_div_assoc, div_le_iff₀ ht]
      nlinarith only [hq, hb.le]
    linarith only [mul_le_mul_of_nonneg_right (hC ha2) (show 0 ≤ K * Q by positivity),
      le_mul_of_one_le_left hb.le hK, hb.le,
      hd (zero_lt_one.trans_le hU1) (hQT.trans hU2), hd (pow_pos hT0 3) (hQT.trans hT23)]
  have hL : 200 * log (β * V) ≤ (c : ℝ) * log (β * T) := by
    have hck : (200 : ℝ) * k ≤ c := by
      norm_cast
      ring_nf at hc
      omega
    have hk1 : (1 : ℝ) ≤ k := one_le_cast.2 (by omega)
    simp [β, hVeq, log_mul, hb.ne', hT0.ne', log_pow]
    nlinarith only [hck, log_nonneg ((one_le_pow₀ hT1).trans hBetaC), log_nonneg hT1, hk1]
  let logTerm a u α p := a * D.sc.n * log (β * u) * hi α / pr p
  have hLog α p : logTerm 200 V α p ≤ logTerm c T α p := by
    simpa only [logTerm, div_eq_mul_inv, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right hL (show 0 ≤ (D.sc.n : ℝ) * hi α / pr p by positivity)
  have hd {X} (hX : T ^ 2 ≤ X) : β / X ≤ 3 * β / T / 4 := by
    have h : 4 * T ≤ X := by nlinarith only [D.sc.hundred_le_scale, hT0.le, hX]
    have : 0 < X := by linarith only [hT0, h]
    field_simp
    nlinarith only [h, hT0.le, hb.le]
  have hb {r} (hr : 0 ≤ r) : 2 * err r + E r + β / V ≤ 3 * β / T + C r := by
    linarith only [hC hr, hd hU2, hd hT23, hd ((le_mul_of_one_le_left (sq_nonneg T) one_le_two).trans hV2)]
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
    linarith only [hsum, (show β / V ≤ N * (K * (β / V)) by
      nlinarith only [hKN, (show 0 ≤ β / V by positivity)])]
  have hW := sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  simp only [mul_add, sum_add_distrib, ← mul_left_comm N, ← mul_sum] at hW
  simp only [← sum_mul (s := D.P₂), hP2, sum_union hdisj, Fintype.sum_prod_type] at hmain
  refine le_of_mul_le_mul_left ?_ hN0
  simp +zetaDelta only [ReplicatedDigitPairingData.N₀, sum_sub_distrib, sum_const, card_univ, card_fin,
    nsmul_eq_mul, ← mul_sum] at hW hM hRho hBudget hPair hErr hmain ⊢
  simp only [mul_add, sum_add_distrib, ← mul_sum] at hW hM hRho hBudget hPair hErr hmain ⊢
  linarith only [hmain, hM, hErr, hRho, mul_le_mul_of_nonneg_left hBudget hN0.le, hW, hPair]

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
  let depthOne (s : DigitApproximationScales) : DigitApproximationScales :=
    { s with n := 1, one_le_digit_depth := le_rfl, depth_mul_log_endpoint_le := by simpa using s.log_upperY_le_scaleT }
  have hOneLeEnlargedScale : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_scale]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c1 := one_le_pow₀ hOneLeEnlargedScale
  let D : ReplicatedDigitPairingData w (c' + c'' + A + B + 20 * c1 + 2) c1 k κ componentModulus commonModulus :=
    ⟨sc, sc1, g, h1, hWeights, hT, he, hTauBound, hG, hlo,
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
      (ceil_lt_add_one (by linarith)).le⟩
  exact D.prime_weighted_le_of_replicated_bounds hRationalDigitWitnesses hAdjustedScaleData
    (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)

section PrimePowerReductions
variable {L : Type} [Field L] [NumberField L]

/-- An unramified prime ideal of prime norm admits compatible maps to prime power residue rings with kernels equal to its powers. -/
theorem exists_compatible_prime_power_maps {P : Primes} (hp : (P : ℕ) ∈ completelySplitPrimeSet L)
    {𝔓 : Ideal (𝓞 L)} (hover : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) :
    ∃ readIndexedCoordinate : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (readIndexedCoordinate n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((readIndexedCoordinate (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = readIndexedCoordinate n a := by
  have hPp := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  obtain ⟨hN, hG⟩ := abs_norm_eq_and_discr_of_split hp hover
  have := is_maximal_of_mem_primes_over_prime hPp hover
  have := hover.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := abs_norm_eq_pow_inertia_deg hover
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => int_map_prime_power_quotient (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ x)
    have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) x = Ideal.Quotient.mk _ (k : 𝓞 L) := by
      rw [← hk]
      simp
    have h2 := Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp h1))
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using
      map_intCast (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))) k

theorem discr_coprime_of_completely_split {P : Primes} (hP : (P : ℕ) ∈ completelySplitPrimeSet L) : IsDiscriminantCoprimePrime L P := by
  obtain ⟨_, h1⟩ := hP
  unfold arithmeticFrobeniusShare at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

end PrimePowerReductions

open Filter

/-- Short split prime clusters yield a prime weight distribution of controlled mass and compatible reductions on the original local Shukta data. -/
theorem exists_short_window_prime_weights (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : ShuktaAnalyticData L, C ≤ w.fieldConstant → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (Y : ℕ), w'.toNumberFieldLocalShuktaData = w.toNumberFieldLocalShuktaData ∧ w'.fieldConstant = w.fieldConstant ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.HasTripleDivisorWindow ω Y ζ ∧ ω.HasPrimeSupportInClosedInterval Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C0, m0, hC0, hm0, hEventuallyLocal⟩ := ShuktaAnalysis.exists_short_split_prime_cluster L hA
  refine ⟨B, max C0 m0, lt_of_lt_of_le hC0 (le_max_left _ _), fun w hw => ?_⟩
  have hClusterConstantLeDegreeConstant : C0 ≤ w.fieldConstant := (le_max_left _ _).trans hw
  have hModulusLeUniformDegreeConstant : (m0 : ℝ) ≤ w.fieldConstant := (le_max_right _ _).trans hw
  have hPowerEventuallyGeSeven : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [hEventuallyLocal, hPowerEventuallyGeSeven, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hZeta1 hInflatedProfileSq
  obtain ⟨Y, S, 𝔞, H, 𝔓, hLowerInterlacedEnvelopeEq, hClusterStartLePowerUpper, hModLeQ2, hReindexedProfileFormula, hTotalValuationComparison⟩ := hx ζ hZeta1 hInflatedProfileSq
  obtain ⟨-, hBaseIdealNormEqClusterStart, -, hdvd, hEmbeddingScaleFormula, hS⟩ := hReindexedProfileFormula
  have window_error_nonneg : 0 < ζ := lt_of_lt_of_le (rpow_pos_of_pos hx0 _) hZeta1
  have hSevenLeUpperY : (7 : ℝ) ≤ Y := h7.trans hLowerInterlacedEnvelopeEq
  have hYStrict : (0 : ℝ) < Y := by linarith
  let S' : Finset Primes := S.subtype Nat.Prime
  have hs (P : Primes) (hp : P ∈ S') := hS _ (mem_subtype.mp hp)
  let Λ := ∑ P ∈ S', log (P : ℕ)
  have hPrimeWeightMassEqLogSum : Λ = ∑ P ∈ S, log (P : ℝ) :=
    sum_subtype_of_mem (fun p : ℕ => log p) (fun p hp => (hS p hp).1.1)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos window_error_nonneg _) hYStrict
  have hMassPos : 0 < Λ := by
    rw [hPrimeWeightMassEqLogSum]
    exact lt_of_lt_of_le (div_pos hnum hC0) hTotalValuationComparison
  have h7Y : 7 ≤ Y := by exact_mod_cast hSevenLeUpperY
  let ω : PrimeWeightDistribution :=
    ⟨S', fun P => if P ∈ S' then log (P : ℕ) / Λ else 0, Λ, hMassPos,
      fun P hp => h7Y.trans (hs P hp).2.1.le,
      fun P => by split <;> first | exact div_nonneg (log_natCast_nonneg _) hMassPos.le | exact le_rfl,
      fun P hp => ite_eq_right hp, by
        rw [sum_congr rfl (fun P hP => ite_eq_left hP), ← sum_div, div_self hMassPos.ne'],
      fun P hp => (ite_eq_left hp).le⟩
  have coprime P hp := discr_coprime_of_completely_split (hs P hp).1
  choose red ker compat using fun P hp =>
    exists_compatible_prime_power_maps (hs P hp).1 (hs P hp).2.2.2.1
  let w' : ShuktaAnalyticData L :=
    { w with
      CoordinateSubspace := ↑S'
      coordinate_prime_discriminant_coprime := coprime
      ι := fun P hp => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (primeFieldAlgClosure P)).comp (red P hp 1)
      primePowerResidueHom := red
      residue_tower_compatible := compat
      residue_embedding_eq_level_one := fun P hp a => by
        simp only [RingHom.comp_apply, ZMod.castHom_apply]
        exact ZMod.cast_eq_val _ }
  refine ⟨w', ω, Y, rfl, rfl, rfl, hLowerInterlacedEnvelopeEq, hClusterStartLePowerUpper, ?_, ?_, ?_⟩
  · have hd : (card w'.D : ℝ) = (Module.finrank ℚ L : ℝ) := by rw [Module.finrank_eq_card_basis w'.b]
    refine ⟨fun P hP => ⟨(hs P hP).2.1, (hs P hP).2.2.1⟩, fun P hP => hP,
      m0, H, 𝔞, hm0, hModulusLeUniformDegreeConstant, hBaseIdealNormEqClusterStart, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := hEmbeddingScaleFormula φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right hClusterConstantLeDegreeConstant hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right hClusterConstantLeDegreeConstant (rpow_nonneg hYStrict.le _))
    · intro P hP
      have hSplit := hs P hP
      have hz n a : w'.readIndexedCoordinate P n a = 0 ↔ a ∈ 𝔓 (P : ℕ) ^ n := by
        rw [← ker P hP n, RingHom.mem_ker]
        simp only [readIndexedCoordinate, dite_eq_left (show P ∈ w'.CoordinateSubspace from hP)]
        rfl
      obtain ⟨u, hu, hu1, hu2⟩ := hSplit.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, hz, pow_one]
        exact hSplit.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [hz, pow_one]
        exact hu1
      · rw [Ne, hz]
        exact hu2
  · intro P hP
    have hSplit := hs P hP
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast hSplit.2.1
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

set_option maxHeartbeats 800000 in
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
  have hMassExponentLeWindowSlack : massExponent ≤ slackExponent := by rw [massExponent_eq, hWindowSlackExponentDef]; exact Nat.mul_le_mul_left _ (by omega)
  have hWidthExponentLeWindowSlack : widthDimensionExponent ≤ slackExponent := by rw [hz3, hWindowSlackExponentDef]; exact Nat.mul_le_mul_left _ (by omega)
  let windowLowerExponent := (secondWeightBound + scaleErrorExponent) * 20 + slackExponent + 1
  have hA1 : 1 ≤ scaleErrorExponent := by omega
  obtain ⟨windowGrowthExponent, C, hGrowthOrNonneg, hShortPrimeSupport⟩ :=
    exists_short_window_prime_weights L (A := (windowLowerExponent : ℝ)) (by exact_mod_cast (by omega : 0 < windowLowerExponent))
  obtain ⟨w, hStepCostLeWidth⟩ := hW C
  let growthCeil := ⌈windowGrowthExponent⌉₊
  obtain ⟨Z₀, choosePrimes⟩ := exists_coprime_prime_prod_quad_window L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  let scaleExponent := (4 * B + 5) * fieldDegreeNat + 2 * B + c + c' + 8
  let p1 := scaleExponent * (gridPrecisionExponent + 1)
  let p2 := scaleExponent * (growthCeil + 1 + W)
  let yMod := p1 + p2 + scaleExponent + 4 * B + 2 * hLimitPreservesCompatibility + 20
  refine ⟨yMod, ?_⟩
  have hAmplificationScaleTendsto : Tendsto (fun m : ℕ => (m : ℝ) ^ scaleExponent) atTop atTop :=
    (tendsto_pow_atTop (by omega : scaleExponent ≠ 0)).comp tendsto_natCast_atTop_atTop
  have grows : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hAmplificationScaleTendsto.eventually (hShortPrimeSupport w hStepCostLeWidth),
    eventually_log_mul_pow_le_nat (yMod : ℝ) c, eventually_ge_atTop (200 + 8 * c + c' + fieldDegreeNat + 8 * w.m0),
    grows.eventually_ge_atTop (w.fieldConstant ^ 10), grows.eventually_ge_atTop C,
    grows.eventually_ge_atTop Z₀, grows.eventually_ge_atTop (exp w.fieldConstant)]
    with m hxm hlc hmN hFieldPow hClt hAuxPrimeThresholdLeAmplification hExpDegreeConstantLeAmplification
  intro q0 hsplit hReferencePrimePowerLower hReferencePrimePowerUpper
  have hHundredScaleCondition : (200 : ℝ) ≤ m := by norm_cast; omega
  have hEightDegreeLeAmplification : 8 * (c : ℝ) ≤ m := by norm_cast; omega
  have hdm : (fieldDegreeNat : ℝ) ≤ m := by norm_cast; omega
  have hEightBaseModulusLeAmplification : 8 * (w.m0 : ℝ) ≤ m := by norm_cast; omega
  have hu1 : (1 : ℝ) ≤ m := by norm_cast; omega
  have hu0 := zero_lt_one.trans_le hu1
  have hLowerPos := pow_pos hu0
  have hBaseOrPowerBound (i j : ℕ) (h : i ≤ j) := pow_le_pow_right₀ hu1 h
  have hLogOne : 1 ≤ log m := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith only [exp_one_lt_d9, hHundredScaleCondition])
  have hm4 : (4 : ℝ) ≤ m := by linarith only [hHundredScaleCondition]
  set T := (m : ℝ) ^ scaleExponent with hT
  have hTOne : 1 ≤ T := one_le_pow₀ hu1
  have hTpos := zero_lt_one.trans_le hTOne
  have hProfileLeT (i j : ℕ) (h : i ≤ j) := pow_le_pow_right₀ hTOne h
  have hTimeScalePos := pow_pos hTpos
  have hTimeScaleRelation (n : ℕ) (h : n ≤ scaleExponent) : (m : ℝ) ^ n ≤ T := pow_le_pow_right₀ hu1 h
  have hAmplificationLeBaseScale : (m : ℝ) ≤ T := le_self_pow₀ hu1 (by omega)
  have hScaleGeTwoHundred := hHundredScaleCondition.trans hAmplificationLeBaseScale
  have hAmplificationCubeLeScale := hTimeScaleRelation 3 (by omega)
  have hAmplificationFourthLeScale := hTimeScaleRelation 4 (by omega)
  have hqPos : (0 : ℝ) < q0 := by exact_mod_cast q0.2.pos
  have hReferencePrimeCastGeOne : (1 : ℝ) ≤ q0 := by exact_mod_cast q0.2.one_lt.le
  have hScaledIntegral : (q0 : ℝ) ≤ T := hReferencePrimePowerUpper.trans (hTimeScaleRelation _ (by omega))
  have hReferencePrimeGeGrowthPower := (hBaseOrPowerBound (c + c' + 4) _ (by omega)).trans hReferencePrimePowerLower
  have hLogModulusNonneg : 0 ≤ log q0 := log_nonneg hReferencePrimeCastGeOne
  have hLogModulusUpper : log q0 ≤ ((2 * B : ℕ) : ℝ) * log m := by
    have := log_le_log hqPos hReferencePrimePowerUpper; rwa [log_pow] at this
  have hScaledPowerDominated : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    refine le_trans ?_ (hTimeScaleRelation (c' + 2) (by omega))
    rw [pow_succ' _ (c' + 1)]
    gcongr
    linarith only [hHundredScaleCondition]
  obtain ⟨η, Lp, K, hEtaPos, hMeshLeOneFiftieth, hMeshLeInvParameterPow, hMeshLeInvParameter, hInvScaleLeEta, hNearPrimeExpLower, hNearPrimeExpUpper, hCoordinateRealization, hLogPrimeLeMeshIndexAdd, hMainPowerLeNearPrimeExp, hNearPrimeExpGeTwo, hKL, htop, hGridEndExpUpper,
    hGridLengthUpper⟩ := exists_scaled_exp_window_near_prime c c' hHundredScaleCondition hScaledPowerDominated hReferencePrimeGeGrowthPower
  have hExpPos : 0 < exp (Lp * η) := exp_pos _
  have hExpLePrime : exp (Lp * η) ≤ q0 :=
    hCoordinateRealization.trans (mul_le_of_le_one_right hqPos.le (sub_le_self _ (one_div_pos.2 hTpos).le))
  have hExpFactorLeScale : exp (Lp * η) ≤ T := hExpLePrime.trans hScaledIntegral
  have hExpUpper : exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [hExpLePrime, hReferencePrimePowerUpper, hLowerPos (2 * B)]
  obtain ⟨hExpGridEndpointLeScale, hScaleProductEstimate⟩ := exp_endpoint_and_index_le_scale (E := exp (K * η)) (K := (K : ℝ)) hHundredScaleCondition hqPos hReferencePrimePowerUpper
    (hTimeScaleRelation _ (by omega)) (hTimeScaleRelation _ (by omega)) hGridEndExpUpper hGridLengthUpper
  set ℓ := (yMod : ℝ) * log m with hEll
  have hLogAmplificationMulLeBudget : ∀ N : ℕ, N ≤ yMod → (N : ℝ) * log m ≤ ℓ := fun N h => by
    rw [hEll]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [hLogOne])
  have hNatBudgetLeLogBudget : ∀ N : ℕ, N ≤ yMod → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (cast_nonneg N) hLogOne).trans (hLogAmplificationMulLeBudget N h)
  have hLogTwoLeMajorant : 2 ≤ ℓ := by simpa using hNatBudgetLeLogBudget 2 (by omega)
  have hLogMajorantGeOne := one_le_two.trans hLogTwoLeMajorant
  have hBasePos := zero_le_one.trans hLogMajorantGeOne
  have hLogBudgetLeAmplification := (le_self_pow₀ hLogMajorantGeOne (by omega : c ≠ 0)).trans hlc
  have hLogBudgetGeModulusMargin : (2 * hLimitPreservesCompatibility + 11 : ℝ) ≤ ℓ := by
    simpa using hNatBudgetLeLogBudget (2 * hLimitPreservesCompatibility + 11) (by omega)
  have hLogAmplificationLeBudget : log m ≤ ℓ := by simpa using hLogAmplificationMulLeBudget 1 (by omega)
  have hLogReferencePrimeLeBudget : log q0 ≤ ℓ := hLogModulusUpper.trans (hLogAmplificationMulLeBudget _ (by omega))
  have hLogScalePowerLeBudget : ∀ j : ℕ, scaleExponent * j ≤ yMod → log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, log_pow]; exact hLogAmplificationMulLeBudget _ hj
  have hLogScaleLeTime : log T ≤ ℓ := by simpa using hLogScalePowerLeBudget 1 (by omega)
  have hLogScaleControl : log (T ^ gridPrecisionExponent * T) ≤ ℓ := by rw [← pow_succ]; exact hLogScalePowerLeBudget _ (by omega)
  have hLogBudgetCostLeCube : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := mul_sq_le_cube_of_le hBasePos hLogBudgetLeAmplification
  set ζ := (T ^ windowWidthExponent)⁻¹ with hZeta
  have hZeta1 : ζ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hTOne)
  have hRelativeWidthGeLowerPower : T ^ (-((windowLowerExponent : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hZeta, ← degree_eq]; exact neg_div_pow_le_inv_pow_of_mul_le hTOne degree_pos (by omega)
  obtain ⟨w', ω, primeWindowStart, hUpdatedWitnessLocalDataEq, hUpdatedDegreeConstantEq, hUpdatedBaseModulusEq, hWindowLower, hWindowStartLeScalePower, hShortWindowWitnessCompatibility, hPrimeSupportWindow, hMass⟩ := hxm ζ hRelativeWidthGeLowerPower hZeta1
  rw [rpow_natCast] at hWindowLower
  rw [← degree_eq] at hMass
  have hYW : T ^ W ≤ (primeWindowStart : ℝ) := (hProfileLeT W windowLowerExponent (by omega)).trans hWindowLower
  have hWindowScalePowerGeOne : 1 ≤ T ^ W := one_le_pow₀ hTOne
  have hPrimeWindowStartGeOne : (1 : ℝ) ≤ primeWindowStart := hWindowScalePowerGeOne.trans hYW
  obtain ⟨hDoubledScaledWindowPos, hDoubledScaledWindowLePower, hDoubledWindowLeScaledWindow⟩ := twice_window_mul_pow_bounds (W := W) (EncodedSlotCoordinate := growthCeil) (by linarith only [hScaleGeTwoHundred]) hPrimeWindowStartGeOne hWindowStartLeScalePower
    (le_ceil windowGrowthExponent)
  have hTwiceWindowStartGeOne := one_le_mul_of_one_le_of_one_le one_le_two hPrimeWindowStartGeOne
  have hLogWindowTimesPowerLe : log (2 * (primeWindowStart : ℝ) * T ^ W) ≤ ℓ :=
    (log_le_log hDoubledScaledWindowPos hDoubledScaledWindowLePower).trans (hLogScalePowerLeBudget _ (by omega))
  have hLogYUpper : log (2 * (primeWindowStart : ℝ)) ≤ ℓ :=
    (log_le_log (by linarith only [hTwiceWindowStartGeOne]) hDoubledWindowLeScaledWindow).trans hLogWindowTimesPowerLe
  have hRequiredScalePowerLeMass : T ^ ((secondWeightBound + scaleErrorExponent) * 20) ≤ ω.Λ := by
    rw [hZeta, inv_pow, ← pow_mul, ← massExponent_eq] at hMass
    exact target_mass_le_norm_sq_placed_add hTOne hGrowthOrNonneg (hClt.trans hAmplificationLeBaseScale) (by omega) hWindowLower hMass
  have hPrimePowerLogBound : ((2 * m : ℕ) : ℝ) * log (2 * (primeWindowStart : ℝ)) ≤ T := by
    push_cast; exact two_mul_param_le_scale_of_cube_le (by linarith only [hHundredScaleCondition]) (hLogYUpper.trans hLogBudgetLeAmplification) hAmplificationCubeLeScale
  have hWindowPowerLeBudgetPower : T ^ W ≤ T ^ secondWeightBound := hProfileLeT _ _ (by omega)
  have hWindowPowerLePrimeMass : T ^ W ≤ ω.Λ := (hProfileLeT _ _ (by omega)).trans hRequiredScalePowerLeMass
  have hAnalyticConstantLeT : w'.fieldConstant ^ 10 ≤ T := by rw [hUpdatedDegreeConstantEq]; exact hFieldPow.trans hAmplificationLeBaseScale
  rw [hZeta] at hShortWindowWitnessCompatibility
  obtain ⟨sc, sc1, g, hScalePrimeWeightsEq, hScaleDimensionEq, hBaseScaleEq, hInitialScaleErrorBound, hScaleGridToleranceEq, hSizeEq, hScaleWindowStartEq, hScaleWindowEndEq, hProjectiveWeightsEqOuter, hProjectiveDepthEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower,
    hProjectiveFloorEqOuter, hProjectiveModulusBaseEqOuter, hBetaEq, hEtaEq, hGridLengthEq, hEnlargedScaleCompatible, hScaleIntegralRegime⟩ := AmplificationScaleConstruction.exists_paired_scales_and_grid (gridPrecisionExponent := gridPrecisionExponent) (secondWeightBound := secondWeightBound) (W := W) (windowWidthExponent := windowWidthExponent) w' ω hScaleGeTwoHundred hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) hPrimeSupportWindow hPrimePowerLogBound
    (by linarith only [hLogYUpper, hLogBudgetLeAmplification, hAmplificationLeBaseScale]) hRequiredScalePowerLeMass hEtaPos hMeshLeOneFiftieth hScaleProductEstimate hExpGridEndpointLeScale hYW hWindowPowerLePrimeMass hShortWindowWitnessCompatibility hAnalyticConstantLeT
  have power {i j : ℕ} (hi : i ≤ scaleErrorExponent) (hj : j ≤ c' + hLimitPreservesCompatibility + cH) :
      (T ^ gridPrecisionExponent * T ^ i) ^ j ≤ T ^ W := by
    rw [← pow_add, ← pow_mul]
    exact hProfileLeT _ _ (Nat.mul_le_mul (Nat.add_le_add_left hi _) hj)
  have hP1 := power hA1 (by omega : c' ≤ _)
  have hP2 := power hA1 (by omega : hLimitPreservesCompatibility ≤ _)
  rw [pow_one] at hP1 hP2
  have hGrowthComparison := power le_rfl (by omega : cH ≤ _)
  have hScaleLeErrorExponentPower : T ≤ T ^ scaleErrorExponent := le_self_pow₀ hTOne (by omega)
  have hEnlargedScalePowLeGridBase : (T ^ scaleErrorExponent) ^ cH ≤ T ^ gridPrecisionExponent := by rw [← pow_mul]; exact hProfileLeT _ _ (by omega)
  have hEnlargedScaleGridCompatibility : w'.HasScaledFieldWindow cH sc g (T ^ scaleErrorExponent) :=
    hEnlargedScaleCompatible cH (T ^ scaleErrorExponent) hScaleLeErrorExponentPower hEnlargedScalePowLeGridBase hGrowthComparison
      (by rw [← pow_mul T scaleErrorExponent]; exact inv_anti₀ (hTimeScalePos _) (hProfileLeT _ _ (by omega)))
  set Z := ((q0 : ℝ) * (m : ℝ) ^ 2) ^ 2 with hZeq
  obtain ⟨hAmplificationFourthLeAuxWindow, hAuxWindowLeAmplificationPow⟩ := prime_scaled_fourth_pow_bounds hm4 hReferencePrimeCastGeOne hReferencePrimePowerUpper
  rw [← hZeq] at hAmplificationFourthLeAuxWindow hAuxWindowLeAmplificationPow
  have hmZ := (le_self_pow₀ hu1 (by decide)).trans hAmplificationFourthLeAuxWindow
  set X := (2 * (primeWindowStart : ℝ) * T ^ W) ^ (2 * m + 2) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hTwiceWindowStartGeOne hWindowScalePowerGeOne)
  have hAmplifiedTargetLogLe : log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left hLogWindowTimesPowerLe (by positivity)
  have hLogTargetLeAuxWindow : log X ≤ Z := linear_log_budget_le_window hm4 hLogBudgetLeAmplification hAmplifiedTargetLogLe hAmplificationFourthLeAuxWindow
  obtain ⟨Qs, hQs, hBaseNonnegative, hNX⟩ := choosePrimes Z X (hAuxPrimeThresholdLeAmplification.trans hmZ) hX1 hLogTargetLeAuxWindow
  set N0 := ∏ Q ∈ Qs, (Q : ℕ) with hN0
  have hAuxPrimeProductPos : 0 < N0 := prod_pos fun Q _ => Q.2.pos
  have hAuxModulusCastPos : (0 : ℝ) < N0 := by exact_mod_cast hAuxPrimeProductPos
  obtain ⟨hPrimeProductDominatesScaledWindow, hPrimeProductDominatesFullWindow, hProductLower, hExpLeProduct⟩ :=
    product_budget_bounds_of_large_target (N := (N0 : ℝ)) hTOne hPrimeWindowStartGeOne (by rw [← hX]; exact hBaseNonnegative)
  have hExpLogBudgetLeAuxModulus : exp (ℓ ^ c) ≤ N0 := hExpLeProduct _ hlc
  have hcard : (card w'.D : ℝ) = fieldDegreeNat := by exact_mod_cast w'.card_basis_index_eq_finrank.trans degree_eq.symm
  have hBasisCardCastGeOne : (1 : ℝ) ≤ card w'.D := one_le_cast.mpr w'.card_basis_index_pos
  have hBaseModulusCastGeOne : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.uniform_field_degree_estimates.clearing_integer_pos
  have hLogEightBaseModulusLeBudget : log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (log_le_log (by linarith only [hBaseModulusCastGeOne]) (by rw [hUpdatedBaseModulusEq]; exact hEightBaseModulusLeAmplification)).trans hLogAmplificationLeBudget
  obtain ⟨e, v1, componentModulus, hv1, hShiftDataOrModulusBound, hComponentModulusPos, hDyadicFactorLower, hDyadicExponentMonotone, hLogDyadicFactorBound, hAuxModulusLeComponentModulus, hComponentModulusCastFactor⟩ :=
    exists_dyadic_modulus_schedule (a := hLimitPreservesCompatibility) hBasisCardCastGeOne hTOne hReferencePrimeCastGeOne w'.uniform_field_degree_estimates.clearing_integer_pos hAuxPrimeProductPos hLogEightBaseModulusLeBudget hLogScaleLeTime
  let commonModulus := componentModulus (2 * m)
  have hAuxPrimeProductLeCommonModulus : (N0 : ℝ) ≤ commonModulus := hAuxModulusLeComponentModulus _
  have hCommonModulusGeOne : (1 : ℝ) ≤ commonModulus :=
    (one_le_cast.2 hAuxPrimeProductPos).trans hAuxPrimeProductLeCommonModulus
  have hCommonModulusLogBound : log commonModulus ≤ m * ℓ ^ 2 := by
    have hComponentIdentity : (0 : ℝ) < v1 := by rw [hv1]; exact_mod_cast ceil_pos.2 (hTimeScalePos _)
    have hQuadErrNonneg : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v1 := by positivity
    have h3 := hLogDyadicFactorBound (2 * m)
    push_cast at h3
    unfold commonModulus
    rw [hComponentModulusCastFactor]
    exact log_modulus_product_le_of_window hAuxModulusCastPos hQuadErrNonneg (by linarith only [hAmplificationFourthLeAuxWindow, hLowerPos 4]) hX1 hBasisCardCastGeOne hNX hAuxWindowLeAmplificationPow
      (by rw [log_pow]; exact hLogAmplificationMulLeBudget _ (by omega)) hAmplifiedTargetLogLe hLogModulusNonneg hLogReferencePrimeLeBudget hu1 h3 hLogBudgetGeModulusMargin
  have hLogModulusFactorNonneg : 0 ≤ log commonModulus := log_nonneg hCommonModulusGeOne
  have hLogCommonModulusLeScale : log commonModulus ≤ T := (hCommonModulusLogBound.trans hLogBudgetCostLeCube).trans hAmplificationCubeLeScale
  have hDimScaledLogBound : (card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    exact (mul_le_mul hdm hLogBudgetCostLeCube (by positivity) hu0.le).trans
      (by rwa [← pow_succ'])
  have hAuxWindowPowerLeBaseScale : (4 * ((q0 : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ card w'.D ≤ T := by
    rw [← hZeq, w'.card_basis_index_eq_finrank, ← degree_eq]
    refine (pow_le_pow_left₀ (by positivity) hAuxWindowLeAmplificationPow _).trans ?_
    rw [← pow_mul]
    exact hTimeScaleRelation _ (by omega)
  have hAuxWindowStartGeCutoff : 32 * (c : ℝ) * m ≤ ((q0 : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← hZeq]
    have := mul_le_mul_of_nonneg_right hEightDegreeLeAmplification hu0.le
    linarith only [this, four_mul_self_le_fourth_pow hm4, hAmplificationFourthLeAuxWindow]
  have hFieldConstBound : w.fieldConstant ≤ ℓ :=
    (log_exp _).symm.trans_le ((log_le_log (exp_pos _) hExpDegreeConstantLeAmplification).trans hLogAmplificationLeBudget)
  have hBetaTimeProductSign (j : ℕ) : 0 ≤ (T ^ gridPrecisionExponent * T) ^ j := by positivity
  have hEnlargedGridPowerNonneg : 0 ≤ (T ^ gridPrecisionExponent * T ^ scaleErrorExponent) ^ cH := by positivity
  refine ⟨w', ⟨
      sc, sc1, g, Lp, ℓ, T ^ scaleErrorExponent, Qs, N0, e,
      v1, componentModulus, commonModulus,
      hScaleDimensionEq, hProjectiveDepthEqOuter, hProjectiveWeightsEqOuter.trans hScalePrimeWeightsEq.symm, hInvTBound.trans hBaseScaleEq.symm,
      hProjectiveErrorFormula.trans hInitialScaleErrorBound.symm, hProjectiveToleranceEqInner.trans hScaleGridToleranceEq.symm, hProjectiveCapacityLower.trans hSizeEq.symm,
      hProjectiveFloorEqOuter.trans hScaleWindowStartEq.symm, hProjectiveModulusBaseEqOuter.trans hScaleWindowEndEq.symm,
      hN0, hShiftDataOrModulusBound, rfl, hComponentModulusPos, by rwa [hBaseScaleEq],
      fun n _ => by rw [hBaseScaleEq]; exact hDyadicFactorLower n, fun n hn => hDyadicExponentMonotone hn,
      fun n _ => hLogDyadicFactorBound n, by omega, hLogTwoLeMajorant,
      by rw [hScaleWindowEndEq, hScaleWindowStartEq]; linarith only [hPrimeWindowStartGeOne], hScaleIntegralRegime c' (by omega) hP1,
      by rwa [hUpdatedDegreeConstantEq], by rwa [hScaleWindowEndEq], hLogBudgetLeAmplification, hlc,
      by rwa [hEtaEq], by rwa [hEtaEq],
      by
        rw [hBetaEq, hEtaEq, hGridLengthEq]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ gridPrecisionExponent * exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ gridPrecisionExponent * (4 * (m : ℝ) ^ (c + 2) * exp (Lp * η)) := by ring
          _ ≤ T ^ gridPrecisionExponent * exp (K * η) := mul_le_mul_of_nonneg_left htop (hTimeScalePos gridPrecisionExponent).le,
      by rw [hBaseScaleEq]; exact hTimeScaleRelation c' (by omega),
      by rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq]; exact (hPrimeProductDominatesFullWindow _ (hBetaTimeProductSign c') hP1).trans hAuxPrimeProductLeCommonModulus, hCommonModulusLogBound,
      fun n _ => by
        rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq]
        exact ⟨(hProductLower _ (hBetaTimeProductSign c') hP1).trans (hAuxModulusLeComponentModulus n), hExpLogBudgetLeAuxModulus.trans (hAuxModulusLeComponentModulus n)⟩,
      hScaleIntegralRegime hLimitPreservesCompatibility (by omega) hP2, by rwa [hBaseScaleEq, hEtaEq], hsplit,
      by rwa [hBaseScaleEq], by rwa [hGridLengthEq], by rwa [hEtaEq, hBaseScaleEq],
      by rw [hEtaEq]; exact ⟨hNearPrimeExpLower, hNearPrimeExpUpper⟩, fun Q hQ => (hQs Q hQ).1,
      fun Q hQ => (hQs Q hQ).2,
      by rwa [hBaseScaleEq],
      by
        rw [hScaleWindowEndEq, hBetaEq, hBaseScaleEq, pow_mul (T ^ gridPrecisionExponent * T) hLimitPreservesCompatibility]
        exact hPrimeProductDominatesScaledWindow _ (pow_nonneg (hBetaTimeProductSign hLimitPreservesCompatibility) _) (pow_le_pow_left₀ (hBetaTimeProductSign hLimitPreservesCompatibility) hP2 _),
      by rwa [hBaseScaleEq],
      by
        rw [hBetaEq]; exact (pow_le_pow_left₀ hu0.le hAmplificationLeBaseScale _).trans (hProfileLeT _ _ (by omega)),
      by
        rw [hBetaEq, hEtaEq, hSizeEq]
        exact (amplified_grid_cost_le_scale_pow hu0.le hAmplificationLeBaseScale (by linarith only [hScaleGeTwoHundred]) hExpPos.le hExpFactorLeScale hLogModulusFactorNonneg hLogCommonModulusLeScale hBasePos
          (hlc.trans hAmplificationLeBaseScale)).trans (hProfileLeT _ secondWeightBound (by omega)),
      by
        rw [hBetaEq, hEtaEq, hBaseScaleEq]
        exact depth_cost_le_beta_mul_scale (a := 2 * B) (by linarith only [hEightDegreeLeAmplification, cast_nonneg (α := ℝ) c]) hu0 (hTimeScalePos gridPrecisionExponent).le hExpPos.le hExpUpper (hTimeScaleRelation _ (by omega)),
      by
        rw [hBetaEq, hEtaEq, hBaseScaleEq]
        exact two_mul_le_scaled_div hm4 (hTimeScalePos gridPrecisionExponent).le hExpPos.le hExpUpper (hTimeScaleRelation _ (by omega)),
      by rwa [hBaseScaleEq], by rw [hInitialScaleErrorBound], hEnlargedScaleGridCompatibility,
      by rw [hBetaEq, hSizeEq]; exact hGrowthComparison.trans hWindowPowerLeBudgetPower,
      by rw [hScaleGridToleranceEq]; exact inv_anti₀ (pow_pos (hTimeScalePos scaleErrorExponent) cH) hEnlargedScalePowLeGridBase, by rw [hBetaEq, hScaleGridToleranceEq],
      by rw [hScaleWindowEndEq, hBetaEq]; exact (hPrimeProductDominatesFullWindow _ hEnlargedGridPowerNonneg hGrowthComparison).trans hAuxPrimeProductLeCommonModulus,
      fun n _ => by rw [hScaleWindowEndEq, hBetaEq]; exact (hProductLower _ hEnlargedGridPowerNonneg hGrowthComparison).trans (hAuxModulusLeComponentModulus n),
      by rwa [hEtaEq], by rwa [hEtaEq],
      by rwa [hBaseScaleEq], by rwa [hBetaEq, hBaseScaleEq],
      by rwa [hEtaEq],
      hAuxWindowStartGeCutoff⟩, hEll.le⟩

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
  have e1 : ((Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc, mem_Iic]
    tauto
  rw [e1]
  have hScaledPairingBound := ShuktaAnalysis.sum_small_prime_kernel_le (κ := κ)
    (fun y hy => ⟨integrated_quartic_nonneg hy.le, integrated_quartic_le_four_add_log hy⟩) hc hm
  have hsub : ((Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioo, mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  refine add_le_add le_rfl (le_trans ?_ hScaledPairingBound)
  have hK (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) : 0 ≤ κ (x / p) / x :=
    div_nonneg (integrated_quartic_nonneg (div_nonneg hx hp)) hx
  refine le_trans (sum_le_sum fun p _ => ?_) (sum_le_sum_of_subset_of_nonneg hsub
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
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := card_residue_homs_eq_finrank (L := L) (q : ℕ) hTermBitBound
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, hTermBitBound⟩, rfl⟩

/-- Grouping weighted lifted filtrations by rational prime gives a sum weighted by arithmetic Frobenius shares and prime logarithms. -/
theorem sum_lifted_prime_weights_eq_share (w : ShuktaAnalyticData L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusLifts σ S, w.normalizedPrimeLogWeight p * f p.1.P = ∑ P ∈ S, arithmeticFrobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← sum_log_weights_frobenius_lifts σ S f]
  refine sum_congr rfl fun p _ => ?_
  simp only [Ext.normalizedPrimeLogWeight, w.card_basis_index_eq_finrank]

theorem sixteen_mul_top_le_prime_mul_height {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 := zero_lt_one.trans_le hc1
  have hM := pos_of_mul_pos_right (ha0.trans_eq hmM.symm : 0 < m * M) hm0.le
  have h := mul_le_mul hQ hhi (div_nonneg hM.le hc0.le) (le_trans (by positivity) hQ)
  rw [show 32 * c * m * (M / c) = 32 * a by rw [← hmM]; field_simp] at h
  linarith [mul_le_mul_of_nonneg_right hr ha0.le]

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
  have hm := P.two_le_log_budget.trans P.log_budget_le_amplification
  have hm1 := one_le_two.trans hm
  have hm0 := zero_lt_one.trans_le hm1
  have hq : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have hq0 := zero_lt_one.trans_le hq
  have hT := P.sc.hundred_le_scale
  have hℓ := P.two_le_log_budget
  let Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  have hqm := le_mul_of_one_le_right hq0.le (one_le_pow₀ (n := 2) hm1)
  have hqZ : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (hq.trans hqm) (by decide))
  have hZ := hq.trans hqZ
  have h4Z : 4 * Z ≤ P.sc.T := (le_self_pow₀ (by linarith only [hZ]) w.card_basis_index_pos.ne').trans P.aux_window_power_le_scale
  have hZT : Z ≤ P.sc.T := by linarith only [h4Z, hZ]
  have hlog := (log_le_log (zero_lt_one.trans_le hZ) hZT).trans P.split_reference_scale_bound
  have hv : exp (P.Lp * P.g.η) ≤ q₀ :=
    P.exp_width_le_prime_mul_gap.trans (mul_le_of_le_one_right hq0.le (sub_le_self _ (by positivity)))
  have hlq := (log_le_log hq0 P.base_prime_le_T).trans P.split_reference_scale_bound
  have hl := (log_le_log (exp_pos _) hv).trans hlq
  rw [log_exp] at hl
  have hK := mul_le_mul_of_nonneg_right
    (show (P.g.K : ℝ) ≤ 2 * P.Lp by exact_mod_cast P.constraint_height_mono) P.g.log_step_pos.le
  have he : exp (P.g.K * P.g.η) ≤ exp (P.Lp * P.g.η) * exp (P.Lp * P.g.η) := by
    rw [← exp_add, exp_le_exp]
    linarith only [hK]
  have hm4 : (m : ℝ) ^ 4 ≤ Z := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hq) _
  have hlm := (log_le_log (by positivity) hm4).trans hlog
  rw [log_pow, Nat.cast_ofNat] at hlm
  have hc0 : 1 ≤ P.commonModulus := by rw [P.full_modulus_eq_component_mul_tail]; exact P.component_modulus_pos _
  have hn : 0 < P.N₀ := by rw [P.aux_modulus_eq_prime_prod]; exact prod_pos fun Q _ => Q.2.pos
  have hn' : P.N₀ ≤ P.commonModulus := Nat.le_of_dvd hc0 (by
    rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  refine ⟨hZ, h4Z, hZT, hlog, hqZ, hv, hl, he, he.trans (le_trans ?_ hZT), hlm,
    (le_self_pow₀ hm1 (by decide)).trans (hm4.trans hZT), ?_, hc0,
    (mul_le_mul_of_nonneg_left P.log_common_modulus_le (by positivity)).trans P.basis_card_mul_log_budget_le_scale,
    hn, hn', (log_le_log (cast_pos.mpr hn) (cast_le.mpr hn')).trans P.log_common_modulus_le,
    ?_, by linarith only [hK, hl], ?_, by linarith only [hlq, hℓ],
    by linarith only [w.uniform_field_degree_estimates.hundred], ?_⟩
  · unfold Z
    rw [sq ((q₀ : ℝ) * _)]
    exact mul_self_le_mul_self (by positivity) (hv.trans hqm)
  · intro n hn
    rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization, P.component_modulus_factorization]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (P.dyadic_exponent_le_terminal n hn)))
  · exact (mul_le_mul_of_nonneg_right P.mesh_le_inv_amplification hm0.le).trans_eq (inv_mul_cancel₀ hm0.ne')
  · have h := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing.trans P.field_constant_le_scale
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  · apply div_le_div_of_nonneg_right _ hm0.le
    have h : 16 * 4 * (4 + 2 * log m) ≤ 200 * P.ℓ := by linarith only [hlm, hℓ]
    linarith only [mul_le_mul_of_nonneg_left h (cast_nonneg c)]

/-- The common modulus is a dyadic multiple of every component modulus, whose logarithm has explicit lower and upper bounds. -/
theorem component_modulus_dyadic_and_log_bounds {w : ShuktaAnalyticData L} {c c' hLimitPreservesCompatibility cH m : ℕ} {q₀ : Nat.Primes} (P : PrimeAmplificationParameters w c c' hLimitPreservesCompatibility cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.commonModulus = P.componentModulus n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.componentModulus n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (hLimitPreservesCompatibility : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.componentModulus n : ℝ) ∧ Real.log (P.componentModulus n : ℝ) ≤ Real.log (P.commonModulus : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hComponentModuliLeCommon, -, -, hAuxPrimeModulusPos, -⟩ := amplification_window_and_modulus_bounds P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨log_nonneg (by exact_mod_cast P.component_modulus_pos n),
    log_le_log (by exact_mod_cast P.component_modulus_pos n) (by exact_mod_cast hComponentModuliLeCommon n hn)⟩⟩
  · rw [P.full_modulus_eq_component_mul_tail, P.component_modulus_factorization, P.component_modulus_factorization]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.dyadic_exponent_le_terminal _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have h : (P.componentModulus n : ℝ) ≠ 0 := by exact_mod_cast (P.component_modulus_pos n).ne'
    rw [P.component_modulus_factorization] at h ⊢
    push_cast at h ⊢
    rw [mul_comm (w.m0 : ℝ), mul_assoc, mul_assoc] at h ⊢
    rw [log_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2, ← mul_assoc (w.m0 : ℝ)]
    linarith only [P.log_dyadic_modulus_factor_bound n hn]

end ChebotarevSmoothingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
