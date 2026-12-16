module

public import Amplification.Frobenius.ResiduePatching
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Lifts.CenteredComparisons
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.WeightedProfileSums
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import NumberFieldTransfer.Sampling.RandomizedRadixLifts
public import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Galois.ShearPaths
public import Amplification.Frobenius.StageRealizations
public import Amplification.Galois.TiledProfileAssembly
public import DigitFiltration.Profiles.LogarithmicPairings
public import NumberFieldTransfer.Sampling.ResidueTowerRecursion
public import Amplification.Galois.StepTruncationTransfer
public import PrimeEstimate.TiledWindowSums
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Replication.IndependentCones
public import NumberFieldTransfer.Scalars.PrimeComponents
import DigitFiltration.Assembly.TruncationAndStability
public import Amplification.Galois.TwistedCarryCoupling
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Lifts.ResidueTowerPairings
import NumberFieldTransfer.Nodes.LevelTransitions
import ShuktaDegree.LatticeDegrees
import Filtration.Partition.GaussianPairLaws
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import NumberFieldTransfer.Sampling.TowerCapacity
public import Chebotarev.SplitPrimeClusters
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation

/-! Combines tiled and twisted limit digit reductions and bounds the distances between full, prefix, middle, and replicated evaluations. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {componentModulus : κ → ℕ} [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace AuxiliaryPairingBounds

variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus)

theorem ne_zero_base_modulus_of_pairing (localDivisorData : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.uniform_field_degree_estimates.clearing_integer_pos⟩

instance ne_zero_aux_prime_product : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ ↦ Q.2.ne_zero⟩

instance ne_zero_level_modulus α : NeZero (D.M α) := by
  have h := NeZero.ne (componentModulus α)
  rw [D.component_modulus_factorization α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance ne_zero_inner_radix : NeZero D.v₁ := by
  refine ⟨fun h ↦ ?_⟩
  have h1 := D.scale_pow_le_inner_factor
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.hundred_le_scale]) c
  linarith

instance ne_zero_tail_factor α : NeZero (D.v' α) := by
  have h := NeZero.ne commonModulus
  rw [D.full_modulus_eq_component_mul_tail α] at h
  exact ⟨right_ne_zero_of_mul h⟩

/-- The middle digit projection of a replicated sample at a specified component index. -/
def projectedComponent (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) (i : κ × Fin D.N) : DigitSampleSpace → modularBasisCoordinates w.D (D.M i.1) :=
  fun o ↦ middleDigits w.m0 (D.M i.1) (X i o)

/-- The adjusted pairing scale preserves the enlarged parameters while setting the error to a specified inverse power. -/
def IsAdjustedPairingScale a s :=
  s.ω = D.refinedScale.ω ∧ s.n = D.refinedScale.n ∧ s.lo = D.refinedScale.lo ∧ s.Y = D.refinedScale.Y ∧ s.T = D.refinedScale.T ∧ s.τ = D.refinedScale.τ ∧
    s.G = D.refinedScale.G ∧ s.e = (D.refinedScale.T ^ a)⁻¹ ∧ w.HasAccurateFieldWindow a s D.g

def IsProfileDropAtAutomorphism (s s₁ : DigitApproximationScales) :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

/-- The enlarged scale has prescribed error and capacity growth sufficient for combining digit lifts. -/
def IsEnlargedLiftScale (w : ShuktaAnalyticData L) (s sU : DigitApproximationScales) :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

/-- Constructs compatible adjusted, single level and enlarged lift scales under the required exponent inequalities. -/
theorem exists_compatible_pairing_scales (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : DigitApproximationScales, IsAdjustedPairingScale D a s ∧ IsProfileDropAtAutomorphism s s₁ ∧ IsEnlargedLiftScale w s sU := by
  obtain ⟨-, -, -, -, -, -, hInvBetaLeTolerance, hτ, he, -, -, -, hScaleIntegralRegime⟩ := D.power_scale_extension
  set sc := D.refinedScale with hCardinalityPos
  have hT := sc.hundred_le_scale
  have hTargetNonzero : 0 < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have hAuxiliaryGrowthCondition := pow_pos hTargetNonzero a
  have hG := sc.scale_le_size_bound
  have hRequiredSideCondition : 0 ≤ sc.G := by linarith
  have data_const_le_T := w.uniform_field_degree_estimates.hundred
  have hd := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hAnalyticConstantLeT := hScaleIntegralRegime.2.2.2
  have hComparisonAnalytic := ShuktaAnalyticData.HasScaledFieldWindow.prime_window_of_exponent_le w hScaleIntegralRegime.2 hSummationOrLowerBound hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have hDiagonalWitness : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [hDiagonalWitness, one_div]
    exact inv_anti₀ hTargetNonzero (le_self_pow₀ hSummationOrLowerBound (by omega))
  have hNewIndexImageFresh : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr hAuxiliaryGrowthCondition.le) (one_le_pow₀ hSummationOrLowerBound)
  have hTauLeAdjustedFourth : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos hTargetNonzero _) (pow_le_pow_right₀ hSummationOrLowerBound hc₁))
  have hSecondThirdDirectionNe : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ hAuxiliaryGrowthCondition (pow_le_pow_right₀ hSummationOrLowerBound hac)
  have hAdjustedRatioPowLeLambda : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.weight_normalizer_ge_error_ratio
    have h2 := div_le_div_of_nonneg_left hRequiredSideCondition sc.entropy_drop_pos hSecondThirdDirectionNe
    exact pow_le_pow_left₀ (div_nonneg hRequiredSideCondition (inv_nonneg.mpr hAuxiliaryGrowthCondition.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hScaleProductEstimate : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.fieldConstant) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.fieldConstant ^ 3 := by nlinarith
    have h3 : 200 * w.fieldConstant ^ 3 ≤ w.fieldConstant ^ 5 := by
      have : (200 : ℝ) ≤ w.fieldConstant ^ 2 := by nlinarith
      have h4 : 0 ≤ w.fieldConstant ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.fieldConstant ^ 5 ≤ w.fieldConstant ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : DigitApproximationScales :=
    { sc with e := (sc.T ^ a)⁻¹
              entropy_drop_pos := inv_pos.mpr hAuxiliaryGrowthCondition
              error_le_scale_bound := hNewIndexImageFresh.trans hUle
              mismatch_le_error_ratio_pow := hTauLeAdjustedFourth
              weight_normalizer_ge_error_ratio := hAdjustedRatioPowLeLambda }
  let s₁ : DigitApproximationScales :=
    { s with n := 1, one_le_digit_depth := le_rfl
             depth_mul_log_endpoint_le := by rw [Nat.cast_one, one_mul]; exact sc.log_upperY_le_scaleT }
  have hK0 : (0 : ℝ) ≤ 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have hCellParametersPosAndBounded := mul_pos (pow_pos hTargetNonzero 2) (inv_pos.mpr hAuxiliaryGrowthCondition)
  have hFirstTermCompatible := mul_nonneg (mul_nonneg hTargetNonzero.le hRequiredSideCondition) (inv_nonneg.mpr hAuxiliaryGrowthCondition.le)
  have hEnlargedRatioPowLeLambda : (50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ hAdjustedRatioPowLeLambda
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 hTargetNonzero.le) hRequiredSideCondition) hCellParametersPosAndBounded.le) ?_ 20
    rw [div_le_div_iff₀ hCellParametersPosAndBounded (inv_pos.mpr hAuxiliaryGrowthCondition)]
    nlinarith [mul_le_mul_of_nonneg_left hScaleProductEstimate hFirstTermCompatible]
  let sU : DigitApproximationScales :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             entropy_drop_pos := hCellParametersPosAndBounded, error_le_scale_bound := hUle
             scale_le_size_bound := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right hTargetNonzero.le (by linarith)
               nlinarith
             mismatch_le_error_ratio_pow := by
               refine hTauLeAdjustedFourth.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr hAuxiliaryGrowthCondition.le) hTargetNonzero.le) ?_ 4)
               exact div_le_div_of_nonneg_right hNewIndexImageFresh hTargetNonzero.le
             weight_normalizer_ge_error_ratio := hEnlargedRatioPowLeLambda }
  have hCoordinateSupportBound : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.fieldConstant ≤ w.fieldConstant ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 := inv_nonneg.mpr hAuxiliaryGrowthCondition.le
  have hSPow60Bound : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, hInvBetaLeTolerance⟩, hComparisonAnalytic.1⟩, hComparisonAnalytic⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_G_div_e_le_scaleT⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProjectivePairExistence

/-- Provides approximate projective pairs for bounded decreasing digit profiles satisfying the scale and modulus conditions. -/
theorem exists_projective_pair_of_scale_bounds (hH : HasStepDigitPatternLifts L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (s : DigitApproximationScales) (g : IsScaledIntegral), w.HasScaledFieldWindow cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsBoundedDecreasingDigitProfile s.n b → g.IsLogGridStepProfile b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.HasApproximateProjectivePair s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 2, ?_⟩
  intro w β s g hW hG he hτ hInv b q _ hb hs hle hq hlog
  obtain ⟨⟨-, hg, hβ, hlo, -⟩, hp, hf⟩ := id hW
  have := s.hundred_le_scale
  set T := s.T
  set B := g.β
  have hT : 1 ≤ T := by linarith
  have hB := (one_le_pow₀ hT).trans hβ
  have h10 : 10 ≤ B * T := by nlinarith
  set X := B * T
  have hx : 1 ≤ X := by linarith
  have hd₁ : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hd := w.card_basis_index_le_field_constant
  have hdT := hd.trans ((le_self_pow₀ (hd₁.trans hd) (by decide)).trans hf)
  have hY : 0 ≤ s.Y := by linarith [s.seven_le_upperY]
  obtain ⟨J⟩ := hS w β s g (hW.prime_window_of_exponent_le w hT (by omega)) b q hb hs hle
    (by grw [← hq]; gcongr; omega)
    (Real.le_exp_of_log_le ((le_mul_of_one_le_left (Real.log_natCast_nonneg q) hd₁).trans hlog))
  have hBG : B * T ^ cH ≤ s.G := by
    apply le_trans _ hG
    simp only [X, mul_pow]
    gcongr
    · exact le_self_pow₀ hB (by omega)
    · omega
  obtain ⟨J', -⟩ := J.mono w
    ((le_mul_of_one_le_left (by positivity) hB).trans hBG) hBG he.ge hτ he.ge
  refine ⟨⟨J', hp.prime_support_in_coordinates w, hb, hle, ?_, ?_, hlog⟩⟩
  · exact TwoStageScaleEstimates.support_mem_Ioo_of_stepProfile hs hB hg
      ((lt_self_pow₀ (by linarith) (by omega)).trans_le hlo)
  · have h₂ : 10 * (Fintype.card w.D : ℝ) * B ≤ X ^ 2 := by
      dsimp [X] at h10 ⊢
      linear_combination 10 * B * hdT + (B * T) * h10
    grw [← hInv]
    rw [le_inv_mul_iff₀' (by positivity)]
    linear_combination hq + s.Y ^ s.n * (h₂ + pow_le_pow_right₀ hx (Nat.le_add_left 2 cH))

end ProjectivePairExistence

namespace AuxiliaryPairingBounds

open Classical in
theorem core_map_comparison (hH : HasStepDigitPatternLifts L) (a : ℕ) :
    ∃ hSupportedConeStructure : ℕ, ∀ {w : ShuktaAnalyticData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {componentModulus : κ → ℕ}
      [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus), hSupportedConeStructure ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : DigitApproximationScales, IsAdjustedPairingScale D a s → IsProfileDropAtAutomorphism s s₁ →
    ∃ (tileProjectivePair : ∀ α, w.HasApproximateProjectivePair s₁ 1 (componentModulus α) (D.g.intervalBlockDigitProfile (D.iA α) (D.tileEnd α)))
      (JB : ∀ α, w.HasApproximateProjectivePair s D.σ commonModulus ((D.rankProfile α).prefixRankDropProfile (D.iA α)))
      (twistedPrefixPair : ∀ α, w.HasApproximateProjectivePair s D.σ (componentModulus α) ((D.rankProfile α).prefixRankDropProfile (D.iA α)))
      (_ : ∀ α, w.GaloisProjectiveLiftFamily s (D.M α) (fun τ' ↦ (galoisIndexedStepBoxes D.σ (D.g.intervalBlockBox (D.iA α) (D.tileEnd α)) ((D.rankProfile α).rankDropPrefixBox (D.iA α)) τ').prefixAggregate)),
      (∀ α, (tileProjectivePair α).Y = (D.tileProjectivePair α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := ProjectivePairExistence.exists_projective_pair_of_scale_bounds hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  rintro w c c₁ k κ _ _ componentModulus _ commonModulus _ D hc₁ hk hc s s₁
    ⟨hω', hn, hlo', hY', hT, hτ, hG, he, -⟩ ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, hlo₁, hY₁⟩
  obtain ⟨iω, iN, iLo, iY, iT, iτ, hInv, iτ', iE, iE', iG, iB, iW⟩ := D.power_scale_extension
  have hn := hn.trans iN
  have hω := hω'.trans iω
  have hlo := hlo'.trans iLo
  have hY := hY'.trans iY
  simp only [← hT, ← hτ, ← hG] at he iT iτ hInv iτ' iE iE' iG iB
  have hf : cF ≤ c₁ := by omega
  have hT₀ : 1 ≤ D.sc.T := by linarith [D.sc.hundred_le_scale]
  have hβ := (one_le_pow₀ hT₀).trans D.scale_capacity_bound.2.1.2.2.1
  have hx := one_le_mul_of_one_le_of_one_le hβ hT₀
  have hTle := iT.symm ▸ le_self_pow₀ hT₀ (by omega)
  have hTs := hT₀.trans hTle
  have hPow : 1 ≤ s.T ^ c₁ := one_le_pow₀ hTs
  have hel : D.sc.e ≤ s.e := he.symm ▸
    (le_mul_of_one_le_left D.sc.entropy_drop_pos.le hPow).trans (iE'.trans (iE.trans_le (by gcongr; omega)))
  have hGl := (le_mul_of_one_le_left (zero_le_one.trans (hT₀.trans D.sc.scale_le_size_bound)) hPow).trans iG
  have hBase : D.g.β * s.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [iT, mul_pow]
    gcongr
    exact le_self_pow₀ hβ (by omega)
  have hY₀ : 1 ≤ D.sc.Y := by linarith [D.sc.seven_le_upperY]
  have hn₀ := D.sc.one_le_digit_depth
  have hW : w.HasScaledFieldWindow c₁ s D.g s.T := by
    simpa only [ShuktaAnalyticData.HasScaledFieldWindow, HasScaledPrimeWindow, hω', hlo', hY', hT] using iW.2
  have lift β b (q : ℕ) [NeZero q] hb hs hle (hl : D.N₀ ≤ q) (hu : q ≤ commonModulus) := by
    refine (hF w β s D.g (hW.prime_window_of_exponent_le w hTs hf)
      (by grw [← iB]; gcongr; bound) he (iτ'.trans (by gcongr; omega)) hInv b q hb hs hle ?_ ?_).some
    · rw [hY, hn]
      have := zero_le_one.trans hY₀
      apply le_trans _ (D.aux_prime_product_lower_bound.trans (by exact_mod_cast hl))
      grw [hBase, ← pow_mul]
      gcongr 2
      have := Nat.mul_le_mul_left k hf
      rw [Nat.mul_add]
      omega
    · have : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
      grw [hu, D.dim_mul_log_full_modulus_le_z, D.entropy_cap_le_T, hTle]
  have bounds (α : κ) := by
    have hm : D.N₀ ≤ D.M α := Nat.le_of_dvd (NeZero.pos _) ⟨_, rfl⟩
    have hp : D.M α ≤ componentModulus α := by
      apply Nat.le_of_dvd (NeZero.pos _)
      rw [PrefixProbeFiltrations.component_modulus_eq_base_mul_M_mul_v D α]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hq : componentModulus α ≤ commonModulus := by
      rw [D.full_modulus_eq_component_mul_tail α]
      exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
    exact And.intro (hm.trans hp) (And.intro hm (And.intro (hp.trans hq) hq))
  have P (α : κ) :=
    lift D.σ _ _ (by simpa only [hn] using (D.JB α).prefixAggregate)
      (by
        rw [← EquivariantLimitData.rank_drop_box_prefix_aggregate _ ((D.tiles α).2.1.trans (D.tiles α).2.2)]
        exact StepBoxUnion.prefix_aggregate_is_log_grid_step _)
      (D.JB α).le_one (bounds α).1 (bounds α).2.2.2
  have hTile (α : κ) := by
    refine (D.tileProjectivePair α).rescaleRank (sc' := s₁) w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [D.ω₁, D.n₁, D.lo₁, D.Y₁, D.T₁, D.e₁, D.G₁, D.τ₁, pow_one, *, -hT, -hτ, -hG, -he, -iT]
    grw [← (P α).hat, hY, hn]
    gcongr
    exact le_self_pow₀ hY₀ (by omega)
  have hJB (α : κ) := (D.JB α).rescaleRank w hω hn hlo hY hTle hel hGl iτ
    (by have := s.mismatch_tolerance_pos; grw [← (bounds α).2.2.2, ← (P α).hat])
  choose A hA using hTile
  choose B hB using hJB
  refine ⟨A, B, P, ?_, hA, hB⟩
  intro α β
  refine lift β _ _ (StepBoxUnion.prefix_aggregate_bounded_decreasing _ ?_)
    (StepBoxUnion.prefix_aggregate_is_log_grid_step _) (StepBoxUnion.prefix_aggregate_le_one _)
    (bounds α).2.1 (bounds α).2.2.1
  intro i
  have h := ((D.rankProfile α).stepHeight_le_levelCount i).trans (D.profile_depth_le_scale_depth α)
  simp only [hn, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox]
  split_ifs <;> omega

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates

open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

theorem scale_tau_le_one (sc : DigitApproximationScales) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.hundred_le_scale]
  apply sc.mismatch_le_error_ratio_pow.trans
  apply pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le hT.le)
  rw [div_le_one hT]
  linarith [sc.errorParam_le_one_div_hundred, sc.hundred_le_scale]

end ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- The modulus size hypothesis controls both the prime power and the probability of a digit reduction error. -/
theorem prime_pow_le_modulus_and_error_bound {sc : DigitApproximationScales} {P} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have hWindowBaseLtPrime := (sc.has_bounded_filtration_support P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hPowerOrMembershipBound : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hWindowBaseLtPrime _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.mismatch_tolerance_pos
  have hτ1 := PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hYStrict : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

/-- Constructs prime power digit reductions for a uniform modular sample while preserving independence from an auxiliary variable. -/
theorem exists_indep_prime_power_digits {sc : DigitApproximationScales} {P}
    (hP : P ∈ w.CoordinateSubspace) (hPsc : P ∈ sc.ω.S) {q : ℕ} [NeZero q]
    (hSize : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {Δ} [Fintype Δ] {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun _ ↦ w.liftBasisVariable 1 X) ∧
        Indep (fun t i ↦ E i t) Z := by
  classical
  obtain ⟨hError, hDenomFactorization⟩ := prime_pow_le_modulus_and_error_bound hPsc w.one_le_card_basis_index hSize
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero sc.n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have hUnitSampleIndepZ : Indep (fun o (_ : Unit) ↦ X o) Z :=
    Indep.mono hXZ (fun _ _ h ↦ funext fun _ ↦ h) (DigitProbabilityLemmas.determined_by_refl Z)
  obtain ⟨F, quotientSample, hFirstCodeUniform, hFamilyCompatibility, hpr⟩ := locally_uniform_of_interval_shear (σ := Unit) (m := m) (fun _ ↦ w.binaryFormBasisPolynomial 1)
    (q := fun _ ↦ q) (X := fun _ ↦ X) (DigitLiftEquivariance.uniform_unit_family hX) integerNodeProjectiveConv hUnitSampleIndepZ (fun _ ↦ hDenomFactorization)
  have hNodeFrameOrNormIdentity := DigitProbabilityLemmas.locally_uniform_comp_equiv hFirstCodeUniform
    (Equiv.arrowProdEquivProdArrow Unit _ _)
  have hF :=
    DigitProbabilityLemmas.locally_uniform_fst_of_pair (E' := fun o (u : Unit) ↦ quotientSample u o) hNodeFrameOrNormIdentity
  let conjugateResidueHoms : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' ↦
    (w.primePowerResidueHom P hP sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb := w.bijective_coordinate_prime_galois_eval hP sc.n
  refine ⟨fun i o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F i.1 o) i.2, ⟨?_, fun α τ' ↦ ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms hb hF
  · have hrd : ∀ a, w.readIndexedCoordinate P sc.n a = w.primePowerResidueHom P hP sc.n a := fun a ↦ by rw [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.readIndexedCoordinate P sc.n (τ' • a) = conjugateResidueHoms τ' a := fun a ↦ by rw [hrd]; rfl
    have key : ∀ o, liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X o) =
        liftModularBasisVector (w.binaryFormBasisPolynomial 1) (F α o) + (m : ℤ) • ∑ j, ((quotientSample α o j : ℕ) : ℤ) • w.binaryFormBasisPolynomial 1 j →
        evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F α o) τ' = w.readIndexedCoordinate P sc.n (τ' • w.liftBasisVariable 1 X o) := by
      intro o ho
      rw [hg, ShuktaAnalyticData.liftBasisVariable, ho, map_add, map_zsmul, indep_focus_of_reassociated_coords]
      simp only [evalResidueCoordinates, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc uniformEventProb (fun o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F α o) τ' ≠ w.readIndexedCoordinate P sc.n (τ' • w.liftBasisVariable 1 X o))
        ≤ uniformEventProb (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X o) ≠
            liftModularBasisVector (w.binaryFormBasisPolynomial 1) (F α o) + (m : ℤ) • ∑ j, ((quotientSample α o j : ℕ) : ℤ) • w.binaryFormBasisPolynomial 1 j) :=
          measureReal_mono (fun o ho h ↦ ho (key o h))
      _ ≤ sc.τ / 4 := (hpr α).trans hError
  · refine Indep.mono hFamilyCompatibility (fun ω ω' h ↦ ?_) (DigitProbabilityLemmas.determined_by_refl Z)
    have hF' : (fun α ↦ F α ω) = fun α ↦ F α ω' := congrArg (fun p ↦ p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TwoTermFiberDecomposition
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- A duplicate free list supported on two distinguished indices reduces to their conditional box convolution. -/
theorem foldr_box_eq_box_of_support_pair {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj ↦ hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, box_zero_right, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact cone_box_comm _ _
        · simp only [ha', hab, or_false, if_false]
          exact cone_box_comm _ _
      · rw [hz i List.mem_cons_self hia hib, box_zero_left]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

/-- A box sum supported on two distinct indices equals the box convolution of the two corresponding terms. -/
theorem box_sum_eq_box_of_support_pair {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : finsetBoxFold Finset.univ u = u a ⊞₂ u b := by
  unfold finsetBoxFold
  rw [foldr_box_eq_box_of_support_pair u hab _ (Finset.nodup_toList _) fun i _ ↦ hz i]
  simp [Finset.mem_toList]

theorem prefix_zero_off_one_and_twist {g} σ (A B : StepBoxUnion g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (galoisIndexedStepBoxes σ A B τ).prefixAggregate = 0 := by
  funext m μ
  simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, h1, hσ]

theorem prefix_aggregate_one_eq_add (g : IsScaledIntegral) {Lp} (rankProfile : EquivariantLimitData g Lp) iA tileEnd :
    (galoisIndexedStepBoxes (1 : L ≃ₐ[ℚ] L) (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) 1).prefixAggregate =
      (g.intervalBlockBox iA tileEnd).prefixAggregate + (rankProfile.rankDropPrefixBox iA).prefixAggregate := by
  funext m μ
  simp only [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < tileEnd) := fun h' ↦ absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

/-- The special fiber sum of the combined profile equals the box convolution of the tile and limit filtrations. -/
theorem special_fiber_sum_eq_tile_box_limit (P : Nat.Primes) (n : ℕ) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (rankProfile : EquivariantLimitData g Lp)
    (iA tileEnd : ℕ) (hAuxiliaryWitnessSpec : iA ≤ tileEnd) (htA : tileEnd ≤ g.K) (hA : IsBoundedDecreasingDigitProfile n (g.intervalBlockDigitProfile iA tileEnd))
    (hB : IsBoundedDecreasingDigitProfile n (rankProfile.prefixRankDropProfile iA)) (E : Unit × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, IsLocallyUniform (E i)) :
    (finsetBoxFold Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) ↦
        w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate (E i)) =
      w.toRationalShuktaData.specialFiberDigitFiltration P n (g.intervalBlockDigitProfile iA tileEnd) (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P n (rankProfile.prefixRankDropProfile iA) (E ((), σ)) := by
  classical
  have hIndexLtGridTop := hAuxiliaryWitnessSpec.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [FiniteDigitModels.finset_box_fold_eq_of_unique_nonzero (a := ((), 1)) (Finset.mem_univ _) fun i _ hi ↦ ?_]
    · show w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes 1 (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) 1).prefixAggregate (E ((), 1)) = _
      rw [prefix_aggregate_one_eq_add, IsScaledIntegral.interval_block_box_prefix_aggregate g htA, EquivariantLimitData.rank_drop_box_prefix_aggregate rankProfile hIndexLtGridTop]
      have hsum : g.intervalBlockDigitProfile iA tileEnd + rankProfile.prefixRankDropProfile iA = fun m μ ↦
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ ↦ (1 : ℝ≥0)) i *
            (![g.intervalBlockDigitProfile iA tileEnd, rankProfile.prefixRankDropProfile iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.toRationalShuktaData.fiber_digit_filtration_weighted_sum P Finset.univ _ _ (fun i _ ↦ by fin_cases i <;> simpa) (hE _),
        FiniteDigitModels.finset_box_fold_split_two]
      simp
    · have h1 := fun h ↦ hi (Prod.ext rfl h)
      show w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes 1 (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate (E i) = 0
      rw [prefix_zero_off_one_and_twist _ _ _ h1 h1]
      exact MatrixDefectCalculus.special_fiber_digit_zero_profile _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h ↦ hσ (congrArg Prod.snd h).symm
    rw [box_sum_eq_box_of_support_pair _ hab fun i h1 h2 ↦ ?_]
    · have e1 : (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) 1).prefixAggregate = (g.intervalBlockBox iA tileEnd).prefixAggregate := by
        funext m μ
        simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, Ne.symm hσ]
      have e2 : (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) σ).prefixAggregate = (rankProfile.rankDropPrefixBox iA).prefixAggregate := by
        funext m μ
        simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, EquivariantLimitData.rankDropPrefixBox, hσ]
      show w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) 1).prefixAggregate (E ((), 1)) ⊞₂
          w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) σ).prefixAggregate (E ((), σ)) = _
      rw [e1, e2, IsScaledIntegral.interval_block_box_prefix_aggregate g htA, EquivariantLimitData.rank_drop_box_prefix_aggregate rankProfile hIndexLtGridTop]
    · have ha := fun h ↦ h1 (Prod.ext rfl h)
      have hb := fun h ↦ h2 (Prod.ext rfl h)
      show w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate (E i) = 0
      rw [prefix_zero_off_one_and_twist _ _ _ ha hb]
      exact MatrixDefectCalculus.special_fiber_digit_zero_profile _ P n (hE i)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.TwoTermFiberDecomposition
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
private theorem residue_family_coordinate {ν} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → DigitSampleSpace → 𝓞 L}
    (hE : w.IsApproximateGaloisResidueFamily P n ε E V) i {q : ℕ}
    (Z : DigitSampleSpace → modularBasisCoordinates w.D q) (hV : V i.1 = w.liftBasisVariable 1 Z) :
    w.IsApproximateUniformReduction P n ε (E i) (w.liftBasisVariable i.2 Z) := by
  refine ⟨uniform_coordinate_of_joint_uniform hE.1 i, ?_⟩
  have h := hE.2 i.1 i.2
  rw [hV] at h
  simpa only [← w.lift_basis_variable_eq_galois_smul] using h

/-- A special fiber decomposition into two terms yields approximate digit reductions for the box convolution of their lifts. -/
theorem digit_reduction_box_of_fiber_identity (sc : DigitApproximationScales) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.DigitPatternLiftFamily sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.DigitPatternLiftFamily sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n)), (∀ i, IsLocallyUniform (E i)) →
      (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) =
        w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₁ (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₂ (E ((), σ)))
    (hω : w.HasFiniteSupportBound sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogInitialComplexityOverError : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.fieldConstant * sc.T * G₀ ≤ sc.G)
    (Y : DigitSampleSpace → modularBasisCoordinates w.D q) (hY : IsLocallyUniform Y) :
    w.HasCenteredDigitBoxLift sc a (fun _ ↦ w.liftBasisVariable 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hdc := w.card_basis_index_le_field_constant
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hc1 := hDerivedBoundOrVanishing.trans hdc
  have hBaseErrorLeOne : e₀ ≤ 1 := by linarith
  have hInitialComplexityPos : (0 : ℝ) < G₀ := by linarith
  have hConstantLeThreshold : (100 : ℝ) ≤ w.fieldConstant * sc.T := by nlinarith
  obtain ⟨X, hGrowthVariableDef⟩ : ∃ X : ℝ, X = w.fieldConstant * sc.T * G₀ := ⟨_, rfl⟩
  have hHundredGZeroLeX : 100 * G₀ ≤ X := by rw [hGrowthVariableDef]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [hGrowthVariableDef]; linarith [hG]
  obtain ⟨S, hScaleSumDef⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hScaleSumDef]; positivity
  have hGridSumRangeUpper : S ≤ 6 * G₀ := by rw [hScaleSumDef]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [hScaleSumDef]; positivity
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, hScaleSumDef]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hDoubleScaleEstimate : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos hDoubleScaleEstimate
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos hInitialComplexityPos he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨terminalInputIndex, scalarOrMapDef⟩ : ∃ terminalInputIndex : ℝ, terminalInputIndex = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← scalarOrMapDef] at hZeroTermFiniteOrScalePos hL
  obtain ⟨comparisonTerm, hAggregateComparisonTermDef⟩ : ∃ comparisonTerm : ℝ, comparisonTerm = ((2 : ℕ) : ℝ) * G₀ + w.fieldConstant * ((2 : ℕ) : ℝ) * S * terminalInputIndex := ⟨_, rfl⟩
  have hIntegralComparisonOrInputBound := mul_le_mul hGridSumRangeUpper hL hZeroTermFiniteOrScalePos (by positivity)
  have hBasisScaleLogLe18X : w.fieldConstant * (S * terminalInputIndex) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left hIntegralComparisonOrInputBound (by linarith : (0 : ℝ) ≤ w.fieldConstant)
    have e : w.fieldConstant * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [hGrowthVariableDef]; ring
    linarith
  have hBasisScaleLogNonneg : 0 ≤ w.fieldConstant * (S * terminalInputIndex) := mul_nonneg (by linarith) (mul_nonneg hS0 hZeroTermFiniteOrScalePos)
  have hLiftWidthFormula : comparisonTerm = 2 * G₀ + 2 * (w.fieldConstant * (S * terminalInputIndex)) := by rw [hAggregateComparisonTermDef]; push_cast; ring
  have hAggregateComparisonTermNonneg : 0 ≤ comparisonTerm := by rw [hLiftWidthFormula]; linarith
  have hGridDegreeBoundLeG : comparisonTerm ≤ sc.G := by rw [hLiftWidthFormula]; linarith
  have hFirstWitnessProperty : 2 * S ≤ sc.G := by linarith
  have hScaleLeGrowth : S ≤ sc.G := by linarith
  have hBasisCardLeScaleG : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have hHundredLeGrowthSq := hT.trans hTopPowFourLeG
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * comparisonTerm) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.weight_normalizer_ge_error_ratio
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hErrorPow17LeOne : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hPowTwo12LeGPow17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) hHundredLeGrowthSq 17
    have hImageUpperBound := mul_le_mul hScaleLeGrowth hGridDegreeBoundLeG hAggregateComparisonTermNonneg (by linarith)
    have hDimScaledWidthLeGCube :=
      mul_le_mul hBasisCardLeScaleG hImageUpperBound (mul_nonneg hS0 hAggregateComparisonTermNonneg) (by linarith)
    have hPositiveMargin :=
      mul_le_mul hDimScaledWidthLeGCube hErrorPow17LeOne (by positivity) (by positivity)
    have hWidthLowerBound := mul_le_mul_of_nonneg_right hPowTwo12LeGPow17 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * comparisonTerm) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * comparisonTerm) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have hFirstDerivedBound : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at hPositiveMargin
    rw [hFirstDerivedBound] at hWidthLowerBound
    linarith
  have hLambdaComparison : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.fieldConstant * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← scalarOrMapDef, ← hAggregateComparisonTermDef]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).slopeMoment = 0 ∧ w.HasNearbyRationalFiltration (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨ShuktaAnalyticData.DigitPatternLiftFamily.slopeMoment w J₁ hY, J₁.approx Y hY⟩, ⟨ShuktaAnalyticData.DigitPatternLiftFamily.slopeMoment w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨hBaseWeightsAdmissible, hRoutedLoadDescription⟩ := w.nearby_rat_and_reduction_weighted_sum (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ ↦ 1) sc.ω hω (fun i _ ↦ (hu0 i).1) (fun i _ ↦ (hu0 i).2) (fun _ _ ↦ le_rfl) hG₀
    (by linarith) he₀ hBaseErrorLeOne (by positivity) hScaleSumDef hLambdaComparison
  simp only [one_smul] at hBaseWeightsAdmissible hRoutedLoadDescription
  rw [← scalarOrMapDef, ← hAggregateComparisonTermDef] at hBaseWeightsAdmissible
  have hx := FiniteDigitModels.finset_box_fold_split_two u
  rw [hx] at hBaseWeightsAdmissible hRoutedLoadDescription
  refine ⟨hx ▸ w.special_fiber_digit_sum_reindex Finset.univ u (fun i _ ↦ (hu0 i).1),
    ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hBaseWeightsAdmissible hFirstWitnessProperty hGridDegreeBoundLeG (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono (ω := sc.ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := sc.ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := sc.ω) hn₁ hn₂) hRoutedLoadDescription)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  convert_to dist (w.reducedSubspaceHom P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₁ (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E fun i ↦ (residue_family_coordinate w hE i Y rfl).1
  have hh₁ := residue_family_coordinate w hE ((), 1) Y rfl
  have hh₂ := residue_family_coordinate w hE ((), σ) Y rfl
  rw [FiniteDigitModels.finset_box_fold_split_two] at hm
  refine (dist_triangle _ ((w.reducedSubspaceHom P (J₁.Y Y)) ⊞₂ (w.reducedSubspaceHom P (J₂.Y Y))) _).trans
    ((add_le_add hm ((dist_box_le_sum_dist _ _ _ _).trans (add_le_add (h₁ _ hh₁) (h₂ _ hh₂)))).trans ?_)
  push_cast
  linarith only [he, he₀]

private theorem shrink_lift_tolerance {sc sc' : DigitApproximationScales} (hω : sc'.ω = sc.ω)
    (hn : sc'.n = sc.n) (hτ : sc'.τ ≤ sc.τ) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.DigitPatternLiftFamily sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e) :
    ∃ K : w.DigitPatternLiftFamily sc'.ω β q sc'.n a sc.G sc.G sc.e sc'.τ sc.e, K.Y = J.Y := by
  rw [hω, hn]
  exact J.mono w le_rfl le_rfl le_rfl hτ le_rfl

/-- Combining the tile and twisted limit projective pairs gives the prescribed approximate digit reductions at the enlarged scale. -/
theorem tile_box_limit_digit_reduction (sc sc₁ sc' : DigitApproximationScales) (g : IsScaledIntegral) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G)
    (hFiberCondition : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (hτ' : sc'.τ ≤ sc.τ) (hBasisEmbeddingOrPos : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hG' : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (log_node_abs_le_sq : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (rankProfile : EquivariantLimitData g Lp) (iA tileEnd : ℕ) (hAuxiliaryWitnessSpec : iA ≤ tileEnd) (htA : tileEnd ≤ g.K) {componentModulus : ℕ} [NeZero componentModulus]
    (tileProjectivePair : w.HasApproximateProjectivePair sc₁ 1 componentModulus (g.intervalBlockDigitProfile iA tileEnd)) (twistedPrefixPair : w.HasApproximateProjectivePair sc σ componentModulus (rankProfile.prefixRankDropProfile iA))
    (Y : DigitSampleSpace → modularBasisCoordinates w.D componentModulus) (hScaledWindowGeOne : IsLocallyUniform Y) :
    w.HasCenteredDigitBoxLift sc' (fun i : Unit × (L ≃ₐ[ℚ] L) ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate)
      (fun _ ↦ w.liftBasisVariable 1 Y) (tileProjectivePair.Y Y ⊞₂ twistedPrefixPair.Y Y) := by
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hc1 := hDerivedBoundOrVanishing.trans w.card_basis_index_le_field_constant
  have hGrowthLowerBound : (0 : ℝ) < sc.G := by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]
  have hA1 := h1 ▸ tileProjectivePair.prefixAggregate
  have hAn : IsBoundedDecreasingDigitProfile sc'.n (g.intervalBlockDigitProfile iA tileEnd) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm ↦ hA1.2.2.2 m (le_trans sc'.one_le_digit_depth hm)⟩
  have hBlockWitnessBound := hn' ▸ twistedPrefixPair.prefixAggregate
  have key : ∀ {ω₁ : PrimeWeightDistribution} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.DigitPatternLiftFamily ω₁ 1 componentModulus n₁ (g.intervalBlockDigitProfile iA tileEnd) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.DigitPatternLiftFamily sc.ω 1 componentModulus 1 (g.intervalBlockDigitProfile iA tileEnd) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key tileProjectivePair.toDigitPatternLiftFamily hω h1 hG he hτ
  obtain ⟨J₁', hRaisedOrderEvalEq⟩ := ShuktaAnalyticData.DigitPatternLiftFamily.raise_order_at_node w hA1 J₀ sc.one_le_digit_depth
  obtain ⟨K₁, hK₁⟩ := shrink_lift_tolerance w hFiberCondition hn' hτ' J₁'
  obtain ⟨K₂, hK₂⟩ := shrink_lift_tolerance w hFiberCondition hn' hτ' twistedPrefixPair.toDigitPatternLiftFamily
  have hSelectedWitnessProperty := hFiberCondition ▸ hω ▸ tileProjectivePair.prime_support_in_coordinates
  have hSixtyErrorLeNew : 60 * sc.e ≤ sc'.e := by nlinarith [sc.entropy_drop_pos]
  have hSecondComparisonInequality : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hTwoLiftCapacity : 200 * w.fieldConstant * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.fieldConstant * sc'.T * sc.G := by
      have := sc'.hundred_le_scale
      positivity
    nlinarith
  have hres := digit_reduction_box_of_fiber_identity w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate) K₁ K₂
    (fun P E hE ↦ TwoTermFiberDecomposition.special_fiber_sum_eq_tile_box_limit w P sc'.n g σ rankProfile iA tileEnd hAuxiliaryWitnessSpec htA hAn hBlockWitnessBound E hE) hSelectedWitnessProperty sc.entropy_drop_pos hSixtyErrorLeNew
    (by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]) log_node_abs_le_sq hTwoLiftCapacity Y hScaledWindowGeOne
  rw [hK₁, hK₂, hRaisedOrderEvalEq, hJ₀] at hres
  exact hres

/-- An approximate projective pair supplies digit reductions for its evaluation on a uniform sample. -/
theorem digit_reduction_of_projective_pair {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) :
    w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile β fun _ : Unit ↦ a) (fun _ ↦ w.liftBasisVariable 1 X) (J.Y X) := by
  classical
  refine ⟨J.toDigitPatternLiftFamily.slopeMoment w hX, J.approx X hX, ?_⟩
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (J.names X hX)
    (sc.errorParam_le_one_div_hundred.trans (by norm_num)) fun P _ hP E hE ↦ ?_
  have hDigitAssemblyIdentity := w.productSpecialFiber_singleGalois_eq_box β P sc.n (b := fun _ : Unit ↦ a) (fun _ ↦ J.prefixAggregate) E hE.1
  change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [hDigitAssemblyIdentity]
  rw [Finset.univ_unique]
  simp only [finsetBoxFold, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_right]
  exact hP _ (residue_family_coordinate w hE ((), β) X rfl)

/-- The combined Galois evaluation admits approximate digit reductions at a suitably enlarged scale. -/
theorem digit_reduction_combined_evaluation (sc sc' : DigitApproximationScales) (hFiberCondition : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (hCorrespondenceTransfer : sc.T ≤ sc'.T) (hc : w.fieldConstant ≤ sc.T) (hBasisEmbeddingOrPos : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hTotalErrorLeOne : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (log_node_abs_le_sq : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.GaloisProjectiveLiftFamily sc M a) {Y : DigitSampleSpace → modularBasisCoordinates w.D M} (hY : IsLocallyUniform Y) :
    w.HasCenteredDigitBoxLift sc' (fun i : Unit × (L ≃ₐ[ℚ] L) ↦ a i.2) (fun _ ↦ w.liftBasisVariable 1 Y) (w.boxGaloisLifts J Y) := by
  classical
  have hDerivedBoundOrVanishing : 1 ≤ Fintype.card w.D := by rw [w.card_basis_index_eq_finrank]; exact Module.finrank_pos
  have hdc := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hHundredLeTime := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have he0 := sc.entropy_drop_pos
  choose ζ hζ using fun τ₀ ↦ shrink_lift_tolerance w hFiberCondition hn' hτ' (J τ₀).toDigitPatternLiftFamily
  have hPointwiseRewrite : w.boxGaloisLifts J Y = finsetBoxFold Finset.univ fun τ₀ ↦ (ζ τ₀).Y Y := by
    simp only [ShuktaAnalyticData.boxGaloisLifts, hζ]
  rw [hPointwiseRewrite]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.fieldConstant * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hSupportingCondition : 0 ≤ 50 * w.fieldConstant := by linarith
    have hNewTMulGNonneg : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.fieldConstant * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.fieldConstant * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hSupportingCondition) hNewTMulGNonneg
      _ = 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have hTorsionOrPointwiseSum : w.HasFiniteSupportBound sc'.ω := by rw [hFiberCondition]; exact (J 1).prime_support_in_coordinates
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), IsBoundedDecreasingDigitProfile sc'.n (a α.2) := fun α ↦ by
    rw [hn']; exact (J α.2).prefixAggregate
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h ↦ absurd rfl (h α.2 (Finset.mem_univ _))
  exact ShuktaAnalyticData.near_minimizer_of_digit_lift_box_sum w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard hDerivedBoundOrVanishing (fun τ₀ ↦ ((), τ₀)) (fun i _ j _ h ↦ congrArg Prod.snd h)
    (fun i ↦ a i.2) ha0 hst (q := fun _ ↦ M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ hTorsionOrPointwiseSum he0.le
    (fun _ ↦ Y) (fun _ _ ↦ hY) (fun _ ↦ w.liftBasisVariable 1 Y) (fun _ _ ↦ rfl) he0 hTotalErrorLeOne hBasisEmbeddingOrPos (by linarith) log_node_abs_le_sq hN' hG

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- After adjoining the tail partition, the full and prefix projective evaluations differ by at most fifty times the scale error. -/
theorem ShuktaAnalyticData.dist_full_prefix_box_tail_le (sc : DigitApproximationScales) (hc : w.fieldConstant ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {componentModulus v' q : ℕ} [NeZero componentModulus] [NeZero v'] [NeZero q] (hq : q = componentModulus * v')
    (JB : w.HasApproximateProjectivePair sc β q b) (twistedPrefixPair : w.HasApproximateProjectivePair sc β componentModulus b) X (hX : IsLocallyUniform X) :
    dist (JB.Y X ⊞₂ kernelPartitionFiltration w.W (fun o ↦ tailDigits componentModulus v' (X o)))
      (twistedPrefixPair.Y (fun o ↦ lowerFrameTruncation componentModulus (X o)) ⊞₂ kernelPartitionFiltration w.W (fun o ↦ tailDigits componentModulus v' (X o))) ≤ 50 * sc.e := by
  classical
  have hLowerEndpoint : componentModulus = 1 * componentModulus * 1 := by ring
  obtain ⟨hUniformPointwiseBound, htop, hind⟩ :=
    locally_uniform_pair_iff.1 (uniform_prefix_tail_digits (m0 := 1) (M := componentModulus) (v₁ := 1) hLowerEndpoint hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.card_basis_index_eq_finrank]; exact Module.finrank_pos
  have hx := CombinedDigitReductions.digit_reduction_of_projective_pair w twistedPrefixPair hUniformPointwiseBound
  have hx' := CombinedDigitReductions.digit_reduction_of_projective_pair w JB hX
  refine w.dist_box_near_minimizers_affine_le JB.prime_support_in_coordinates hc (ν := Unit) (a := singleAutomorphismProfile β fun _ ↦ b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c ↦ (componentModulus : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold singleAutomorphismProfile
    split_ifs
    · exact JB.prefixAggregate
    · exact Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _
  · intro i k μ
    unfold singleAutomorphismProfile
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hShiftDataOrModulusBound : (1 : ℝ) ≤ componentModulus := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne componentModulus)
    have hComponentIdentity : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have statusFlagWeight : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log hComponentIdentity statusFlagWeight
    have hlq := JB.log_modulus_le_budget
    have hTopPowFourLeG := sc.scale_le_size_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦ ht (by
      simpa only [Nat.cast_one, one_mul] using CombinedDigitReductions.lift_eq_prefix_add_mul_tail hq (w.binaryFormBasisPolynomial 1) (X t))]
    linarith [sc.mismatch_tolerance_pos]
  · intro P hP
    exact CombinedDigitReductions.exists_indep_prime_power_digits w (JB.prime_support_in_coordinates hP)
      hP twistedPrefixPair.hat hUniformPointwiseBound htop.1 hind

/-- Compares the combined prefix evaluations with the middle digit evaluation after adjoining the appropriate outer digit partitions. -/
theorem ShuktaAnalyticData.dist_prefix_box_middle_le (sc sc₁ sc' : DigitApproximationScales) (g : IsScaledIntegral) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G)
    (hc : w.fieldConstant ≤ sc.T) (hCorrespondenceTransfer : sc.T ≤ sc'.T) (hFiberCondition : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (hLowerEndpointDef : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (hBasisEmbeddingOrPos : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hTotalErrorLeOne : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (log_node_abs_le_sq : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (rankProfile : EquivariantLimitData g Lp) (iA tileEnd : ℕ) (hAuxiliaryWitnessSpec : iA ≤ tileEnd) (htA : tileEnd ≤ g.K)
    {m0 M v₁ v' componentModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero componentModulus] [NeZero q]
    (hA : componentModulus = m0 * M * v₁) (hq : q = componentModulus * v') (hm0 : (m0 : ℝ) ≤ w.fieldConstant) (hclo : w.fieldConstant < sc.lo)
    (hConvolutionClosed : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (tileProjectivePair : w.HasApproximateProjectivePair sc₁ 1 componentModulus (g.intervalBlockDigitProfile iA tileEnd)) (twistedPrefixPair : w.HasApproximateProjectivePair sc σ componentModulus (rankProfile.prefixRankDropProfile iA))
    (J : w.GaloisProjectiveLiftFamily sc M (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) τ').prefixAggregate))
    (X : DigitSampleSpace → modularBasisCoordinates w.D q) (hX : IsLocallyUniform X) :
    dist ((tileProjectivePair.Y (fun o ↦ lowerFrameTruncation componentModulus (X o)) ⊞₂ twistedPrefixPair.Y (fun o ↦ lowerFrameTruncation componentModulus (X o))) ⊞₂
        kernelPartitionFiltration w.W (fun o ↦ truncatedOuterDigits m0 M v₁ componentModulus (X o)))
      (w.boxGaloisLifts J (fun o ↦ middleDigits m0 M (X o)) ⊞₂ kernelPartitionFiltration w.W (fun o ↦ truncatedOuterDigits m0 M v₁ componentModulus (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, hDecompositionEq, hind⟩ := locally_uniform_pair_iff.1 (uniform_middle_truncated_outer_digits hA hq hX)
  obtain ⟨hUniformPointwiseBound, -, -⟩ := locally_uniform_pair_iff.1 (uniform_prefix_tail_digits hA hq hX)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hBaseModulusPositiveReal : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have hInnerRadixGeOneReal : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have hx := CombinedDigitReductions.digit_reduction_combined_evaluation w sc sc' hFiberCondition hn' hτ' hCorrespondenceTransfer hc hBasisEmbeddingOrPos hTotalErrorLeOne hG' log_node_abs_le_sq J hmid
  have hx' := CombinedDigitReductions.tile_box_limit_digit_reduction w sc sc₁ sc' g h1 hω he hτ hG hFiberCondition hn' hτ' hBasisEmbeddingOrPos hG' log_node_abs_le_sq
    σ rankProfile iA tileEnd hAuxiliaryWitnessSpec htA tileProjectivePair twistedPrefixPair (fun o ↦ lowerFrameTruncation componentModulus (X o)) hUniformPointwiseBound
  have hNewPrimeSupportValid : w.HasFiniteSupportBound sc'.ω := by rw [hFiberCondition, ← hω]; exact tileProjectivePair.prime_support_in_coordinates
  have hConstantLeThreshold := hc.trans hCorrespondenceTransfer
  refine w.dist_box_near_minimizers_affine_le hNewPrimeSupportValid hConstantLeThreshold (ν := Unit)
    (a := fun i ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate) ?_
    (fun i k μ ↦ (J i.2).le_one k μ) hx hx' hDecompositionEq.1 hDecompositionEq ?_ (fun _ c ↦ outerDigitShift (w.binaryFormBasisPolynomial 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [hLowerEndpointDef]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).prefixAggregate
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ componentModulus := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log componentModulus := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := tileProjectivePair.log_modulus_le_budget
    rw [hT] at hlq
    have hTopPowFourLeG := sc'.scale_le_size_bound
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦
      ht (lift_prefix_eq_middle_add_outer_shift hA hq (w.binaryFormBasisPolynomial 1) (X t))]
    linarith [sc'.mismatch_tolerance_pos]
  · intro P hP
    have hModifiedModulusLower : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact hConvolutionClosed
    exact CombinedDigitReductions.exists_indep_prime_power_digits w (hNewPrimeSupportValid hP)
      hP hModifiedModulusLower hmid hDecompositionEq.1 hind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedEvaluationBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equivariant_foldr_box (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (DigitSampleSpace → modularBasisCoordinates w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E ↦ ((l.map fun i ↦ x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [digit_smul_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem equivariant_combined_evaluation (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) : Eqv fun E ↦ w.boxGaloisLifts J E := by
  unfold ShuktaAnalyticData.boxGaloisLifts finsetBoxFold
  exact equivariant_foldr_box w (fun τ' ↦ (J τ').Y) (fun τ' ↦ (J τ').eqv) _

/-- The pairing of a combined evaluation with a partition of its input is independent of the uniform sample chosen. -/
theorem combined_pairing_eq_of_uniform (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) {X X'} (hX : IsLocallyUniform X) (hX' : IsLocallyUniform X') {Γ : Type} (f : modularBasisCoordinates w.D q → Γ) :
    conePairing (w.boxGaloisLifts J X) (kernelPartitionFiltration w.W (f ∘ X)) = conePairing (w.boxGaloisLifts J X') (kernelPartitionFiltration w.W (f ∘ X')) :=
  Eqv.cone_pairing_eq_joint_moment (x := fun E ↦ w.boxGaloisLifts J E) (y := fun E : DigitSampleSpace → modularBasisCoordinates w.D q ↦ kernelPartitionFiltration w.W (f ∘ E)) (equivariant_combined_evaluation w J)
    (fun g E hE ↦ smul_partitionFiltration g (hE.1.comp f)) hX' hX

/-- The combined evaluation norm is bounded by twice the Galois group cardinality times the square root of the scale. -/
theorem combined_norm_le_card_mul_two_sqrt (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) {X} (hX : IsLocallyUniform X) :
    radialNorm (w.boxGaloisLifts J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold ShuktaAnalyticData.boxGaloisLifts
  refine (ZeroWeightPairingBounds.radial_norm_finset_box_le_sum w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ ↦ ShuktaAnalyticData.HasApproximateProjectivePair.radial_norm_le_support_radius w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A mismatch probability at most the inverse fortieth power gives a Fano bound of twice the inverse tenth power. -/
theorem fano_bound_le_two_inv_pow_ten {T x} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    fanoBound x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have hTargetNonzero : 0 < T := by linarith
  have hTPowFortyOnePos : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (hTPowFortyOnePos ▸ hx)
  have hb := projective_comparison_of_profile_bounds hx0 hx2
  have hTopTimeX : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold fanoBound
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedEvaluationBounds
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {componentModulus : κ → ℕ} [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace IndependentDigitBoxes

theorem cast_val_eq_cast_val_mod_of_dvd {m0 componentModulus q : ℕ} [NeZero componentModulus] (hd : m0 ∣ componentModulus) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod componentModulus)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem truncated_outer_factors_through_prefix {D : Type} [Fintype D] {m0 M v₁ componentModulus q : ℕ} [NeZero componentModulus] (hA : componentModulus = m0 * M * v₁)
    (Y : DigitSampleSpace → modularBasisCoordinates D q) :
    IsDeterminedBy (fun o ↦ truncatedOuterDigits m0 M v₁ componentModulus (Y o)) (fun o ↦ lowerFrameTruncation componentModulus (Y o)) := by
  intro o o' h
  have h' := h
  have hd : m0 ∣ componentModulus := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [truncatedOuterDigits]
  refine Prod.ext (funext fun j ↦ by simp only [h']) (funext fun j ↦ ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [cast_val_eq_cast_val_mod_of_dvd (componentModulus := componentModulus) hd (Y o j), cast_val_eq_cast_val_mod_of_dvd (componentModulus := componentModulus) hd (Y o' j)]
  exact congrArg (fun t : ZMod componentModulus ↦ ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end IndependentDigitBoxes

namespace AuxiliaryPairingBounds

/-- Bounds the distance between the replicated digit convolution and the middle evaluation with outer partition by the two scale errors. -/
theorem dist_replicated_box_middle_eval_le (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : DigitApproximationScales}
    (hs : IsAdjustedPairingScale D a s) (h₁ : IsProfileDropAtAutomorphism s s₁) (hU : IsEnlargedLiftScale w s sU)
    (tileProjectivePair : ∀ α, w.HasApproximateProjectivePair s₁ 1 (componentModulus α) (D.g.intervalBlockDigitProfile (D.iA α) (D.tileEnd α)))
    (JB : ∀ α, w.HasApproximateProjectivePair s D.σ commonModulus ((D.rankProfile α).prefixRankDropProfile (D.iA α)))
    (twistedPrefixPair : ∀ α, w.HasApproximateProjectivePair s D.σ (componentModulus α) ((D.rankProfile α).prefixRankDropProfile (D.iA α)))
    (J : ∀ α, w.GaloisProjectiveLiftFamily s (D.M α) (fun τ' ↦ (galoisIndexedStepBoxes D.σ (D.g.intervalBlockBox (D.iA α) (D.tileEnd α)) ((D.rankProfile α).rankDropPrefixBox (D.iA α)) τ').prefixAggregate))
    (α : κ) (Y : DigitSampleSpace → modularBasisCoordinates w.D commonModulus) (hY : IsLocallyUniform Y) :
    dist ((((tileProjectivePair α).Y (fun o ↦ lowerFrameTruncation (componentModulus α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        kernelPartitionFiltration w.W (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))) ⊞₂ kernelPartitionFiltration w.W (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)))
      (w.boxGaloisLifts (J α) (fun o ↦ middleDigits w.m0 (D.M α) (Y o)) ⊞₂
        kernelPartitionFiltration w.W (fun o ↦ outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.extended_filtered_system_is_dense
  have := ne_zero_base_modulus_of_pairing D
  obtain ⟨-, -, -, -, -, -, -, -, hScaleIntegralRegime⟩ := hs
  obtain ⟨hProjectiveDepthEqOuter, hProjectiveWeightsEqOuter, hInvTBound, hProjectiveErrorFormula, hProjectiveToleranceEqInner, hProjectiveCapacityLower, -, -⟩ := h₁
  obtain ⟨hEnlargedOmegaEq, hBlockTruncationIdentity, hNarrowParts, hUY, hUT, hEnlargedTauEq, -, hBaseDeterminedByBaseLabel, hDimErrorLeEnlarged, hEnlargedTotalErrorLeTenth, hLogRatioLeEnlargedT⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, hAnalyticConstantPowBound⟩ := hScaleIntegralRegime
  obtain ⟨-, -, hScalePowLeBeta, hScalePowLeLo, -⟩ := hW
  have hHundredLeTime := s.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ s.T := by linarith
  have hConstantLeThreshold : w.fieldConstant ≤ s.T := by
    by_cases h : w.fieldConstant ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans hAnalyticConstantPowBound
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hBetaMulScaleGeOne : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) hOneLeScale
  have hTermwiseComparison :=
    (pow_le_pow_right₀ hSummationOrLowerBound (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) hBetaMulScaleGeOne a)
  have hScaleTLtLower : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo := lt_of_le_of_lt hConstantLeThreshold hScaleTLtLower
  have hm0 := w.uniform_field_degree_estimates.clearing_integer_le_constant
  have hA : componentModulus α = w.m0 * D.M α * D.v₁ := by
    rw [D.component_modulus_factorization α]; simp only [ReplicatedDigitPairingData.M, ReplicatedDigitPairingData.N₀]; ring
  have hq := D.full_modulus_eq_component_mul_tail α
  obtain ⟨hUniformPrefixDigits, hUniformTailDigits, hlt⟩ := locally_uniform_pair_iff.1 (uniform_prefix_tail_digits hA hq hY)
  obtain ⟨hUniformMiddleDigits, hUniformSplitOuter, hMiddleIndepSplitOuter⟩ := (locally_uniform_pair_iff (E := fun o ↦ middleDigits w.m0 (D.M α) (Y o))
    (E' := commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))).1
    (uniform_middle_truncated_outer_tail hA hq hY)
  obtain ⟨hUniformTruncatedOuter, -, hct⟩ := locally_uniform_pair_iff.1 hUniformSplitOuter
  have hAN := (tileProjectivePair α).toDigitPatternLiftFamily.replication_bound _ hUniformPrefixDigits
  have hAF := (tileProjectivePair α).toDigitPatternLiftFamily.fix _ hUniformPrefixDigits
  have hBN := (twistedPrefixPair α).toDigitPatternLiftFamily.replication_bound _ hUniformPrefixDigits
  have hAllShearsRealizeBlockSum := (twistedPrefixPair α).toDigitPatternLiftFamily.fix _ hUniformPrefixDigits
  have hPairBoxReplication := (w.toExt.replication_bound_smul_box).2.1 _ _ hAN hBN
  have hPrefixBoxFixed := (Eqv.box (tileProjectivePair α).eqv (twistedPrefixPair α).eqv).idempotent_fixes_image hUniformPrefixDigits
  have hTailPartitionFixed := partitionFiltration_fixed_by_stabilizer (W := w.W) hUniformTailDigits.1
  have hTruncatedOuterFixed := partitionFiltration_fixed_by_stabilizer (W := w.W) hUniformTruncatedOuter.1
  have hTruncatedOuterReplication := partitionFiltration_replication_bound (W := w.W) hUniformTruncatedOuter.1
  have hTruncatedOuterFixedByPrefix := hTruncatedOuterFixed.mono (IndependentDigitBoxes.truncated_outer_factors_through_prefix hA Y)
  have hPrefixBoxOuterReplication := (w.toExt.replication_bound_smul_box).2.1 _ _ hPairBoxReplication hTruncatedOuterReplication
  have hExpLogEquality := (box_product_identities_of_indep hlt hAN hBN hPairBoxReplication hAF hAllShearsRealizeBlockSum (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) hTailPartitionFixed).2.2
  simp only [box_zero_right, box_zero_left] at hExpLogEquality
  have hSecondWitness := (box_product_identities_of_indep hlt hPairBoxReplication hTruncatedOuterReplication hPrefixBoxOuterReplication hPrefixBoxFixed hTruncatedOuterFixedByPrefix hTailPartitionFixed (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2.2
  simp only [box_zero_right] at hSecondWitness
  have hMiddleEvalFixed := (CombinedEvaluationBounds.equivariant_combined_evaluation w (J α)).idempotent_fixes_image hUniformMiddleDigits
  have hMN : IsNonpositiveOnFixedPoints (w.boxGaloisLifts (J α) fun o ↦ middleDigits w.m0 (D.M α) (Y o)) :=
    admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _
      (fun τ' ↦ (J α τ').toDigitPatternLiftFamily.replication_bound _ hUniformMiddleDigits) Finset.univ.toList
  have hTruncatedOuterFixedByPair := hTruncatedOuterFixed.mono (fun o o' h ↦ congrArg Prod.fst h :
    IsDeterminedBy (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o))
      (commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o))))
  have hTailFixedBySplit := hTailPartitionFixed.mono (fun o o' h ↦ congrArg Prod.snd h :
    IsDeterminedBy (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o))
      (commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o))))
  have hCancelScalar := (box_product_identities_of_indep hMiddleIndepSplitOuter hMN ((fun p _ ↦ (cone_pairing_zero_left p).le)) (by rwa [box_zero_right]) hMiddleEvalFixed
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) hTruncatedOuterFixedByPair hTailFixedBySplit).2.2
  simp only [box_zero_right, box_zero_left] at hCancelScalar
  have hk := ker_outer_digits_eq_ker_split_outer (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := commonModulus) hA hq
  have key := fun x y ↦
    Setoid.ext_iff.mp hk x y
  have hPR : IsDeterminedBy (commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))
      (fun o ↦ outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h ↦ (key _ _).1 h
  have hOuterFactorsThroughSplit : IsDeterminedBy (fun o ↦ outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o))) :=
    fun o o' h ↦ (key _ _).2 h
  rw [← (partition_joint_eq_box_of_indep (W := w.W) hct).1, partitionFiltration_eq_of_mutual_factor hPR hOuterFactorsThroughSplit] at hCancelScalar
  have h1 := w.dist_full_prefix_box_tail_le s hConstantLeThreshold hlo (D.full_modulus_eq_component_mul_tail α) (JB α) (twistedPrefixPair α) Y hY
  have h2 := w.dist_prefix_box_middle_le s s₁ sU D.g hProjectiveDepthEqOuter hProjectiveWeightsEqOuter hInvTBound hProjectiveErrorFormula hProjectiveToleranceEqInner hProjectiveCapacityLower hConstantLeThreshold hUT.ge hEnlargedOmegaEq hBlockTruncationIdentity hNarrowParts hUY
    hEnlargedTauEq.le hDimErrorLeEnlarged hEnlargedTotalErrorLeTenth (by rw [hBaseDeterminedByBaseLabel, hUT]) hLogRatioLeEnlargedT D.σ (D.rankProfile α) (D.iA α) (D.tileEnd α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [hEnlargedTauEq]; exact (J α 1).hat) (tileProjectivePair α) (twistedPrefixPair α) (J α) Y hY
  refine (dist_triangle _ ((((tileProjectivePair α).Y fun o ↦ lowerFrameTruncation (componentModulus α) (Y o)) ⊞₂ ((twistedPrefixPair α).Y (fun o ↦ lowerFrameTruncation (componentModulus α) (Y o)) ⊞₂
    kernelPartitionFiltration w.W (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))) ⊞₂ kernelPartitionFiltration w.W (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [hExpLogEquality, hSecondWitness, ← hCancelScalar]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : PrimePowerResidueTower b c)

abbrev TowerLiftFamily (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc : DigitApproximationScales)
    (q : ℕ → ℕ) [∀ k, NeZero (q k)] (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) G₀ e₀ ε₀ :=
  ∀ r k σ, w.DigitPatternLiftFamily sc.ω σ (q k) sc.n (a r σ) G₀ G₀ e₀ sc.τ ε₀

/-- The natural tower level represented by an optional side index, with the empty slot denoting the cut. -/
def levelOfSlot (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

/-- The prefix aggregate of the step profile selected by a tower slot and a Galois automorphism. -/
def profileAtSlot {g : IsScaledIntegral} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ShiftedLatticeFiltration g n G.n τ₀ τ₁ ϑ) k :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i ↦ (C.S (G.n - G.levelOfSlot k i.1) i.2).prefixAggregate

/-- Inserts a value at the cut and uses the supplied tower family on both sides. -/
def familyAtCut k (side : ℕ → DigitSampleSpace → 𝓞 L) (v : DigitSampleSpace → 𝓞 L) :
    Option (Fin k ⊕ Fin (G.n - k)) → DigitSampleSpace → 𝓞 L :=
  fun α ↦ α.elim v fun β ↦ side (G.levelOfSlot k (some β))

open TowerCoordinateSplit in
/-- Obtains a common threshold giving local distance bounds for individual large and small residue replacements. -/
theorem exists_place_bound_for_both_steps (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (p₀ : LiftedFiltration L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.largeHybrid k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.largeHybrid k) (G.has_nontrivial_field_element k)) x' →
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x')) ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.smallHybrid c' k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.smallHybrid c' k) (G.small (G.scaledRTop c') k)) x' →
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x')) ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk ↦ ?_⟩
  let r := G.n - 1 - k
  let σ := stepAutomorphism G.n τ₀ τ₁ r
  let j : Fin (G.n - k) := ⟨0, by omega⟩
  have hj0 : (j : ℕ) = 0 := rfl
  have hr : r < G.n := by dsimp [r]; omega
  have replicateProductEquiv : G.n - G.levelOfSlot k none = r + 1 := by simp only [levelOfSlot, r]; omega
  have hStepIndexFormula : G.n - G.levelOfSlot k (some (.inr j)) = r := by simp only [levelOfSlot, hj0, r]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.place_prime_eq_tower_prime]
  have hApproximationBound : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.base_prime_le_T
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (r) ≤ i → i < C.l (r) + C.Lw (r) →
      (C.S (G.n - G.levelOfSlot k none) (σ)).f i =
        (C.S (G.n - G.levelOfSlot k (some (.inr j))) (σ)).f i + 1 := by
    intro i h1 h2
    rw [replicateProductEquiv, hStepIndexFormula, C.active_profile_step _ hr i, if_pos ⟨h1, h2⟩]
  have hCompanionIdentity : ∀ i, (i < C.l (r) ∨ C.l (r) + C.Lw (r) ≤ i) →
      (C.S (G.n - G.levelOfSlot k none) (σ)).f i =
        (C.S (G.n - G.levelOfSlot k (some (.inr j))) (σ)).f i := by
    intro i h
    rw [replicateProductEquiv, hStepIndexFormula, C.active_profile_step _ hr i, if_neg (by omega), add_zero]
  have hCharacterizingCondition : Real.exp ((C.Lw (r) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.middle_regime_residual _ hr
  have hRemainingInputsUniform : ∀ τ', τ' ≠ σ → ∀ i,
      (C.S (G.n - G.levelOfSlot k none) τ').f i = (C.S (G.n - G.levelOfSlot k (some (.inr j))) τ').f i := by
    intro τ' hτ' i
    rw [replicateProductEquiv, hStepIndexFormula, C.inactive_profile_unchanged _ hr τ' hτ']
  have hTwistedZeroReduces : p₀.1.ι (σ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hQuantityNonneg : ∀ Y : DigitSampleSpace → 𝓞 L, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (G.X k) o ≠ w.liftBasisVariable 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by simp)]
    linarith [sc.mismatch_tolerance_pos]
  have hCutLowHighUniform := uniform_pair_and_remaining_selected G hk
  have hLiftInputLocal :=
    hCutLowHighUniform.1.comp (fun t ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) t.1)
  have hAutomorphicRadixReductionZero : p₀.1.ι (σ • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : σ • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (σ)) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (primeFieldAlgClosure p₀.1.P) (p₀.1.P : ℕ), hF.place_prime_eq_tower_prime]
    exact dvd_pow_self _ (by have := G.one_le_tower_exponent; omega)
  have stepBound := H w sc g hF.scale_capacity_bound p₀ hApproximationBound (Fin k) (Fin (G.n - k)) j hcard (σ)
    (fun i ↦ C.S (G.n - G.levelOfSlot k i.1) i.2) (fun _ _ ↦ C.field_equiv_apply_eq_pow _ _ _) (fun _ _ ↦ C.final_family_le_partition _ _ _)
    (C.l (r)) (C.Lw (r)) hw1 hCompanionIdentity hCharacterizingCondition hRemainingInputsUniform
    (G.inputModulus k) (LowerInputs G k) (UpperInputs G k) (G.X k) (low G k) (high G k)
    (card_lower_inputs_le_exp_T hF k) (card_upper_inputs_le_exp_T hF k) hCutLowHighUniform
  refine ⟨fun x x' hx hx' ↦ ?_, fun c' hc' x x' hx hx' ↦ ?_⟩
  · have hLargeFamilyEqLiftSides : ∀ v : DigitSampleSpace → 𝓞 L, G.familyAtCut k (G.largeHybrid k) v = fun α ↦ α.elim v fun γ ↦ w.liftBasisVariable 1 (largeSideSample G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (lift_large_side_eq_hybrid G hk (.inl a)).symm
      · exact (lift_large_side_eq_hybrid G hk (.inr j)).symm
    have hLargeResidueLocal : Loc (G.has_nontrivial_field_element k) := by
      rw [← G.lift_reduce_large_eq hk.le]
      exact (G.uniform_large_coords hk.le).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1))
    have hLargeStepFailureLe : uniformEventProb (fun o ↦ G.has_nontrivial_field_element k o ≠ w.liftBasisVariable 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.liftBasisVariable 1 (largeSideSample G k (.inr j)) o) ≤ sc.τ / 4 := by
      have e : w.liftBasisVariable 1 (largeSideSample G k (.inr j)) = G.has_nontrivial_field_element (k + 1) := by
        show (fun ω ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (largeSideSample G k (.inr j) ω)) = _
        rw [lift_large_side_eq_hybrid G hk]
        simp only [signedRelRank, Sum.elim_inr, hj0, add_zero, largeHybrid]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.prob_large_step_failure_le hk).trans (dim_div_u_le_tau_quarter hF)
    rw [hLargeFamilyEqLiftSides] at hx hx'
    rw [dist_comm]
    exact stepBound
      (largeSideModulus G k) (largeSideSample G k) (uniform_large_side_sample G hk) (large_side_inl_factors_through_low G hk)
      (large_side_inr_factors_through_high G hk) (fun γ ↦ ⟨scale_lower_bound_le_large_side_modulus hF hk γ, dim_mul_log_large_side_le_T hF hk γ⟩)
      (fun P hP ↦ exists_large_side_digit_reduction hF hk hP) (first_large_side_mul_pow_le_input hF hk j hj0) (dim_mul_log_input_modulus_le_T hF k)
      0 ((G.s : ℕ) : 𝓞 L) hTwistedZeroReduces hAutomorphicRadixReductionZero (log_one_add_house_zero_le_T hF) (log_one_add_house_stride_le_T hF hk)
      (w.liftBasisVariable 1 (G.X k)) (G.has_nontrivial_field_element k) hLiftInputLocal hLargeResidueLocal (hQuantityNonneg _) hLargeStepFailureLe x x' hx hx'
  · have vS : ∀ v : DigitSampleSpace → 𝓞 L, G.familyAtCut k (G.smallHybrid c' k) v =
        fun α ↦ α.elim v fun γ ↦ w.liftBasisVariable 1 (smallSideSample G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (lift_small_side_eq_hybrid G hc' hk (.inl a)).symm
      · exact (lift_small_side_eq_hybrid G hc' hk (.inr j)).symm
    have hShiftVariableLocal : Loc (G.small (G.scaledRTop c') k) := by
      rw [← G.lift_reduce_small_eq hc' hk]
      exact (G.uniform_small_coords hc' hk).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1))
    have hAutomorphicKernelGeneratorReductionZero : p₀.1.ι (σ •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.twisted_pi_reduces_to_zero k hk
      · rw [smul_mul', map_mul, hF.twisted_pi_reduces_to_zero k hk, zero_mul]
    have hSmallStepFailureLe : uniformEventProb (fun o ↦ G.small (G.scaledRTop c') k o ≠ w.liftBasisVariable 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.liftBasisVariable 1 (smallSideSample G c' k (.inr j)) o) ≤
        sc.τ / 4 := by
      have e : w.liftBasisVariable 1 (smallSideSample G c' k (.inr j)) = G.smallHybrid c' k (k + 1) := by
        show (fun ω ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (smallSideSample G c' k (.inr j) ω)) = _
        rw [lift_small_side_eq_hybrid G hc' hk]
        simp only [signedRelRank, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (DigitProbability.uniform_event_prob_mono fun o h ↦ ?_) ((G.prob_small_step_failure_le hc' hk).trans (one_div_u_le_tau_quarter hF))
      by_cases h1 : k + 1 < G.n
      · simp only [smallHybrid, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [smallHybrid,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.scaledRTop c') (k + 1) o = (c' : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (G.R o) := by
          simp only [small, show G.n - (k + 1) = 0 by omega, smallResidueRec, scaledRTop]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact stepBound
      (smallSideModulus G k) (smallSideSample G c' k) (uniform_small_side_sample G hc' hk) (small_side_inl_factors_through_low G c' hk)
      (small_side_inr_factors_through_high G c' hk)
      (fun γ ↦ ⟨scale_lower_bound_le_small_side_modulus hF hk γ, dim_mul_log_small_side_le_T hF hk γ⟩)
      (fun P hP ↦ exists_small_side_digit_reduction hF hc' hk hP) (first_small_side_mul_pow_le_input hF hk j hj0) (dim_mul_log_input_modulus_le_T hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) hTwistedZeroReduces hAutomorphicKernelGeneratorReductionZero (log_one_add_house_zero_le_T hF)
      (log_one_add_house_small_coeff_le_T hF hk hc')
      (w.liftBasisVariable 1 (G.X k)) (G.small (G.scaledRTop c') k) hLiftInputLocal hShiftVariableLocal (hQuantityNonneg _) hSmallStepFailureLe x x' hx hx'

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : IsScaledIntegral} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShiftedLatticeFiltration.bounded_decreasing_prefix_profile (C : ShiftedLatticeFiltration g n R τ₀ τ₁ ϑ) r τ' :
    IsBoundedDecreasingDigitProfile n (C.S r τ').prefixAggregate :=
  (C.S r τ').prefix_aggregate_bounded_decreasing fun i ↦ C.final_family_le_partition r τ' i

theorem _root_.ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShiftedLatticeFiltration.prefix_aggregate_of_zero_steps (C : ShiftedLatticeFiltration g n R τ₀ τ₁ ϑ) τ' :
    (C.S 0 τ').prefixAggregate = 0 := by
  funext m μ
  unfold StepBoxUnion.prefixAggregate
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [C.binary_eq_zero_of_ne_nonzero τ' i, if_neg (by omega)]

section HasApproximateDigitReductions
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

def digitCoordinate r (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem level_of_slot_encode {r} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.levelOfSlot r (G.digitCoordinate r hr j) = j := by
  unfold digitCoordinate
  split_ifs with h1 h2 h3 <;> simp [levelOfSlot] <;> omega

theorem profile_at_encoded_level (C : ShiftedLatticeFiltration g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) j τ' :
    G.profileAtSlot C r (G.digitCoordinate r hr j, τ') = (C.S (G.n - j) τ').prefixAggregate := by
  unfold profileAtSlot
  by_cases hj : j ≤ G.n
  · rw [G.level_of_slot_encode hr hj]
  · have h : G.levelOfSlot r (G.digitCoordinate r hr j) = G.n := by
      unfold digitCoordinate
      split_ifs with h1 h2 h3 <;> simp [levelOfSlot] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem digit_coordinate_eq_iff_copy_eq {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.digitCoordinate r hr i = G.digitCoordinate r hr j) :
    i = j := by
  rw [← G.level_of_slot_encode hr hi, ← G.level_of_slot_encode hr hj, h]

theorem encode_level_of_slot {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.levelOfSlot r α < G.n) :
    G.digitCoordinate r hr (G.levelOfSlot r α) = α := by
  rcases α with _ | a | b
  · simp [levelOfSlot, digitCoordinate]
  · have := a.2
    simp [levelOfSlot, digitCoordinate, a.2]
  · have := b.2
    simp only [levelOfSlot] at hα ⊢
    unfold digitCoordinate
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x ↦ some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

end HasApproximateDigitReductions

theorem lift_family_eval_cast_profile {w : GaloisShuktaAnalysis.ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.DigitPatternLiftFamily ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' ↦ w.DigitPatternLiftFamily ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem card_galois_eq_card_basis (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_basis_index_eq_finrank]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

/-- Combines digit lift families covering the tower levels and Galois labels into an approximate digit reduction at the chosen cut. -/
theorem digit_reduction_of_slot_cover (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n)
    {G₀ e₀ ε₀ : ℝ} (q : ℕ → ℕ) [∀ k, NeZero (q k)]
    (J : ∀ k (σ : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω σ (q k) sc.n (C.S (G.n - k) σ).prefixAggregate G₀ G₀ e₀ sc.τ ε₀)
    (hω : w.HasFiniteSupportBound sc.ω)
    (Z : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (q k)) (hZ : ∀ k < G.n, IsLocallyUniform (Z k))
    (V : Option (Fin r ⊕ Fin (G.n - r)) → DigitSampleSpace → 𝓞 L)
    (hV : ∀ k (hk : k < G.n), V (G.digitCoordinate r hr k) = w.liftBasisVariable 1 (Z k)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogInitialComplexityOverError : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.fieldConstant * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.HasCenteredDigitBoxLift sc (G.profileAtSlot C r) V
      (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun p ↦ (J p.1 p.2).Y (Z p.1)) := by
  classical
  let s := Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))
  have hmem : ∀ i ∈ s, i.1 < G.n := fun _ hi ↦ Finset.mem_range.1 (Finset.mem_product.1 hi).1
  have hε₀ :=
    le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P) ((J 0 1).names (Z 0) (hZ 0 (Nat.zero_lt_of_lt hr)))
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hs1 : 1 ≤ (G.n + 1) * Fintype.card w.D :=
    Nat.mul_pos (Nat.succ_pos _) w.card_basis_index_pos
  let e (i : ℕ × (L ≃ₐ[ℚ] L)) := (G.digitCoordinate r hr i.1, i.2)
  have he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h ↦
    Prod.ext (G.digit_coordinate_eq_iff_copy_eq hr (hmem i hi).le (hmem j hj).le (congrArg Prod.fst h)) (congrArg (fun p ↦ p.2) h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.profileAtSlot C r α = 0 := by
    intro α hα
    by_cases h : G.levelOfSlot r α.1 < G.n
    · exact (hα (G.levelOfSlot r α.1, α.2) (Finset.mem_product.2 ⟨Finset.mem_range.2 h, Finset.mem_univ _⟩)
        (Prod.ext (G.encode_level_of_slot hr α.1 h) rfl)).elim
    · show (C.S (G.n - G.levelOfSlot r α.1) α.2).prefixAggregate = 0
      rw [show G.n - G.levelOfSlot r α.1 = 0 by omega]
      exact C.prefix_aggregate_of_zero_steps _
  have ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (G.profileAtSlot C r α) := fun α ↦ C.bounded_decreasing_prefix_profile _ _
  let J' (i : ℕ × (L ≃ₐ[ℚ] L)) : w.DigitPatternLiftFamily sc.ω i.2 (q i.1) sc.n (G.profileAtSlot C r (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    cast (congrArg (fun a ↦ w.DigitPatternLiftFamily sc.ω i.2 (q i.1) sc.n a G₀ G₀ e₀ sc.τ ε₀)
      (G.profile_at_encoded_level C hr i.1 i.2).symm) (J i.1 i.2)
  have hY (i) : (J' i).Y = (J i.1 i.2).Y := lift_family_eval_cast_profile (G.profile_at_encoded_level C hr i.1 i.2).symm _
  have key := w.near_minimizer_of_digit_lift_box_sum (sc := sc) s hcard hs1 e he (G.profileAtSlot C r) ha0 ha J' hω hε₀
    (fun i ↦ Z i.1) (fun i hi ↦ hZ i.1 (hmem i hi)) V (fun i hi ↦ hV i.1 (hmem i hi))
    he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ hLogInitialComplexityOverError
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : IsScaledIntegral} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section HybridReindexing
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The family using original lifted tower inputs below a threshold and the supplied replacement values from that threshold onward. -/
def spliceTowerValues (v : ℕ → DigitSampleSpace → 𝓞 L) (h j : ℕ) : DigitSampleSpace → 𝓞 L := if j < h then fun o ↦ liftModularBasisVector b (G.X j o) else v j

/-- Encoding a tower level recovers the corresponding spliced value at either endpoint of a single replacement step. -/
theorem family_at_cut_encode_eq_splice v {r} hr {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j}
    (hj : j ≤ G.n) : G.familyAtCut r (G.spliceTowerValues v r) (G.spliceTowerValues v h r) (G.digitCoordinate r hr j) = G.spliceTowerValues v h j := by
  unfold digitCoordinate
  split_ifs with a1 a2 a3
  · simp only [familyAtCut, Option.elim, levelOfSlot, spliceTowerValues, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.spliceTowerValues v r (r + 1 + (j - r - 1)) = G.spliceTowerValues v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold spliceTowerValues
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end HybridReindexing

/-- Telescopes local distance bounds for individual replacements to compare the full replacement evaluation with the original tower evaluation. -/
theorem place_dist_le_of_tower_step_bounds (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : LiftedFiltration L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → DigitSampleSpace → 𝓞 L) (optionModulus : ℕ → ℕ) [∀ j, NeZero (optionModulus j)]
    (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (replacementLiftFamily : TowerLiftFamily w sc optionModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (hu : ∀ j < G.n, IsLocallyUniform fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o))
    (hiv : ∀ j < G.n, w.liftBasisVariable 1 (fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o)) = v j)
    (hPlaceSingleStep : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (v k)) x' →
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x')) ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦
        (replacementLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus levelTwist.1) (v levelTwist.1 o)))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.binaryFormBasisPolynomial 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have hTowerHeightRealNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have hSummationOrLowerBound : 1 ≤ sc.T := by nlinarith
  have hω := hF.scale_capacity_bound.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with hCardNatPos | hnpos
  · simp [inputEvaluation, hCardNatPos, finsetBoxFold]
  let q (input : Bool) (k : ℕ) := if input then G.inputModulus k else optionModulus k
  haveI (input : Bool) (k : ℕ) : NeZero (q input k) := by
    cases input <;> dsimp [q] <;> infer_instance
  let J (input : Bool) (k : ℕ) (σ : L ≃ₐ[ℚ] L) :
      w.DigitPatternLiftFamily sc.ω σ (q input k) sc.n (C.S (G.n - k) σ).prefixAggregate G₀ G₀ e₀ sc.τ ε₀ :=
    match input with
    | true => inputLiftFamily (G.n - k) k σ
    | false => replacementLiftFamily (G.n - k) k σ
  let Z (input : Bool) (k : ℕ) : DigitSampleSpace → modularBasisCoordinates w.D (q input k) :=
    match input with
    | true => G.X k
    | false => fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus k) (v k o)
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let Q (h : ℕ) := finsetBoxFold s fun p ↦ (J (decide (p.1 < h)) p.1 p.2).Y (Z (decide (p.1 < h)) p.1)
  have hmem : ∀ p ∈ s, p.1 < G.n := fun _ hp ↦ Finset.mem_range.1 (Finset.mem_product.1 hp).1
  have hSplice : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C r) (G.familyAtCut r (G.spliceTowerValues v r) (G.spliceTowerValues v h r)) (Q h) := by
    intro r hr h h1 h2
    refine digit_reduction_of_slot_cover w G C hr (fun k ↦ q (decide (k < h)) k)
      (fun k σ ↦ J (decide (k < h)) k σ) hω (fun k ↦ Z (decide (k < h)) k)
      ?_ _ ?_ hF.lift_error_pos hF.share hF.total_lift_error_le_scale hF.one_le_lift_capacity
      hF.log_lift_ratio_le_T hN hF.lift_capacity_le_scale
    · intro k hk
      have hUniform (input : Bool) : IsLocallyUniform (Z input k) := by
        cases input
        · exact hu k hk
        · exact G.uniform_input_marginal hk
      exact hUniform _
    · intro k hk
      rw [G.family_at_cut_encode_eq_splice v hr h1 h2 hk.le]
      have hLift (input : Bool) :
          (if input then w.liftBasisVariable 1 (G.X k) else v k) = w.liftBasisVariable 1 (Z input k) := by
        cases input
        · exact (hiv k hk).symm
        · rfl
      simpa only [spliceTowerValues, decide_eq_true_eq] using hLift (decide (k < h))
  let f (h : ℕ) := (w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • Q h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    apply hPlaceSingleStep k hk
    · simpa only [spliceTowerValues, ite_eq_left (Nat.lt_succ_self k)] using hSplice k hk (k + 1) (Nat.le_succ _) le_rfl
    · simpa only [spliceTowerValues, ite_eq_right (lt_irrefl k)] using hSplice k hk k le_rfl (Nat.le_succ _)
  have h0 : Q 0 = (finsetBoxFold s fun p ↦ (replacementLiftFamily (G.n - p.1) p.1 p.2).Y
      fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus p.1) (v p.1 o)) := by
    apply finset_box_fold_congr_on
    intro p hp
    exact congrArg (fun input ↦ (J input p.1 p.2).Y (Z input p.1)) (decide_eq_false (Nat.not_lt_zero _))
  have hn : Q G.n = G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily := by
    apply finset_box_fold_congr_on
    intro p hp
    exact congrArg (fun input ↦ (J input p.1 p.2).Y (Z input p.1)) (decide_eq_true (hmem p hp))
  have hb := (dist_le_range_sum_dist f G.n).trans (Finset.sum_le_sum fun i hi ↦ step i (Finset.mem_range.1 hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc] at hb
  unfold f at hb
  rw [hn, h0] at hb
  exact hb

/-- The box sum of the tower evaluations admits the approximate reductions prescribed by the step profiles. -/
private theorem digit_reduction_tower_box_sum (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : LiftedFiltration L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (q : ℕ → ℕ) [∀ k, NeZero (q k)]
    (liftFamily : TowerLiftFamily w sc q (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (Z : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (q k)) (integerNodeProjectiveConv : ∀ k < G.n, IsLocallyUniform (Z k)) (V : Fin G.n → DigitSampleSpace → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.liftBasisVariable 1 (Z k)) :
    w.HasCenteredDigitBoxLift sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) ↦ (C.S (G.n - i.1) i.2).prefixAggregate) V
      (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (liftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (Z levelTwist.1)) := by
  classical
  have hε₀ := le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P)
    ((liftFamily (G.n - 0) 0 1).names (Z 0) (integerNodeProjectiveConv 0 hnpos))
  have hDenominatorCondition : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hTAddOneLeExpT : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i ↦ (C.S (G.n - i.1) i.2).prefixAggregate
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun levelTwist ↦ (if h : levelTwist.1 < G.n then ⟨levelTwist.1, h⟩ else ⟨0, hnpos⟩, levelTwist.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi ↦ Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω (e i).2 (q i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i ↦ liftFamily (G.n - ((e i).1 : ℕ)) i.1 i.2
  have hPointwiseRewrite : (finsetBoxFold s fun i ↦ (J i).Y (Z i.1)) =
      finsetBoxFold s fun levelTwist ↦ (liftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (Z levelTwist.1) := by
    refine finset_box_fold_congr_on fun i hi ↦ ?_
    obtain ⟨k, τ'⟩ := i
    show (liftFamily (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α) := fun α ↦ C.bounded_decreasing_prefix_profile _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_basis_index_pos.ne')
  have hZ' := fun i hi ↦ integerNodeProjectiveConv i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.liftBasisVariable 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have hTowerCardBound := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.total_lift_error_le_scale]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hTowerCardBound, hTAddOneLeExpT, hDenominatorCondition]
  have h4 : 50 * w.fieldConstant * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.lift_capacity_le_scale]
  have key := w.near_minimizer_of_digit_lift_box_sum (sc := sc) (q := fun i ↦ q i.1) s hcard hN1 e hinj a ha0 ha J
    hF.scale_capacity_bound.2.2.1.2.1 hε₀ (fun i ↦ Z i.1) hZ' V hV' hF.lift_error_pos h1 h2 hF.one_le_lift_capacity hF.log_lift_ratio_le_T h3 h4
  rw [hPointwiseRewrite] at key
  exact key

/-- Bounds the distance from the transformed input evaluation to the small residue evaluation by twenty times the scale error. -/
theorem dist_shifted_input_small_eval_le (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : LiftedFiltration L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (γ γ₀ : DigitRenamingGroup)
    (hγ : ∀ k < G.n, renameDigits γ (G.X k) = w.translateBasisVariable 1 (G.X k) fun o ↦ G.suffixProduct k * w.liftBasisVariable 1 G.R o)
    (hDoubleShiftFailureLe : ∀ k < G.n, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (renameDigits γ₀ (w.translateBasisVariable 1 (G.X k) fun o ↦ G.suffixProduct k * w.liftBasisVariable 1 G.R o)) o ≠
      G.small (w.liftBasisVariable 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (inputLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (renameDigits γ₀ (renameDigits γ (G.X levelTwist.1))))
      (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦
        (inputLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus levelTwist.1) (G.small (G.scaledRTop 1) levelTwist.1 o)) ≤
      20 * sc.e := by
  classical
  have hω := hF.scale_capacity_bound.2.2.1.2.1
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_basis_index
  have data_const_le_T := hDerivedBoundOrVanishing.trans w.card_basis_index_le_field_constant
  have hc : w.fieldConstant ≤ sc.T := by
    have hAuxiliaryNumericBound := hF.scale_capacity_bound.2.2.2
    have : w.fieldConstant ≤ w.fieldConstant ^ 10 := le_self_pow₀ data_const_le_T (by norm_num)
    linarith
  have hScaledRTopOne : G.scaledRTop 1 = w.liftBasisVariable 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hFirstEvalReduction := digit_reduction_tower_box_sum w G C hF hnpos G.inputModulus inputLiftFamily (fun k ↦ renameDigits γ₀ (renameDigits γ (G.X k)))
    (fun k hk ↦ ((G.uniform_input_marginal hk).renameDigits γ).renameDigits γ₀) (fun α ↦ w.liftBasisVariable 1 (renameDigits γ₀ (renameDigits γ (G.X α)))) (fun α ↦ rfl)
  have hSecondEvalReduction := digit_reduction_tower_box_sum w G C hF hnpos G.inputModulus inputLiftFamily (fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus k) (G.small (G.scaledRTop 1) k o))
    (fun k hk ↦ G.uniform_small_coords (Or.inr rfl) hk) (fun α ↦ G.small (G.scaledRTop 1) α)
    (fun α ↦ (G.lift_reduce_small_eq (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have hEightHeightDimLeTauU := (div_le_iff₀ hu).1 hF.tower_carry_error_le_tau
  have hτ1 := LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc
  refine GaloisShuktaAnalysis.ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w hFirstEvalReduction hSecondEvalReduction hω hc (fun α ↦ ?_) (fun P hP ↦ ?_)
  · have h := hDoubleShiftFailureLe α α.2
    rw [← hγ α α.2, ← hScaledRTopOne] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have hSelectedWitnessCondition := hω hP
    have hQR : (0 : ℝ) < (G.rModulus : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.rModulus)
    have hRModulusLeBaseReal := TowerCoordinateSplit.OmittedLevelReductions.coe_r_modulus_le_base G
    have hh := hF.prime_power_error_le_tau_eighth P hP
    have hPrimePowerComparison : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) := by positivity
      have hCardNatPos : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have hGroupedBoxOrProfile : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.rModulus : ℝ) := by
        have h' := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans hRModulusLeBaseReal
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.inputModulus α := fun α ↦ Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have hCoordinateUniformOrCase : IsLocallyUniform fun o (α : Fin G.n) ↦ G.X α o := by
      have h0 := G.unitIntervalMeasure.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions hSelectedWitnessCondition sc.n (q := fun α : Fin G.n ↦ G.inputModulus α) G.B₀ hGroupedBoxOrProfile hBN
      (fun α ↦ renameDigits γ₀ (renameDigits γ (G.X α))) ((hCoordinateUniformOrCase.renameDigits γ).renameDigits γ₀)
    have hRequiredEstimate : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 := hQR.trans_le hRModulusLeBaseReal
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR hRModulusLeBaseReal
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.mismatch_tolerance_pos]
    exact ⟨E, hE.1, fun α τ' ↦ (hE.2 α τ').trans hRequiredEstimate⟩

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_scaled_centered_lift_le (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) p (t : ℝ≥0) (x y : w.W.M.F) :
    dist ((w.toPlaceEmbedding p).centeredFiltrationLift (t • x)) ((w.toPlaceEmbedding p).centeredFiltrationLift (t • y)) ≤
      (t : ℝ) * dist x y := by
  refine ((w.toPlaceEmbedding p).centered_lift_metric_and_slope _ _).1.trans
    ((ValuedFiltration.centered_dist_le_dist (w.toPlaceEmbedding p).total_valuation_eq_one _ _).trans_eq ?_)
  rw [dist_scale_cone_points]

/-- Bounds the displacements from the input evaluation caused by large residue replacement or a tower translation. -/
theorem place_dist_large_and_shifted_inputs_le (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral)
    (p₀ : LiftedFiltration L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀),
    (∀ (largeLiftFamily : TowerLiftFamily w sc G.M (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀),
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.largeEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily))
          ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
        G.n * g.β / sc.T) ∧
    ∀ (γ : DigitRenamingGroup),
      (∀ k < G.n, renameDigits γ (G.X k) = w.translateBasisVariable 1 (G.X k) fun o ↦ G.suffixProduct k * w.liftBasisVariable 1 G.R o) →
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (γ • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)))
          ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := exists_place_bound_for_both_steps hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF inputLiftFamily ↦ ⟨?_, ?_⟩⟩
  · intro largeLiftFamily
    exact place_dist_le_of_tower_step_bounds w G C hF G.has_nontrivial_field_element G.M inputLiftFamily largeLiftFamily
      (fun j hj ↦ G.uniform_large_coords hj.le) (fun j hj ↦ G.lift_reduce_large_eq hj.le)
      (fun k hk ↦ (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)
  · intro γ hγ
    classical
    rcases Nat.eq_zero_or_pos G.n with hCardNatPos | hnpos
    · have h0 : G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily = 0 := by simp [inputEvaluation, hCardNatPos, finsetBoxFold]
      rw [h0, digit_smul_zero]
      simp [hCardNatPos]
    obtain ⟨γ₀, hActionToZeroTop, -, -, -, hShiftRFailureLe⟩ := G.exists_action_realizing_small_residues
    let ν : w.W.M.F → (w.toPlaceEmbedding p₀).T.toShiftedLatticeSystem.X := fun y ↦ (w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • y)
    have hPlaceActionEq : ∀ (h : DigitRenamingGroup) (y : w.W.M.F), ν (h • y) = (w.localSubspaceAction p₀).actSpacePt h (ν y) := by
      intro h y
      dsimp only [ν]
      rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, ← FilteredSubspaceSystem.filtration_action_nnreal_smul]
      exact w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p₀ h (g.β.toNNReal • y)
    let x₀ := G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily
    let indices := Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))
    let J (i : ℕ × (L ≃ₐ[ℚ] L)) := inputLiftFamily (G.n - i.1) i.1 i.2
    let smallEval (c' : ℤ) := finsetBoxFold indices fun i ↦
      (J i).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus i.1) (G.small (G.scaledRTop c') i.1 o)
    let P₁ := finsetBoxFold indices fun i ↦ (J i).Y (renameDigits γ₀ (renameDigits γ (G.X i.1)))
    have hmem : ∀ i ∈ indices, i.1 < G.n := fun _ hi ↦ Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have hTopMomentZero : G.small (G.scaledRTop 0) = G.small (fun _ ↦ 0) := by
      congr 1
      funext o
      simp [scaledRTop]
    have hAuxiliaryCardBound : γ₀ • x₀ = (smallEval 0) := by
      show γ₀ • finsetBoxFold _ _ = _
      rw [smul_finset_box_fold]
      refine finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ ?_
      have hk' := hmem levelTwist hTagWidthCapacity
      rw [(J levelTwist).eqv γ₀ (G.X levelTwist.1) (G.uniform_input_marginal hk'), hActionToZeroTop levelTwist.1 hk', hTopMomentZero]
    have hP₁ : γ₀ • γ • x₀ = P₁ := by
      show γ₀ • γ • finsetBoxFold _ _ = _
      rw [smul_finset_box_fold, smul_finset_box_fold]
      refine finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ ?_
      have hu := G.uniform_input_marginal (hmem levelTwist hTagWidthCapacity)
      rw [(J levelTwist).eqv γ (G.X levelTwist.1) hu, (J levelTwist).eqv γ₀ _ (hu.renameDigits γ)]
    have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν (smallEval 0)) := by
      rw [← hP₁, ← hAuxiliaryCardBound, hPlaceActionEq γ₀ (γ • x₀), hPlaceActionEq γ₀ x₀]
      exact (((w.localSubspaceAction p₀).actSpacePt_isometry γ₀).dist_eq _ _).symm
    have hScaledPairingBound : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        dist (ν (smallEval c')) (ν x₀) ≤ G.n * g.β / sc.T := by
      intro c' hc'
      let v : ℕ → DigitSampleSpace → 𝓞 L := fun j ↦
        if j = G.n then fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (G.R o) else G.small (G.scaledRTop c') j
      have statusFlagWeight : ∀ j < G.n, v j = G.small (G.scaledRTop c') j := fun j hj ↦ if_neg (by omega)
      have key := place_dist_le_of_tower_step_bounds w G C hF v G.inputModulus inputLiftFamily inputLiftFamily
        (fun j hj ↦ by rw [statusFlagWeight j hj]; exact G.uniform_small_coords hc' hj)
        (fun j hj ↦ by rw [statusFlagWeight j hj]; exact G.lift_reduce_small_eq hc' hj)
        (fun k hk x x' h1 h2 ↦ (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
          (by rw [statusFlagWeight k hk] at h2; exact h2))
      rwa [finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ by
        rw [statusFlagWeight levelTwist.1 (hmem levelTwist hTagWidthCapacity)]] at key
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
    have hShiftRFailureDimBound : ∀ k < G.n, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (renameDigits γ₀ (w.translateBasisVariable 1 (G.X k) fun o ↦ G.suffixProduct k * w.liftBasisVariable 1 G.R o)) o ≠
        G.small (w.liftBasisVariable 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
      intro k hk
      refine (hShiftRFailureLe k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have : (0 : ℝ) ≤ 2 * G.n := by positivity
      nlinarith
    have hReferenceCharacterization : dist (ν P₁) (ν (smallEval 1)) ≤ g.β * (20 * sc.e) := by
      have h := dist_scaled_centered_lift_le w p₀ g.β.toNNReal P₁ (smallEval 1)
      rw [Real.coe_toNNReal _ g.base_scale_pos.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (dist_shifted_input_small_eval_le w G C hF hnpos inputLiftFamily γ γ₀ hγ hShiftRFailureDimBound) g.base_scale_pos.le)
    have h1 := hScaledPairingBound 1 (Or.inr rfl)
    have h0 := hScaledPairingBound 0 (Or.inl rfl)
    have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
    have he := sc.entropy_drop_pos.le
    have hTowerBetaNonneg := g.base_scale_pos.le
    calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν (smallEval 0)) := iso
      _ ≤ dist (ν P₁) (ν (smallEval 1)) + dist (ν (smallEval 1)) (ν x₀) + dist (ν x₀) (ν (smallEval 0)) := dist_triangle4 _ _ _ _
      _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
          rw [dist_comm (ν x₀) (ν (smallEval 0))]
          gcongr
      _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
          have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he hTowerBetaNonneg]
          have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
          linarith

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DisjointLiftBlocks
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem div_error_cube_le_lambda (sc : DigitApproximationScales) {X} (hQuantityNonneg : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.hundred_le_scale
  have hep := sc.entropy_drop_pos
  have hG := hT.trans sc.scale_le_size_bound
  have h1 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (sc.error_le_scale_bound.trans (by rw [div_le_one] <;> linarith))
  have h3 := pow_nonneg hep.le 3
  refine le_trans ?_ ((div_pow _ _ _).ge.trans sc.weight_normalizer_ge_error_ratio)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 := mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 6) h3
  linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hQuantityNonneg h3), mul_le_mul_of_nonneg_right hX h3, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hG 14) h6]

set_option maxHeartbeats 800000 in
/-- Combines two disjoint blocks of digit pattern lifts into an approximate reduction for a profile supported on their images. -/
theorem digit_reduction_of_two_disjoint_blocks (w : ShuktaAnalyticData L) {sc} {ν} [Fintype ν] [DecidableEq ν] {ι₁ ι₂}
    (s₁ : Finset ι₁) s₂ {N} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (hBlockImagesDisjoint : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.DigitPatternLiftFamily sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.DigitPatternLiftFamily sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.HasFiniteSupportBound sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, DigitSampleSpace → modularBasisCoordinates w.D (q₁ i)) (hOtherSupportCondition : ∀ i ∈ s₁, IsLocallyUniform (Z₁ i))
    (Z₂ : ∀ j, DigitSampleSpace → modularBasisCoordinates w.D (q₂ j)) (hZ2Def : ∀ j ∈ s₂, IsLocallyUniform (Z₂ j)) (V : ν → DigitSampleSpace → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.liftBasisVariable 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.liftBasisVariable 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (hBasisEmbeddingOrPos : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogInitialComplexityOverError : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.fieldConstant * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.HasCenteredDigitBoxLift sc a V ((finsetBoxFold s₁ fun i ↦ (J₁ i).Y (Z₁ i)) ⊞₂ finsetBoxFold s₂ fun j ↦ (J₂ j).Y (Z₂ j)) := by
  rename_i h _ _
  clear h
  classical
  have hT := sc.hundred_le_scale
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hc1 := hd1.trans hdc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNe := le_mul_of_one_le_left he₀.le hN1
  have hA : w.fieldConstant * N ^ 2 * sc.T ≤ w.fieldConstant * (N + 2) ^ 2 * sc.T := by gcongr; linarith
  have hK : 2500 * (w.fieldConstant * N ^ 2 * sc.T * G₀) ≤ sc.G := by
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ G₀), mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 (by nlinarith)) (by linarith) : 1 ≤ w.fieldConstant * (N + 2) ^ 2 * sc.T) two_ne_zero) (by positivity : (0 : ℝ) ≤ G₀)]
  have hX : 1 ≤ w.fieldConstant * N * sc.T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hN1) (by linarith)
  have hY := one_le_mul_of_one_le_of_one_le hN1 hG₀
  have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ N * G₀) hX
  have := le_mul_of_one_le_right (by positivity : 0 ≤ w.fieldConstant * N * sc.T) hY
  have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N) hG₀
  have := le_mul_of_one_le_right (by positivity : 0 ≤ w.fieldConstant * N * sc.T * G₀) hN1
  have := le_mul_of_one_le_right (by positivity : 0 ≤ w.fieldConstant) (one_le_mul_of_one_le_of_one_le hN1 (by linarith : 1 ≤ sc.T))
  have hL0 : 0 ≤ Real.log (2 * (N * (G₀ + 2)) / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL1 : Real.log (2 * (N * (G₀ + 2)) / e₀) ≤ 3 * sc.T := by
    calc _ ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log (by positivity) (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) he₀.le)
      _ ≤ 3 * sc.T := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), (Real.log_le_iff_le_exp (by positivity)).2 hN']
  have hM0 : 0 ≤ Real.log (2 * (2 * (2 * (N * (G₀ + 2)) + 2)) / (20 * N * e₀)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hM1 : Real.log (2 * (2 * (2 * (N * (G₀ + 2)) + 2)) / (20 * N * e₀)) ≤ 2 * sc.T := by
    calc _ ≤ Real.log (2 * (G₀ / e₀)) := Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).2 (by rw [show 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) by field_simp; ring]; linarith))
      _ ≤ 2 * sc.T := by rw [Real.log_mul (by norm_num) (by positivity)]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : (N : ℝ) * (G₀ + 2) ≤ 3 * N * G₀) hL1 hL0 (by positivity)) (by positivity : 0 ≤ w.fieldConstant * N)
  have := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : 2 * (2 * ((N : ℝ) * (G₀ + 2)) + 2) ≤ 16 * N * G₀) hM1 hM0 (by positivity)) (by positivity : 0 ≤ w.fieldConstant * 2)
  have hG0 : 0 ≤ sc.G := by linarith
  have blockApprox {ι : Type} (s : Finset ι) (hs : s.card ≤ N) (x : ι → w.W.M.F)
      (hm : ∀ i ∈ s, (x i).slopeMoment = 0) (hx : ∀ i ∈ s, w.HasNearbyRationalFiltration (x i) G₀ G₀ e₀) :=
    w.nearby_rat_and_reduction_weighted_sum s hs hN x (fun _ ↦ 1) sc.ω hω hm hx (fun _ _ ↦ le_rfl)
      hG₀ (by linarith) he₀ (by linarith) (he₁ := by positivity) (e₁ := sc.e / 6) rfl
      (div_error_cube_le_lambda sc (by positivity) (by
        calc _ ≤ sc.G * (8 * sc.G * sc.G ^ 3 * sc.G) := by gcongr <;> linarith
          _ ≤ _ := by linarith [pow_nonneg hG0 6]))
  have hMean₁ i hi := ((J₁ i).replication_bound _ (hOtherSupportCondition i hi)).slopeMoment
  have hMean₂ i hi := ((J₂ i).replication_bound _ (hZ2Def i hi)).slopeMoment
  obtain ⟨hFirstBlockApprox, hFirstBlockExceptional⟩ := blockApprox s₁ (by omega) _
    hMean₁ (fun i hi ↦ (J₁ i).approx _ (hOtherSupportCondition i hi))
  obtain ⟨hSecondBlockApprox, hSecondBlockExceptional⟩ := blockApprox s₂ (by omega) _
    hMean₂ (fun i hi ↦ (J₂ i).approx _ (hZ2Def i hi))
  simp only [one_smul] at hFirstBlockApprox hFirstBlockExceptional hSecondBlockApprox hSecondBlockExceptional
  have hm₁ := w.special_fiber_digit_sum_reindex s₁ _ hMean₁
  have hm₂ := w.special_fiber_digit_sum_reindex s₂ _ hMean₂
  set x₁ := finsetBoxFold s₁ fun i ↦ (J₁ i).Y (Z₁ i)
  set x₂ := finsetBoxFold s₂ fun j ↦ (J₂ j).Y (Z₂ j)
  obtain ⟨hBaseWeightsAdmissible, hRoutedLoadDescription⟩ := w.nearby_rat_and_reduction_weighted_sum Finset.univ (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] _ _ hω (fun k _ ↦ by fin_cases k; exacts [hm₁, hm₂]) (Fin.forall_fin_two.2 ⟨fun _ ↦ hFirstBlockApprox, fun _ ↦ hSecondBlockApprox⟩)
    (fun _ _ ↦ le_rfl) (by linarith) (by positivity) (by positivity) (by linarith) (by positivity) rfl (div_error_cube_le_lambda sc (by positivity) (by
      push_cast
      calc _ ≤ sc.G * (8 * sc.G * 2 ^ 3 * sc.G) := by gcongr <;> linarith
        _ ≤ _ := by nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ sc.G) (by norm_num : 3 ≤ 6), pow_nonneg hG0 6]))
  simp only [one_smul] at *
  have hConvolutionClosed := FiniteDigitModels.finset_box_fold_split_two ![x₁, x₂]
  rw [hConvolutionClosed] at hBaseWeightsAdmissible
  refine ⟨?_, ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hBaseWeightsAdmissible (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.special_fiber_digit_sum_reindex Finset.univ ![x₁, x₂]
      (fun k _ ↦ by fin_cases k; exacts [hm₁, hm₂])
    rwa [hConvolutionClosed] at h
  have hFirstExceptionalSum := PrimeWeightDistribution.exceptional_weight_finset_forall _ s₁ _ _ fun i hi ↦ (J₁ i).names (Z₁ i) (hOtherSupportCondition i hi)
  have hSecondExceptionalSum := PrimeWeightDistribution.exceptional_weight_finset_forall _ s₂ _ _ fun j hj ↦ (J₂ j).names (Z₂ j) (hZ2Def j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at hFirstExceptionalSum hSecondExceptionalSum
  have hcs : (s₁.card + s₂.card : ℝ) ≤ N := by exact_mod_cast hs
  refine ((hFirstExceptionalSum.exceptional_bound_of_comparison _ hSecondExceptionalSum).exceptional_bound_of_comparison _ ((hFirstBlockExceptional.exceptional_bound_of_comparison _ hSecondBlockExceptional).exceptional_bound_of_comparison _ hRoutedLoadDescription)).mono _ (by linarith [mul_le_mul_of_nonneg_right hcs hε₀]) ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  let clip {ι : Type} (s : Finset ι) (e : ι → ν × (L ≃ₐ[ℚ] L)) :=
    fun α ↦ if ∃ i ∈ s, e i = α then a α else 0
  let a₁ := clip s₁ e₁
  let a₂ := clip s₂ e₂
  have hclip {ι : Type} (s : Finset ι) (e : ι → ν × (L ≃ₐ[ℚ] L)) (α) :
      IsBoundedDecreasingDigitProfile sc.n (clip s e α) := by
    unfold clip
    split
    · exact ha α
    · exact Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _
  have hsplit : a = a₁ + a₂ := funext fun α ↦ by
    simp only [a₁, a₂, clip, Pi.add_apply]
    split_ifs with h1 h2 h2
    · obtain ⟨i, hi, rfl⟩ := h1
      obtain ⟨j, hj, h⟩ := h2
      exact (hBlockImagesDisjoint i hi j hj h.symm).elim
    · simp
    · simp
    · push_neg at h1 h2
      simp [ha0 α h1 h2]
  have hFiberBoxSumSplit : (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) =
      (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a₁ i) (E i)) ⊞₂
        finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · rw [hsplit]; exact ShuktaAnalyticData.assemble_digit_box_add w.toRationalShuktaData P h7 (hclip s₁ e₁) (hclip s₂ e₂) hE.1
    · have hz : ∀ b : _ → _, (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (b i) (E i)) = 0 := fun b ↦
        FiniteDigitModels.filtration_convolution_eq_zero fun i _ ↦ by simp [ShuktaAnalyticData.specialFiberDigitFiltration, h7]
      rw [hz, hz, hz, box_zero_right]
  let fiber i := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)
  have hFiber {ι : Type} (s : Finset ι) (e : ι → ν × (L ≃ₐ[ℚ] L))
      (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) :
      (finsetBoxFold s (fiber ∘ e)) =
        finsetBoxFold Finset.univ (fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (clip s e i) (E i)) :=
    (FiniteDigitModels.finset_box_fold_congr_on fun i hi ↦ by simp only [Function.comp_apply, fiber, clip, ite_eq_left (show ∃ j ∈ s, e j = e i from ⟨i, hi, rfl⟩)]).trans
      (w.special_fiber_box_sum_eq_full P sc.n (clip s e) (hclip s e) E hE.1 s e he fun α hα ↦
        ite_eq_right (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  set T₁ := finsetBoxFold s₁ (fiber ∘ e₁)
  set T₂ := finsetBoxFold s₂ (fiber ∘ e₂)
  have hd₁ : dist (w.reducedSubspaceHom P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ :=
    (dist_triangle _ _ _).trans (add_le_add hp₁ ((dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi ↦
      hn₁ i hi _ (CombinedDigitReductions.residue_family_coordinate w hE (e₁ i) (Z₁ i) (hV₁ i hi))).trans_eq (nsmul_eq_mul _ _))))
  have hd₂ : dist (w.reducedSubspaceHom P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ :=
    (dist_triangle _ _ _).trans (add_le_add hp₂ ((dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
      hn₂ j hj _ (CombinedDigitReductions.residue_family_coordinate w hE (e₂ j) (Z₂ j) (hV₂ j hj))).trans_eq (nsmul_eq_mul _ _))))
  have hfin : (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [hFiberBoxSumSplit, ← hFiber s₁ e₁ he₁, ← hFiber s₂ e₂ he₂]
  exact (congrArg (dist _) hfin).trans_le ((dist_triangle _ _ _).trans ((add_le_add (by rw [hConvolutionClosed, FiniteDigitModels.finset_box_fold_split_two] at hp; push_cast at hp; exact hp : _ ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6) (dist_box_le_sum_dist (w.reducedSubspaceHom P x₁) (w.reducedSubspaceHom P x₂) T₁ _)).trans (by linarith [mul_le_mul_of_nonneg_right hcs he₀.le])))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DisjointLiftBlocks
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis ShuktaAnalysis.Field.PrimePowerResidueTower

namespace AuxiliaryConstraintCoordinates

theorem uniform_congr_fintype {Γ : Type} {i₁ i₂ : Fintype Γ} {E} (h : @IsLocallyUniform Γ i₁ E) : @IsLocallyUniform Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem uniform_const_family_of_singleton {κ A} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : DigitSampleSpace → A} (hX : IsLocallyUniform X) : IsLocallyUniform (fun o (_ : κ) ↦ X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ ↦ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hφ : Function.Surjective φ := fun y ↦ ⟨y k₀, funext fun k ↦ by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (equal_fiber_sizes_of_surjective_add_hom φ hφ)

/-- The additive map inserting a new first residue combined with a scaled old first residue and shifting the remaining indices. -/
def prependResidueHom (n : ℕ) (hCardNatPos : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, hCardNatPos⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem prepend_residue_hom_apply_zero {n : ℕ} (hCardNatPos : 0 < n) {T A} [CommRing A] s x
    τ : prependResidueHom n hCardNatPos T A s x (⟨0, hCardNatPos⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, hCardNatPos⟩, τ)) := by
  simp [prependResidueHom]

theorem prepend_residue_hom_apply_ne_zero {n : ℕ} (hCardNatPos : 0 < n) {T A} [CommRing A] s x
    (k : Fin n) τ (hk : (k : ℕ) ≠ 0) :
    prependResidueHom n hCardNatPos T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [prependResidueHom, hk]

theorem prepend_residue_hom_surjective (n : ℕ) (hCardNatPos : 0 < n) T A [CommRing A] s :
    Function.Surjective (prependResidueHom n hCardNatPos T A s) := by
  intro y
  refine ⟨Sum.elim (fun q ↦ if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ ↦ y (⟨0, hCardNatPos⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p ↦ ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, hCardNatPos⟩ := Fin.ext h0
    subst hk
    rw [prepend_residue_hom_apply_zero]
    simp
  · rw [prepend_residue_hom_apply_ne_zero hCardNatPos s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only; omega)) rfl)

/-- The errors from the initial reduction, large hybrid approximation and first recursive step sum to at most one quarter of tau. -/
theorem combined_large_error_le_tau_quarter {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hCombinedCardBound : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have hScalarNeZero : 0 ≤ N := by linarith
  have hSupportingCondition : 0 ≤ d * m / Q := by positivity
  have hDistinguishedDigitCondition : 0 ≤ d / u := by positivity
  have hNormalizationStep : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (hCombinedCardBound.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ hCombinedCardBound
  have hFirstDerivedBound : d * (N / u) = N * (d / u) := by ring
  have hIntersectionComparison := mul_nonneg (sub_nonneg.2 hN) hSupportingCondition
  have hComplementaryIdentity := mul_nonneg (sub_nonneg.2 hN) hDistinguishedDigitCondition
  rw [mul_add, hFirstDerivedBound]
  nlinarith

theorem dim_mul_ratio_le_tau_quarter {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hQLeLargerModulus : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have hSupportingCondition : 0 ≤ d * m / Q := by positivity
  have hNormalizationStep : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ hQLeLargerModulus
  have hIntersectionComparison := mul_nonneg (sub_nonneg.2 hN) hSupportingCondition
  nlinarith

theorem le_modulus_of_error_le_tau_eighth {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have hNormalizationStep : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have hSupportingCondition : 0 ≤ x / Q := by positivity
  have hConstructionEq : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hConstructionEq) hSupportingCondition]
  rwa [div_le_one hQ] at hle


variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The first tower input is uniform and independent of the local tuple of remaining inputs and Z. -/
theorem uniform_zero_input_indep_local_tail hCardNatPos :
    IsLocallyUniform (G.X 0) ∧ Indep (G.X 0) (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) ∧
      Loc (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) := by
  classical
  have hW := DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, hCardNatPos⟩ : Fin G.n)
    (fun k : Fin G.n ↦ modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (locally_uniform_pair_iff (E := G.X 0) (E' := fun ω ↦
    ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω))))).1 hW
  have hf : IsDeterminedBy (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) (fun ω ↦
      ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x ↦ x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h ↦ h) hf, Loc.local_of_determined_by hI.2.1 hf⟩

end AuxiliaryConstraintCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Every supported prime admits approximate digit reductions for the full family of large tower residues. -/
theorem exists_large_tower_digit_reductions (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) {c : ℕ} {g : IsScaledIntegral}
    {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hCardNatPos : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun α : Fin G.n ↦ G.has_nontrivial_field_element α) := by
  classical
  intro P hP
  have hP' := hF.scale_capacity_bound.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.rModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hCombinedCardBound := TowerCoordinateSplit.OmittedLevelReductions.coe_r_modulus_le_base G
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.binaryFormBasisPolynomial 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.rModulus : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.prime_power_error_le_tau_eighth P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have hMatrixOrIndexCompatibility : (P : ℕ) ^ sc.n ≤ G.rModulus := by
    have h := AuxiliaryConstraintCoordinates.le_modulus_of_error_le_tau_eighth hDerivedBoundOrVanishing hN1 (Nat.cast_nonneg _) hQ (AuxiliaryConstraintCoordinates.scale_tau_le_one sc) hh
    exact_mod_cast h
  have hRModulusLeBaseNat : G.rModulus ≤ G.B₀ := by exact_mod_cast hCombinedCardBound
  have hrd : ∀ x : 𝓞 L, w.readIndexedCoordinate P sc.n x = w.primePowerResidueHom P hP' sc.n x := fun x ↦ by
    simp only [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have hPrimePowerSupportCondition := hMatrixOrIndexCompatibility.trans (hRModulusLeBaseNat.trans (TowerCoordinateSplit.ResidueTowerBounds.base_le_level_modulus G 0))
    have hDistinguishedDigitCondition := G.uniform_large_coords (Nat.zero_le G.n)
    have hUc :=
      AuxiliaryConstraintCoordinates.uniform_const_family_of_singleton ⟨0, hCardNatPos⟩ (fun k ↦ Fin.ext (by have := k.2; simp only; omega)) hDistinguishedDigitCondition
    obtain ⟨E, hJointUniformResidues, hModApprox⟩ := w.exists_uniform_galois_digit_reductions hP' sc.n (q := fun _ : Fin G.n ↦ G.M 0) (G.M 0) hPrimePowerSupportCondition
      (fun _ ↦ le_rfl) (fun _ o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) hUc
    refine ⟨E, hJointUniformResidues, fun α τ' ↦ ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have statusFlagWeight : ∀ o, liftModularBasisVector (w.binaryFormBasisPolynomial 1) (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) = G.has_nontrivial_field_element α o := fun o ↦ by
      rw [hα]
      exact congrFun (G.lift_reduce_large_eq (Nat.zero_le G.n)) o
    have hM : (G.rModulus : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast hRModulusLeBaseNat.trans (TowerCoordinateSplit.ResidueTowerBounds.base_le_level_modulus G 0)
    calc uniformEventProb (fun o ↦ E (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • G.has_nontrivial_field_element α o))
        = uniformEventProb (fun o ↦ E (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • liftModularBasisVector (w.binaryFormBasisPolynomial 1) (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)))) :=
          congrArg uniformEventProb (funext fun o ↦ by rw [statusFlagWeight o])
      _ ≤ _ := hModApprox α τ'
      _ ≤ sc.τ / 4 := AuxiliaryConstraintCoordinates.dim_mul_ratio_le_tau_quarter (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.primePowerResidueHom P hP' sc.n := ⟨_, rfl⟩
    have hReductionEqRho : ∀ x : 𝓞 L, w.readIndexedCoordinate P sc.n x = ρ x := fun x ↦ by rw [hρ]; exact hrd x
    obtain ⟨E₀, hAuxiliaryUniform, hpr⟩ := G.exists_uniform_large_hybrid_approx (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := hAuxiliaryUniform.of_reindexing (Fin.succ_injective G.n)
    have node_prime_approx := joint_uniform_galois_residues (w.coordinate_prime_discriminant_coprime P hP') ρ (w.binaryFormBasisPolynomial 1) hU
    obtain ⟨hX, hXZ, integerNodeProjectiveConv⟩ := AuxiliaryConstraintCoordinates.uniform_zero_input_indep_local_tail G hCardNatPos
    have hUniformIndexBounds := hMatrixOrIndexCompatibility.trans
      (hRModulusLeBaseNat.trans (TowerCoordinateSplit.ResidueTowerBounds.base_le_input_modulus G 0))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), IsDeterminedBy (fun ω ↦ galoisResidueHom ρ β.2 (G.has_nontrivial_field_element ((β.1 : ℕ) + 1) ω))
        (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have hFirstLowerBound := congrArg Prod.snd h
      have hb := G.large_factors_through_tail_Z (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j ↦ congrFun hX1 ⟨j.1, fun he ↦ by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only at h2
        omega⟩) hFirstLowerBound)
      exact congrArg (galoisResidueHom ρ β.2) hb'
    obtain ⟨E', hFreshResidueUniform, hLeftMismatchLe, hRightMismatchLe⟩ := exists_extended_uniform_mod_approx integerNodeProjectiveConv hUniformIndexBounds (w.binaryFormBasisPolynomial 1) (galoisResidueHom ρ)
      (bijective_galois_residue_coordinates (w.coordinate_prime_discriminant_coprime P hP') ρ (w.binaryFormBasisPolynomial 1)) hX hXZ ht
      (E := fun β o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) (galoisResidueHom ρ) (E₀ o β.1.succ) β.2) (by convert node_prime_approx)
    have hTailDigitMismatch : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        uniformEventProb (fun o ↦ E' (Sum.inl β) o ≠ galoisResidueHom ρ β.2 (G.has_nontrivial_field_element ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (hLeftMismatchLe β) (le_trans (DigitProbability.uniform_event_prob_mono fun o ho ↦
        ⟨β.1.succ, by simp, fun heq ↦ ho ?_⟩) hpr)
      show evalResidueCoordinates (w.binaryFormBasisPolynomial 1) (galoisResidueHom ρ) (E₀ o β.1.succ) β.2 = galoisResidueHom ρ β.2 (G.has_nontrivial_field_element ((β.1 : ℕ) + 1) o)
      rw [heq, eval_reduced_basis_coords]
      simp [largeHybrid]
    have hCountCubeBound : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ ((G.inputModulus 0 : ℕ) : ℝ) := by
      exact_mod_cast TowerCoordinateSplit.ResidueTowerBounds.base_le_input_modulus G 0
    have htop := AuxiliaryConstraintCoordinates.combined_large_error_le_tau_quarter (by positivity) hCountCubeBound (by positivity) hQ hu hCombinedCardBound hBN hh hF.tower_carry_error_le_tau
    refine ⟨fun p o ↦ AuxiliaryConstraintCoordinates.prependResidueHom G.n hCardNatPos (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i ↦ E' i o) p, ?_, fun α τ' ↦ ?_⟩
    · refine AuxiliaryConstraintCoordinates.uniform_congr_fintype (hFreshResidueUniform.comp (equal_fiber_sizes_of_surjective_add_hom _
        (AuxiliaryConstraintCoordinates.prepend_residue_hom_surjective G.n hCardNatPos (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have hSupportingCondition : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          ((G.inputModulus 0 : ℕ) : ℝ) := by positivity
      have hDistinguishedDigitCondition : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, hCardNatPos⟩ := Fin.ext h0
        subst hα
        refine le_trans (DigitProbability.uniform_event_prob_mono (B := fun o ↦
          E' (Sum.inr τ') o ≠ galoisResidueHom ρ τ' (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, hCardNatPos⟩, τ')) o ≠ galoisResidueHom ρ τ' (G.has_nontrivial_field_element (0 + 1) o) ∨
              G.has_nontrivial_field_element 0 o ≠ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (G.X 0 o) + (G.s : 𝓞 L) * G.has_nontrivial_field_element (0 + 1) o)) fun o ho ↦ ?_)
          ((DigitFiltrationStabilizerProjection.event_prob_or_le_add
            (le_trans (DigitProbability.uniform_event_prob_mono fun o h ↦ ⟨τ', h⟩) hRightMismatchLe)
            (DigitFiltrationStabilizerProjection.event_prob_or_le_add (hTailDigitMismatch (⟨0, hCardNatPos⟩, τ')) (G.prob_large_step_failure_le hCardNatPos))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show AuxiliaryConstraintCoordinates.prependResidueHom G.n hCardNatPos (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i ↦ E' i o) (⟨0, hCardNatPos⟩, τ') = w.readIndexedCoordinate P sc.n (τ' • G.has_nontrivial_field_element 0 o)
        rw [AuxiliaryConstraintCoordinates.prepend_residue_hom_apply_zero, h1, h2, hReductionEqRho, h3, ← galois_residue_hom_apply]
        simp only [map_add, map_mul, map_natCast]
      · have hCastLower : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (DigitProbability.uniform_event_prob_mono (B := fun o ↦
          E' (Sum.inl (⟨(α : ℕ) - 1, hCastLower⟩, τ')) o ≠
            galoisResidueHom ρ τ' (G.has_nontrivial_field_element (((⟨(α : ℕ) - 1, hCastLower⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho hSideCondition ↦ ho ?_)
          ((hTailDigitMismatch (⟨(α : ℕ) - 1, hCastLower⟩, τ')).trans (by linarith))
        show AuxiliaryConstraintCoordinates.prependResidueHom G.n hCardNatPos (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i ↦ E' i o) (α, τ') = w.readIndexedCoordinate P sc.n (τ' • G.has_nontrivial_field_element α o)
        rw [AuxiliaryConstraintCoordinates.prepend_residue_hom_apply_ne_zero hCardNatPos _ _ α τ' h0, hSideCondition, hReductionEqRho, galois_residue_hom_apply]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [hs]

end ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

/-- The box sum of the level zero large residue evaluations over all Galois automorphisms. -/
def largeHeadEvaluation (largeLiftFamily : TowerLiftFamily w sc G.M a G₀ e₀ ε₀) : w.W.M.F :=
  finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)

/-- The box sum of large residue evaluations over the nonzero tower levels and all Galois labels. -/
def largeTailEvaluation (largeLiftFamily : TowerLiftFamily w sc G.M a G₀ e₀ ε₀) : w.W.M.F :=
  finsetBoxFold ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun levelTwist ↦
    (largeLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M levelTwist.1) (G.has_nontrivial_field_element levelTwist.1 o)

/-- The large evaluation differs from the convolution of its head and tail evaluations by at most twenty times the scale error. -/
theorem dist_large_eval_head_box_tail_le {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hCardNatPos : 0 < G.n)
    (largeLiftFamily : TowerLiftFamily w sc G.M (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀) :
    dist (G.largeEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)
      (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂ G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily) ≤
      20 * sc.e := by
  classical
  have hω := hF.scale_capacity_bound.2.2.1.2.1
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_basis_index
  have hDenominatorCondition : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have data_const_le_T := hDerivedBoundOrVanishing.trans w.card_basis_index_le_field_constant
  have hc : w.fieldConstant ≤ sc.T := by
    have hAuxiliaryNumericBound := hF.scale_capacity_bound.2.2.2
    have : w.fieldConstant ≤ w.fieldConstant ^ 10 := le_self_pow₀ data_const_le_T (by norm_num)
    linarith
  have hGaloisCardEqBasisCard := card_galois_eq_card_basis w
  have hTAddOneLeExpT : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let indepCoords : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (G.M k) := fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o)
  have hTransportedSupportUniform : ∀ k, k ≤ G.n → IsLocallyUniform (indepCoords k) := fun k hk ↦ G.uniform_large_coords hk
  have hε₀ := le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P)
    ((largeLiftFamily (G.n - 0) 0 1).names (indepCoords 0) (hTransportedSupportUniform 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i ↦ (C.S (G.n - i.1) i.2).prefixAggregate
  let V : Fin G.n → DigitSampleSpace → 𝓞 L := fun α ↦ G.has_nontrivial_field_element α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun levelTwist ↦ (if h : levelTwist.1 < G.n then ⟨levelTwist.1, h⟩ else ⟨0, hCardNatPos⟩, levelTwist.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i ↦ largeLiftFamily (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α) := fun α ↦ C.bounded_decreasing_prefix_profile _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_basis_index_pos.ne')
  have hTowerCardBound := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [hTowerCardBound, hTAddOneLeExpT, hDenominatorCondition]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (indepCoords k) = (largeLiftFamily (G.n - k) k τ').Y (indepCoords k) := by
    intro k hk τ'
    show (largeLiftFamily (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (indepCoords k) = _
    rw [he k hk τ']
  have hFirstEvalReduction :=
    digit_reduction_tower_box_sum w G C hF hCardNatPos G.M largeLiftFamily indepCoords
      (fun k hk ↦ hTransportedSupportUniform k hk.le) V (fun k ↦ (G.lift_reduce_large_eq k.2.le).symm)
  have hSecondEvalReduction : w.HasCenteredDigitBoxLift sc a V
      (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂ G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have hTailIndexRange : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' ↦ (⟨0, hCardNatPos⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.DigitPatternLiftFamily sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' ↦ largeLiftFamily G.n 0 τ'
    have hCoordinateUpdateComparison : (finsetBoxFold s₂ fun i ↦ (J i).Y (indepCoords i.1)) = G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily := by
      refine finset_box_fold_congr_on fun i hi ↦ ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hTailIndexRange _ hi).1 τ'
    have hZeroEvalEqHead : (finsetBoxFold Finset.univ fun τ' ↦ (J₁ τ').Y (indepCoords 0)) = G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hTailIndexRange _ hi).1, he l (hTailIndexRange _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have hBlockImagesDisjoint : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (hTailIndexRange _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (hTailIndexRange _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have hComplexSumBound : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, hGaloisCardEqBasisCard]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, hGaloisCardEqBasisCard]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.liftBasisVariable 1 (indepCoords 0) :=
      fun _ _ ↦ (G.lift_reduce_large_eq (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.liftBasisVariable 1 (indepCoords i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hTailIndexRange _ hi).1]
      exact (G.lift_reduce_large_eq (hTailIndexRange _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.two_stage_error_le_scale]
    have hLocalOperationComplexity : (50 * w.fieldConstant * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.two_stage_capacity_le_scale]
    have key := DisjointLiftBlocks.digit_reduction_of_two_disjoint_blocks w (sc := sc) (q₁ := fun _ ↦ G.M 0)
      (q₂ := fun i ↦ G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ hBlockImagesDisjoint a ha0 ha J₁ J hω hε₀
      (fun _ ↦ indepCoords 0) (fun _ _ ↦ hTransportedSupportUniform 0 (Nat.zero_le _)) (fun i ↦ indepCoords i.1)
      (fun i hi ↦ hTransportedSupportUniform i.1 (hTailIndexRange i hi).1.le) V hV₁ hV₂ hF.lift_error_pos h1 h2' hF.one_le_lift_capacity hF.log_lift_ratio_le_T h3 hLocalOperationComplexity
    rw [hZeroEvalEqHead, hCoordinateUpdateComparison] at key
    exact key
  refine GaloisShuktaAnalysis.ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w hFirstEvalReduction hSecondEvalReduction hω hc (fun α ↦ ?_)
    (LargeTowerDigitReductions.exists_large_tower_digit_reductions w G hF hCardNatPos)
  have h0 : uniformEventProb (fun o ↦ V α o ≠ V α o) = 0 := by
    exact DigitProbability.eventProb_eq_zero_of_forall_not fun o h ↦ h rfl
  rw [h0]
  linarith [sc.mismatch_tolerance_pos]

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_sub_shift_errors_le_local_b (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {Γ} [Fintype Γ] [Nonempty Γ] {V Y' : DigitSampleSpace → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : DigitRenamingGroup) (pB hRestrictedDifferenceOrVector J₀ : w.W.M.F) (β : ℝ≥0) {T τ comparisonDistanceBound shiftDistanceBound K : ℝ}
    (hτ : uniformEventProb (fun o ↦ renameDigits γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (shift_scale_tendsto_atTop : (β : ℝ) * conePairing (kernelPartitionFiltration w.W V) J₀ - K ≤ conePairing (kernelPartitionFiltration w.W V) (β • pB))
    (hStrictThresholdCondition : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • pB)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ≤ comparisonDistanceBound)
    (hshift : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector))) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ≤ shiftDistanceBound) :
    (β : ℝ) * conePairing (kernelPartitionFiltration w.W V) J₀ - (K + √T * (comparisonDistanceBound + shiftDistanceBound) + 2 * fanoBound τ T * (β * radialNorm hRestrictedDifferenceOrVector)) ≤
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W Y') ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) := by
  have hm := RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass
  have hLogLowerBound : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hIntegratedFormula : ∀ {Z : DigitSampleSpace → Γ}, Loc Z → (kernelPartitionFiltration w.W Z).slopeMoment = 0 := fun integerNodeProjectiveConv ↦ (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local integerNodeProjectiveConv)).1
  have hNormPreservation : ∀ {Z : DigitSampleSpace → Γ}, Loc Z → radialNorm (kernelPartitionFiltration w.W Z).centerBySlopeMoment ≤ √T := by
    intro Z integerNodeProjectiveConv
    have h1 : radialNorm (kernelPartitionFiltration w.W Z).centerBySlopeMoment ^ 2 = H Z := by rw [ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, hIntegratedFormula integerNodeProjectiveConv, norm_sq_partitionFiltration integerNodeProjectiveConv]; ring
    have h2 := IntegerPrimePowerResidueTower.entropy_le_log_two_add_log_card integerNodeProjectiveConv
    rw [← Real.sqrt_sq (radial_norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 := ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • pB) 0).2.1
  have hAuxiliaryUpperBound := ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • hRestrictedDifferenceOrVector) 0).2.1
  have hFirstComplementApprox :=
    ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • (γ • hRestrictedDifferenceOrVector)) 0).2.1
  have s2 : conePairing (kernelPartitionFiltration w.W V) (β • pB) ≤ (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • pB)) := by
    have h := ((w.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds (kernelPartitionFiltration w.W V) (β • pB)).1
    rw [ValuedFiltration.centered_innerProd_eq_sub_means hm, hIntegratedFormula hV, zero_mul, sub_zero] at h
    exact h
  have hInstantiatedEstimate : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • pB)) ≤
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) + √T * comparisonDistanceBound := by
    have h := IntegerPrimePowerResidueTower.abs_sub_b_le_norm_mul_dist (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W V) hv1 hAuxiliaryUpperBound
    have h' :=
      mul_le_mul (hNormPreservation hV) hStrictThresholdCondition dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • pB)) -
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)))]
  have hPairingComparisonFormula : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) =
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector))) := by
    have e2 : w.W.actOnFiltration γ (kernelPartitionFiltration w.W V) = kernelPartitionFiltration w.W (renameDigits γ V) := by rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact smul_partitionFiltration γ hV
    have hFirstDerivedBound : (w.localSubspaceAction p).actSpacePt γ ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) = (w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector)) := by
      rw [← w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p γ, w.W.filtration_action_nnreal_smul, ← FilteredSubspaceSystem.smul_eq_act_on_filtration]
    rw [← w.toNumberFieldLocalShuktaData.ultralimit_pairing_equivariant p γ (kernelPartitionFiltration w.W V), e2, hFirstDerivedBound]
  have hPairingDecomposition : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector))) ≤
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) + √T * shiftDistanceBound := by
    have h := IntegerPrimePowerResidueTower.abs_sub_b_le_norm_mul_dist (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W (renameDigits γ V)) hFirstComplementApprox hAuxiliaryUpperBound
    have h' := mul_le_mul (hNormPreservation (hV.renameDigits γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector))) -
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)))]
  have hPairingOrBasisIdentity : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ≤
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W Y') ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) + 2 * fanoBound τ T * (β * radialNorm hRestrictedDifferenceOrVector) := by
    have h := IntegerPrimePowerResidueTower.abs_sub_b_le_dist_mul_dist_origin (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W (renameDigits γ V)) (kernelPartitionFiltration w.W Y') hAuxiliaryUpperBound
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (kernelPartitionFiltration w.W (renameDigits γ V)).centerBySlopeMoment (kernelPartitionFiltration w.W Y').centerBySlopeMoment ≤ 2 * fanoBound τ T :=
      le_trans (ValuedFiltration.centered_dist_le_dist hm _ _) (dist_partitionFiltration2_le_two_fano w.W (hV.renameDigits γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ShiftedLatticeFiltration.o ≤ β * radialNorm hRestrictedDifferenceOrVector := by
      rw [(w.toPlaceEmbedding p).dist_centered_lift_origin, ValuedFiltration.centered_filtration_smul, radial_norm_smul]
      have h1 := ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm hRestrictedDifferenceOrVector
      have h2 : radialNorm hRestrictedDifferenceOrVector.centerBySlopeMoment ≤ radialNorm hRestrictedDifferenceOrVector :=
        (sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg hRestrictedDifferenceOrVector.slopeMoment])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * fanoBound τ T := by unfold fanoBound; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits γ V)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) -
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W Y') ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)))]
  have hB := le_trans dist_nonneg hStrictThresholdCondition
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem tower_pairing_lower_bound_of_shifts (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (p₀ : LiftedFiltration L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (largeLiftFamily : TowerLiftFamily w sc G.M (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (hCardNatPos : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {copyMismatch} (gc : ℕ → DigitRenamingGroup) (residueCopies : ℕ → DigitSampleSpace → modularBasisCoordinates w.D N₀)
    (hBlockProfilesMutuallyCompatible : ∀ j < G.N, uniformEventProb (fun o ↦ renameDigits (gc j) (fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o)) o ≠ residueCopies j o) ≤ copyMismatch)
    (hResidueCopiesLocal : ∀ j < G.N, Loc (residueCopies j))
    {comparisonDistanceBound shiftDistanceBound κ : ℝ} (hκ : 0 ≤ κ)
    (hStrictThresholdCondition : dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂
        G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤ comparisonDistanceBound)
    (hshift : ∀ j < G.N,
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (gc j • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)))
        ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤ shiftDistanceBound)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        ((largeLiftFamily (G.n - k) k τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : copyMismatch ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
          (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (comparisonDistanceBound + shiftDistanceBound) +
          2 * fanoBound copyMismatch sc.T * g.β *
            radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
      (w.toPlaceEmbedding p₀).b (kernelPartitionFiltration w.W (residueCopies j))
        ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) := by
  intro j hj
  have hβ := Real.coe_toNNReal _ g.base_scale_pos.le
  have hloc : Loc (G.has_nontrivial_field_element 0) := by
    rw [← G.lift_reduce_large_eq (Nat.zero_le G.n)]
    exact (G.uniform_large_coords (Nat.zero_le G.n)).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1))
  have hV : Loc (fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o)) := hloc.comp (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀)
  have hLogTwoAddLogCardLeT : Real.log 2 + Real.log (Fintype.card (modularBasisCoordinates w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (modularBasisCoordinates w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [modularBasisCoordinates, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have hGaloisCardEqBasisCard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [NumberFieldLocalShuktaData.basis_card_cast_eq_finrank w.toNumberFieldLocalShuktaData, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, hGaloisCardEqBasisCard]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have shift_scale_tendsto_atTop : ((g.β.toNNReal : ℝ≥0) : ℝ) * conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
      (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        (g.β.toNNReal • (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂
          G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)) := by
    rw [cone_pairing_smul_right, hβ]
    have h1 := pairing_sum_le_pairing_box (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
      (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily) (G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)
    have h2 : ∑ levelTwist ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
          ((largeLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M levelTwist.1) (G.has_nontrivial_field_element levelTwist.1 o)) ≤
        conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o)) (G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily) :=
      pairing_finset_box_fold _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun levelTwist ↦ conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        ((largeLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M levelTwist.1) (G.has_nontrivial_field_element levelTwist.1 o))) (-κ)
      (fun levelTwist hk ↦ by
        obtain ⟨hCastLower, -⟩ := Finset.mem_product.1 hk
        obtain ⟨hIndexBound, hIndexPos⟩ := Finset.mem_sdiff.1 hCastLower
        exact hpos levelTwist.1 (Nat.pos_of_ne_zero (by simpa using hIndexPos)) (Finset.mem_range.1 hIndexBound) levelTwist.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily =
        finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o) := rfl
    rw [htop] at h1
    have hNormEstimate : conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
          ((finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) ⊞₂
            G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left hNormEstimate g.base_scale_pos.le
    rw [mul_sub] at this
    linarith
  have key := pairing_sub_shift_errors_le_local_b w p₀ hV (hResidueCopiesLocal j hj) (gc j)
    (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂ G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)
    (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)
    (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o))
    g.β.toNNReal (hBlockProfilesMutuallyCompatible j hj) hu hLogTwoAddLogCardLeT shift_scale_tendsto_atTop hStrictThresholdCondition (hshift j hj)
  rw [hβ] at key
  linarith

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
noncomputable section
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The partition of a tuple with disjoint coordinate supports equals the iterated box convolution of its individual partitions. -/
private theorem partition_disjoint_list_eq_foldr_box {K} [Field K] (W : FilteredSubspaceSystem K) {ι} {Γ : ι → Type}
    {Z : ∀ j, DigitSampleSpace → Γ j} {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    kernelPartitionFiltration W (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j ↦ kernelPartitionFiltration W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← partitionFiltration_const (W := W) ()]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ ↦ funext fun j ↦ absurd j.2 (by simp)) fun _ _ _ ↦ rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) (l.toFinset.biUnion I : Set RichIndex) := by
      intro x y hxy
      funext j
      exact hRenamedCoordinateSupport j.1 fun i hi ↦ hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h ↦ hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport a) hdl hdis)).1]
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' e
      simp only [commonRefinement, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j ↦ congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem loc_dependent_tuple {ι} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j ↦ Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy ↦ funext fun j ↦ hI j fun i hi ↦ hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

/-- The place embedding scales distances between finite support partition realizations by their common nonnegative scalar. -/
private theorem place_dist_smul_partition_eq (w : ShuktaAnalyticData L) p {x x'} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport)
    (t : ℝ≥0) : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (t • w.W.F x)) ((w.toPlaceEmbedding p).centeredFiltrationLift (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.toPlaceEmbedding p).centered_lift_metric_and_slope (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have hTestScalarRealPos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.scaleFiltration t).HasFiniteFiltrationSupport := ⟨K, hK.scaleFiltration hTestScalarRealPos⟩
    have hxs' : (x'.scaleFiltration t).HasFiniteFiltrationSupport := ⟨K', hK'.scaleFiltration hTestScalarRealPos⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have hScaleSecondRealization := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← hScaleSecondRealization, w.toNumberFieldLocalShuktaData.dist_place_realizations_eq_centered p hxs hxs', center_eq_self_of_slope_moment_zero (w.W.realization_mean_zero_and_norm hxs).1,
      center_eq_self_of_slope_moment_zero (w.W.realization_mean_zero_and_norm hxs').1, hsx, hScaleSecondRealization, dist_scale_cone_points]

/-- The sum of local pairings for disjointly supported partitions is bounded by the pairing of their iterated box convolution. -/
private theorem sum_local_b_le_foldr_box_of_disjoint (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {n : (w.toPlaceEmbedding p).T.toShiftedLatticeSystem.X}
    (hn : (w.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0) {N : ℕ} {Γ} {Z : Fin N → DigitSampleSpace → Γ} {I : Fin N → Finset RichIndex}
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j ↦ (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Z j)) n).sum ≤
      (w.toPlaceEmbedding p).b ((l.map fun j ↦ kernelPartitionFiltration w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [FiltrationLift.lift_filtration_bound_of_rank_control]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht := partition_disjoint_list_eq_foldr_box w.W hRenamedCoordinateSupport hd l hl'.2
    have hSubspaceGenerated : Loc (Z a) := ⟨I a, hRenamedCoordinateSupport a⟩
    have hBlockBitsLe : Loc (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy ↦ funext fun j ↦ hRenamedCoordinateSupport j.1 fun i hi ↦ hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := centered_lift_pairing_of_ray_bounds (w.toPlaceEmbedding p) (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local hSubspaceGenerated)).1 (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local hBlockBitsLe)).1
      (place_dist_smul_partition_eq w p (kernel_partition_admissible_of_local hSubspaceGenerated) (kernel_partition_admissible_of_local hBlockBitsLe)) hn
    have hb' : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Z a)) n + (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω)) n ≤
        (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Z a) ⊞₂ kernelPartitionFiltration w.W (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω)) n := hb
    have hInductionEstimate := ih hl'.2
    rw [← ht] at hInductionEstimate
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

/-- Bounds a common local pairing lower bound summed over jointly uniform samples using their entropy, the point distance and an explicit remainder. -/
theorem mul_le_of_uniform_local_b_lower (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (n : (w.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) (hn : (w.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → DigitSampleSpace → Γ) (hY : IsLocallyUniform fun ω j ↦ Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (idempotent_sub_one_mem_prime_pow : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n ShiftedLatticeFiltration.o +
      10 ^ 6 * w.fieldConstant * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hDistinguishedLiftDependsOnBlock, hFamilyCompatibility⟩ := locally_uniform_pi_iff.mp hY
  have hLocalDependence := fun j ↦ (hDistinguishedLiftDependsOnBlock j).1
  have hShiftedInputIdentity := loc_dependent_tuple hLocalDependence
  have hGridDegreeBoundLeG : H (fun ω j ↦ Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have hConvolutionClosed : finsetBoxFold (Finset.univ : Finset (Fin N)) (fun j ↦ kernelPartitionFiltration w.W (Y j)) = kernelPartitionFiltration w.W (fun ω j ↦ Y j ω) := by
    rw [← spliceConfig_one_eq_partitionFiltration w.W hFamilyCompatibility hLocalDependence]
    unfold spliceConfig
    simp
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := hFamilyCompatibility.exists_disjoint_support_realization
  set n' := (w.localSubspaceAction p).actSpacePt g n
  have hn' : (w.toPlaceEmbedding p).integerMatrixDegreeDefect n' = 0 := by
    rw [← hn]
    exact (w.localSubspaceAction p).integerMatrixDegreeDefect g n.pt.2
  have hlist := sum_local_b_le_foldr_box_of_disjoint w p hn' hd hRenamedCoordinateSupport (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (renameDigits g (Y j))) n' = (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Y j)) n := fun j ↦ by
    rw [← smul_partitionFiltration g (hLocalDependence j), FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact w.toNumberFieldLocalShuktaData.ultralimit_pairing_equivariant p g _ n
  have e2 : g • finsetBoxFold Finset.univ (fun j ↦ kernelPartitionFiltration w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j ↦ kernelPartitionFiltration w.W (renameDigits g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [smul_finset_box_fold]
    unfold finsetBoxFold
    congr 1
    apply List.map_congr_left
    intro j _
    exact smul_partitionFiltration g (hLocalDependence j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, FilteredSubspaceSystem.smul_eq_act_on_filtration, w.toNumberFieldLocalShuktaData.ultralimit_pairing_equivariant p g _ n, hConvolutionClosed] at hlist
  have h0 : (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)).slopeMoment = 0 := (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local hShiftedInputIdentity)).1
  have hnb : radialNorm (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) ≤ √(N * T) := by
    have h2 := norm_sq_partitionFiltration (W := w.W) hY.1
    rw [hGridDegreeBoundLeG] at h2
    rw [← Real.sqrt_sq (radial_norm_nonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n ShiftedLatticeFiltration.o := dist_nonneg
  have hbv : (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) n ≤ √(N * T) * dist n ShiftedLatticeFiltration.o := by
    calc (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) n ≤ |(w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) n| :=
          le_abs_self _
      _ ≤ radialNorm (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)).centerBySlopeMoment * dist n ShiftedLatticeFiltration.o := (w.toPlaceEmbedding p).abs_busemann_le_norm_mul_dist _ n
      _ = radialNorm (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) * dist n ShiftedLatticeFiltration.o := by rw [center_eq_self_of_slope_moment_zero h0]
      _ ≤ √(N * T) * dist n ShiftedLatticeFiltration.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ hθ j)
    simpa using this
  have data_const_le_T := le_trans (by positivity) w.card_basis_index_le_field_constant
  have hEpsSquaredPos : 0 < ε ^ 2 := by positivity
  have log_node_abs_le_sq : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hEpsSquaredPos]
    nlinarith
  have hLogRemainderNonneg : 0 ≤ 10 ^ 6 * w.fieldConstant * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) data_const_le_T) (by positivity))
      (by linarith)) hε.le) log_node_abs_le_sq
  have hε0 : 0 ≤ 10 * N * ε * dist n ShiftedLatticeFiltration.o := by positivity
  have hPointwiseFormula : (√(N * T) + 10 * N * ε) * dist n ShiftedLatticeFiltration.o = √(N * T) * dist n ShiftedLatticeFiltration.o + 10 * N * ε * dist n ShiftedLatticeFiltration.o := by
    ring
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
/-- Bounds the inner product of the mod-N₀ sample with the tower-averaged evaluation by 1 / (2 * sc.T). -/
theorem tower_inner_prod_le_inv_two_T (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc sc' : DigitApproximationScales)
    (g : IsScaledIntegral) (p₀ : LiftedFiltration L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.IsAdmissiblePartitionPair w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (inputLiftFamily : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc'.ω τ' (G.inputModulus k) sc'.n (C.S r τ').prefixAggregate G₀ G₀ e₀ sc'.τ ε₀)
      (largeLiftFamily : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc'.ω τ' (G.M k) sc'.n (C.S r τ').prefixAggregate G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : DigitSampleSpace → modularBasisCoordinates w.D (G.inputModulus k)), IsLocallyUniform X → radialNorm ((inputLiftFamily r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.fieldConstant ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        ((largeLiftFamily (G.n - k) k τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o))) →
    conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
             (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c, hDist⟩ := place_dist_large_and_shifted_inputs_le hR
  refine ⟨max c 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ hBasisEmbeddingOrPos hCardNatPos hNormNonzeroOrSign inputLiftFamily largeLiftFamily shift_scale_tendsto_atTop N₀ _ hN₀ hDimLogNZeroLeT hA κ hκ hOutsideOrCardBound hpos
  obtain ⟨A, hSupportingCondition, hTowerIdealNormBound, hMainBudgetTermLe⟩ := hA
  have hFc := hF.antitone_in_capacity_exponent (Nat.le_max_left _ _)
  have hAdmissibleAtFour : G.IsAdmissiblePartitionPair w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.antitone_in_capacity_exponent (by omega)
  have hHundredLeTime := sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeNewT := sc'.hundred_le_scale
  have hStrictNondegeneracy := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ d := by
    rw [hd, w.card_basis_index_eq_finrank]
    exact_mod_cast Module.finrank_pos
  have hDegCardLeConst := w.card_basis_index_le_field_constant
  have hAnalyticConstantPowBound := hF.scale_capacity_bound.2.2.2
  have hRequiredLowerEstimate := le_trans hDerivedBoundOrVanishing hDegCardLeConst
  have hConstantLeThreshold : w.fieldConstant ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact hAnalyticConstantPowBound
  have hGaloisCardEqDim : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, card_galois_eq_card_basis w]
  have hJointInputOrErrorBound := hAdmissibleAtFour.tower_factor_lower_bound
  have hLowerPos := lt_of_lt_of_le (by positivity) hJointInputOrErrorBound
  have hTowerHeightLeNewT : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have hReferenceCharacterization : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hLowerPos]
    have hExponentFortyComparison : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans hTowerHeightLeNewT h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := hExponentFortyComparison.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left hJointInputOrErrorBound (by positivity)
  have hMZeroRealPos : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have hCopyCorrectionLeInvPow40 : (G.N : ℝ) * w.fieldConstant ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hMZeroRealPos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hMainBudgetTermLe
  set copyMismatch : ℝ := (G.n : ℝ) / G.u + G.N * w.fieldConstant ^ 2 * A * N₀ / G.M 0 with hSmallProbParam
  have hCopyMismatchNonneg : 0 ≤ copyMismatch := by positivity
  have hCopyMismatchLeTwoInvPow40 : copyMismatch ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have hTPowFortyOnePos : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans hHundredLeTime (le_self_pow₀ hSummationOrLowerBound (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu := le_trans hCopyMismatchLeTwoInvPow40 hTPowFortyOnePos
  obtain ⟨gc, residueCopies, hLevelRepresentationFormula, hScaledWindowGeOne, hBlockProfilesMutuallyCompatible⟩ := G.exists_fresh_disjoint_copy_sequence hN₀ hSupportingCondition hTowerIdealNormBound
  have hB := (hDist w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hFc inputLiftFamily).1 largeLiftFamily
  have hsplit := dist_large_eval_head_box_tail_le w G C hF hCardNatPos largeLiftFamily
  have hB' : dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂
        G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂
        G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)))
        ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.largeEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.toPlaceEmbedding p₀).centered_lift_metric_and_slope _ _).1.trans (ValuedFiltration.centered_dist_le_dist (w.toPlaceEmbedding p₀).total_valuation_eq_one _ _)).trans ?_
      rw [dist_scale_cone_points, Real.coe_toNNReal _ hStrictNondegeneracy, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit hStrictNondegeneracy
    have h2 := dist_triangle ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (G.largeHeadEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily ⊞₂
        G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily)))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.largeEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily))
    linarith
  have hS : ∀ j < G.N, dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (gc j • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)))
      ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj ↦
    (hDist w sc' g p₀ τ₀ τ₁ (G.selectRCopy j hj) C G₀ e₀ ε₀ (hFc.selectRCopy j hj) inputLiftFamily).2 (gc j) (fun k hk ↦ (hLevelRepresentationFormula j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
    nlinarith
  have hIntermediateComparison : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := tower_pairing_lower_bound_of_shifts w sc' g p₀ G C inputLiftFamily largeLiftFamily hCardNatPos N₀ gc residueCopies hBlockProfilesMutuallyCompatible (fun j hj ↦ hScaledWindowGeOne.1.comp fun x ↦ x ⟨j, hj⟩)
    hκ hB' hS hpos hIntermediateComparison hu
  have hvol := ((w.toPlaceEmbedding p₀).centered_lift_metric_and_slope
    (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) 0).2.1
  have hLogCardModNLeT : Real.log (Fintype.card (modularBasisCoordinates w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hDimLogNZeroLeT
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have idempotent_sub_one_mem_prime_pow : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hSummationOrLowerBound)
  have hsum := mul_le_of_uniform_local_b_lower w p₀ _ hvol (fun (j : Fin G.N) ↦ residueCopies j) hScaledWindowGeOne hTargetNonzero.le hLogCardModNLeT hε idempotent_sub_one_mem_prime_pow (fun j ↦ hcop j j.2)
  have hX : radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold inputEvaluation
    have h0 := box_sum_const_zero (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc radialNorm (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (inputLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (G.X levelTwist.1))
        = dist (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (inputLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (G.X levelTwist.1))
            (finsetBoxFold (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ ↦ (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ levelTwist ∈ Finset.range G.n ×ˢ Finset.univ, dist ((inputLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (G.X levelTwist.1)) 0 :=
          dist_finset_box_fold_le_sum _ _ _
      _ ≤ ∑ levelTwistIndex ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun levelTwist hTagWidthCapacity ↦ shift_scale_tendsto_atTop _ _ _ _
            (G.uniform_input_marginal (Finset.mem_range.1 (Finset.mem_product.1 hTagWidthCapacity).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [hGaloisCardEqDim]
  have hD : dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ShiftedLatticeFiltration.o ≤
      g.β * radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) := by
    rw [(w.toPlaceEmbedding p₀).dist_centered_lift_origin]
    calc radialNorm (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily).centerBySlopeMoment
        ≤ radialNorm (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) :=
          ValuedFiltration.centered_norm_le_norm (w.toPlaceEmbedding p₀).total_valuation_eq_one _
      _ = g.β * radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) := by
          rw [radial_norm_smul, Real.coe_toNNReal _ hStrictNondegeneracy]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos hTargetNonzero a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ hSummationOrLowerBound hab
  have hFanoLeThreeInvCube : fanoBound copyMismatch sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : copyMismatch ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans hCopyMismatchLeTwoInvPow40 (key _ _ (by norm_num))
    have hTopTimeX : copyMismatch * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc copyMismatch * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right hCopyMismatchLeTwoInvPow40 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := FanoErrorBounds.fano_bound_le_two_mul_of_pow_four hCopyMismatchNonneg hε.le hu hx hTopTimeX
    linarith
  have hF0 : 0 ≤ fanoBound copyMismatch sc'.T := Real.sqrt_nonneg _
  have hFourLeLogHundred : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have hLogShearHouseLe : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hJointInputOrErrorBound
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) hHundredLeNewT
    linarith
  have hUPowTwiceHeightLeMZero : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [M, u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have hNormalizedMeasureIdentification : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) hUPowTwiceHeightLeMZero
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hDenominatorCondition : (0 : ℝ) ≤ d := by linarith
  have hTowerHeightRealNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hStepIndexBound : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg hTowerHeightRealNonneg hDenominatorCondition) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left hNormalizedMeasureIdentification hDenominatorCondition
    have hSecondDerivedBound : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right hTowerHeightRealNonneg hDerivedBoundOrVanishing
  have hScaledKappaLeOne : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact hOutsideOrCardBound
  have hQuantityNonneg : 0 ≤ radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily) := dist_nonneg
  exact TowerPairingArithmetic.pairing_le_inv_two_T_of_aggregate (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := fanoBound copyMismatch sc'.T)
    (X := radialNorm (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily))
    (D := dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ShiftedLatticeFiltration.o)
    (comparisonDistanceBound := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (shiftDistanceBound := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.fieldConstant) hHundredLeTime hT' hN1 hN2 hβ hBasisEmbeddingOrPos hTowerHeightRealNonneg hnm hStepIndexBound hκ hScaledKappaLeOne hF0 hFanoLeThreeInvCube hQuantityNonneg hX
    dist_nonneg hD le_rfl le_rfl (by linarith) hConstantLeThreshold hsum

end ShuktaAnalysis.Field.PrimePowerResidueTower
end
open scoped NumberField BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Constructs tower coefficients at a completely split prime with bounded houses, prescribed twisted reductions and a uniform ideal norm bound. -/
theorem exists_tower_coefficients_of_split (w : ShuktaAnalyticData L) (p₀ : LiftedFiltration L) (hs : (p₀.1.P : ℕ) ∈ completelySplitPrimeSet L) R (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.fieldConstant ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (stepAutomorphism R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ ↦
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ ↦ Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ ↦ by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ ↦ by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact prime_mem_residue_hom_ker _
  have hDualVanishesBeforeCutoff : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ ↦ by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (int_span_nat_prime_is_maximal p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm := fun σ ↦
    (abs_norm_eq_and_discr_of_split hs (hDualVanishesBeforeCutoff σ)).1
  obtain ⟨a, ha, hSecondConstraint, hao, hFirstElementHouseLe⟩ :=
    PrimePowerResidueTower.exists_uniformizer_house_le (w.uniform_field_degree_estimates.binary_form_basis_height_bound 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, hRemainingWitnessProperty⟩ :=
    PrimePowerResidueTower.exists_uniformizer_house_le (w.uniform_field_degree_estimates.binary_form_basis_height_bound 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k ↦ if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [hFirstElementHouseLe, hRemainingWitnessProperty]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : stepAutomorphism R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold stepAutomorphism
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : stepAutomorphism R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold stepAutomorphism
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact PrimePowerResidueTower.abs_norm_tower_span_le_prime_pow p₀.1.P e R (fun k ↦ if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, hSecondConstraint⟩
      (fun k hCastLower _ ↦ by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 ↦ hao 𝔯 h1 h2 h3)
      (fun k hCastLower _ 𝔯 h1 h2 h3 ↦ by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
end
