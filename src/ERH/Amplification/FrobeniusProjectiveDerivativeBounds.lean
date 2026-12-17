module

public import ERH.Amplification.ResidueSpliceModuli
public import ERH.NumberFieldTransfer.ResidueTowerCapacity
public import Shukta.DigitFiltration.FourierProfileDerivativeBounds
public import ERH.Amplification.QuarticTileDepthBounds
public import ERH.Amplification.PrimeWindowApproximation
public import ERH.Amplification.NodePairingErrorBounds
public import ERH.Amplification.SplitPrimeSampling
public import ERH.Amplification.ThetaQuadraticContraction
public import ERH.Amplification.NodeInterpolationScales
public import ERH.PrimeEstimate.QuarticDepthIntegrals
public import ERH.PrimeEstimate.QuarticPrimeDiscrepancy
public import ERH.PrimeEstimate.QuarticWindowDiscretization
public import Mathlib
public import ERH.Amplification.TwistedCarryPairingBounds

/-! Compares tiled and twisted Frobenius digit reductions and proves projective derivative and inserted-node pairing bounds with interpolation, entropy, and shear coupling errors. -/

section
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

open Fintype in
/-- The enlarged scale has prescribed error and capacity growth sufficient for combining digit lifts. -/
def IsEnlargedLiftScale (w : ShuktaAnalyticData L) (s sU : DigitApproximationScales) :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.fieldConstant * ((card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (card w.D : ℝ) * s.e ≤ sU.e ∧ (card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

open Fintype in
/-- Constructs compatible adjusted, single level and enlarged lift scales under the required exponent inequalities. -/
theorem exists_compatible_pairing_scales (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : DigitApproximationScales, IsAdjustedPairingScale D a s ∧ IsProfileDropAtAutomorphism s s₁ ∧ IsEnlargedLiftScale w s sU := by
  obtain ⟨-, -, -, -, -, -, hI, hτ, he, -, -, -, hW⟩ := D.power_scale_extension
  set sc := D.refinedScale
  have hT := sc.hundred_le_scale
  have h0 : 0 < sc.T := by linarith
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hG := sc.scale_le_size_bound
  have hE := sc.entropy_drop_pos
  have hG0 : 0 ≤ sc.G := by linarith
  have hc := w.uniform_field_degree_estimates.hundred
  have hc0 : 0 < w.fieldConstant := by linarith
  have hd := w.uniform_field_degree_estimates.generated_integral_le_generic_pairing
  have hcT := hW.2.2.2
  have hCA := hW.2.prime_window_of_exponent_le w h1 (by omega : a ≤ c₁)
  have hu : 0 ≤ (sc.T ^ a)⁻¹ := by positivity
  have hU : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h0]
    nlinarith [pow_le_pow_right₀ h1 (show 3 ≤ a by omega)]
  have hN : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := le_mul_of_one_le_left hu (one_le_pow₀ h1)
  have hm : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    convert hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hc₁)) using 1
    field_simp
    ring
  have hΛ : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (by gcongr; rw [he]; gcongr; omega) sc.weight_normalizer_ge_error_ratio
  have hK1 : (1 : ℝ) ≤ 50 * w.fieldConstant * ((card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hK : 50 * w.fieldConstant * ((card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h3 : ((card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.fieldConstant) ^ 2 := by gcongr; linarith
    have h4 : (200 : ℝ) ≤ w.fieldConstant ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h3 hc0.le, mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ w.fieldConstant ^ 3),
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 5 ≤ 10)]
  have h6 : 60 * (card w.D : ℝ) ≤ sc.T ^ 2 := by
    nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 10 ≠ 0)]
  let s : DigitApproximationScales :=
    { sc with e := (sc.T ^ a)⁻¹, entropy_drop_pos := by positivity, error_le_scale_bound := hN.trans hU
              mismatch_le_error_ratio_pow := hm, weight_normalizer_ge_error_ratio := hΛ }
  let s₁ : DigitApproximationScales :=
    { s with n := 1, one_le_digit_depth := le_rfl, depth_mul_log_endpoint_le := by simpa using sc.log_upperY_le_scaleT }
  let sU : DigitApproximationScales :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.fieldConstant * ((card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             entropy_drop_pos := by positivity, error_le_scale_bound := hU
             scale_le_size_bound := by nlinarith [le_mul_of_one_le_right h0.le (by linarith : 1 ≤ sc.G)]
             mismatch_le_error_ratio_pow := hm.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hN h0.le) 4)
             weight_normalizer_ge_error_ratio := le_trans (pow_le_pow_left₀ (by positivity) (by
               rw [div_le_div_iff₀ (by positivity) (by positivity)]
               linarith [mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹)]) 20) hΛ }
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, hI⟩, hCA.1⟩, hCA⟩⟩, by and_intros <;> rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mul_le_mul_of_nonneg_right h6 hu, ?_, s.log_G_div_e_le_scaleT⟩⟩
  dsimp only [s, sU]
  linarith [mul_le_mul_of_nonneg_right h6 hu, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hT]

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProjectivePairExistence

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
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 4 * a + 6, ?_⟩
  rintro w c c₁ k κ _ _ componentModulus _ commonModulus _ D hc₁ hk hc s s₁
    ⟨hω', hn, hlo', hY', hT, hτ, hG, he, -⟩ ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, hlo₁, hY₁⟩
  obtain ⟨iω, iN, iLo, iY, iT, iτ, hInv, iτ', iE, iE', iG, iB, iW⟩ := D.power_scale_extension
  have hn := hn.trans iN
  have hω := hω'.trans iω
  have hlo := hlo'.trans iLo
  have hY := hY'.trans iY
  simp only [← hT, ← hτ, ← hG] at he iT iτ hInv iτ' iE iE' iG iB
  have hf : cH + 2 ≤ c₁ := by omega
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
  have lift β b (q : ℕ) [NeZero q] (hb : IsBoundedDecreasingDigitProfile s.n b) (hs : D.g.IsLogGridStepProfile b) (hle : ∀ m μ, b m μ ≤ 1) (hl : D.N₀ ≤ q) (hu : q ≤ commonModulus) : Nonempty (w.HasApproximateProjectivePair s β q b) := by
    have hq : s.Y ^ s.n * (D.g.β * s.T) ^ (cH + 2) ≤ q := by
      rw [hY, hn]
      apply le_trans _ (D.aux_prime_product_lower_bound.trans (by exact_mod_cast hl))
      grw [hBase, ← pow_mul]
      gcongr 2
      have := Nat.mul_le_mul_left k hf
      rw [Nat.mul_add c]
      omega
    have hlog : (Fintype.card w.D : ℝ) * Real.log q ≤ s.T := by
      have : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
      grw [hu, D.dim_mul_log_full_modulus_le_z, D.entropy_cap_le_T, hTle]
    obtain ⟨⟨-, hg, -, hlo, -⟩, hp, hf'⟩ := id hW
    have := s.hundred_le_scale
    have h10 : 10 ≤ D.g.β * s.T := by nlinarith
    have hxs : 1 ≤ D.g.β * s.T := by linarith
    have hd₁ : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
    have hd := w.card_basis_index_le_field_constant
    have hdT := hd.trans ((le_self_pow₀ (hd₁.trans hd) (by decide)).trans hf')
    have hY0 : 0 ≤ s.Y := by linarith [s.seven_le_upperY]
    obtain ⟨J⟩ := hS w β s D.g (hW.prime_window_of_exponent_le w hTs (by omega)) b q hb hs hle
      (by grw [← hq]; gcongr; omega)
      (Real.le_exp_of_log_le ((le_mul_of_one_le_left (Real.log_natCast_nonneg q) hd₁).trans hlog))
    have hBG : D.g.β * s.T ^ cH ≤ s.G := by
      apply le_trans _ (by grw [← iB]; gcongr : (D.g.β * s.T) ^ (cH + 2) ≤ s.G)
      rw [mul_pow]
      gcongr
      · exact le_self_pow₀ hβ (by omega)
      · omega
    obtain ⟨J', -⟩ := J.mono w
      ((le_mul_of_one_le_left (by positivity) hβ).trans hBG) hBG he.ge (iτ'.trans (by gcongr; omega)) he.ge
    refine ⟨⟨J', hp.prime_support_in_coordinates w, hb, hle, ?_, ?_, hlog⟩⟩
    · exact TwoStageScaleEstimates.support_mem_Ioo_of_stepProfile hs hβ hg
        ((lt_self_pow₀ (by linarith) (by omega)).trans_le hlo)
    · have h₂ : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * s.T) ^ 2 := by
        linear_combination 10 * D.g.β * hdT + (D.g.β * s.T) * h10
      grw [← hInv]
      rw [le_inv_mul_iff₀' (by positivity)]
      linear_combination hq + s.Y ^ s.n * (h₂ + pow_le_pow_right₀ hxs (Nat.le_add_left 2 cH))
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
    (lift D.σ _ _ (by simpa only [hn] using (D.JB α).prefixAggregate)
      (by
        rw [← EquivariantLimitData.rank_drop_box_prefix_aggregate _ ((D.tiles α).2.1.trans (D.tiles α).2.2)]
        exact StepBoxUnion.prefix_aggregate_is_log_grid_step _)
      (D.JB α).le_one (bounds α).1 (bounds α).2.2.2).some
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
  refine (lift β _ _ (StepBoxUnion.prefix_aggregate_bounded_decreasing _ ?_)
    (StepBoxUnion.prefix_aggregate_is_log_grid_step _) (StepBoxUnion.prefix_aggregate_le_one _)
    (bounds α).2.1 (bounds α).2.2.1).some
  intro i
  have h := ((D.rankProfile α).stepHeight_le_levelCount i).trans (D.profile_depth_le_scale_depth α)
  simp only [hn, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox]
  split_ifs <;> omega

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates

open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field.GaloisShuktaAnalysis

theorem scale_tau_le_one (sc : DigitApproximationScales) : sc.τ ≤ 1 := by
  have := sc.hundred_le_scale
  exact sc.mismatch_le_error_ratio_pow.trans (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le (by linarith)) ((div_le_one (by linarith)).2 (by linarith [sc.errorParam_le_one_div_hundred])))

end ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open DigitProbabilityLemmas Fintype in
/-- Constructs prime power digit reductions for a uniform modular sample while preserving independence from an auxiliary variable. -/
theorem exists_indep_prime_power_digits {sc : DigitApproximationScales} {P}
    (hP : P ∈ w.CoordinateSubspace) (hPsc : P ∈ sc.ω.S) {q : ℕ} [NeZero q]
    (hSize : 10 * (card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {Δ} [Fintype Δ] {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × Gal(L/ℚ) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun _ ↦ w.liftBasisVariable 1 X) ∧
        Indep (fun t i ↦ E i t) Z := by
  classical
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h := pow_le_pow_left₀ hP0 (sc.has_bounded_filtration_support P hPsc).2 sc.n
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hτ1 := PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc
  have hd' : (1 : ℝ) ≤ card w.D := by exact_mod_cast w.one_le_card_basis_index
  have := pow_nonneg hP0 sc.n
  have hDenomFactorization : (P : ℕ) ^ sc.n ≤ q := by exact_mod_cast (by nlinarith : (P : ℝ) ^ sc.n ≤ q)
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero sc.n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n
  obtain ⟨F, quotientSample, hFirstCodeUniform, hFamilyCompatibility, hpr⟩ := locally_uniform_of_interval_shear (σ := Unit) (m := m) (fun _ ↦ w.binaryFormBasisPolynomial 1)
    (q := fun _ ↦ q) (X := fun _ ↦ X) (DigitLiftEquivariance.uniform_unit_family hX) integerNodeProjectiveConv
    (Indep.mono hXZ (fun _ _ h ↦ funext fun _ ↦ h) (determined_by_refl Z)) (fun _ ↦ hDenomFactorization)
  let conjugateResidueHoms := galoisResidueHom (w.primePowerResidueHom P hP sc.n)
  refine ⟨fun i o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F i.1 o) i.2, ⟨?_, fun α τ' ↦ ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (w.bijective_coordinate_prime_galois_eval hP sc.n)
      (locally_uniform_fst_of_pair (E' := fun o (u : Unit) ↦ quotientSample u o)
        (locally_uniform_comp_equiv hFirstCodeUniform (Equiv.arrowProdEquivProdArrow Unit _ _)))
  · have hg : ∀ a : 𝓞 L, w.readIndexedCoordinate P sc.n (τ' • a) = conjugateResidueHoms τ' a := fun a ↦ by
      rw [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP]; rfl
    refine le_trans (measureReal_mono ?_) ((hpr α).trans ?_)
    · intro o ho h
      apply ho
      dsimp only at h ⊢
      rw [hg, ShuktaAnalyticData.liftBasisVariable, h, map_add, map_zsmul, indep_focus_of_reassociated_coords]
      simp only [evalResidueCoordinates, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    simp only [m]
    push_cast
    rw [div_le_iff₀ hq]
    nlinarith
  · refine Indep.mono hFamilyCompatibility (fun ω ω' h ↦ ?_) (determined_by_refl Z)
    funext i
    simp only [show F i.1 ω = F i.1 ω' from congrFun (congrArg (fun p ↦ p.2.1) h) i.1]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TwoTermFiberDecomposition
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Finset StepBoxUnion in
/-- The special fiber sum of the combined profile equals the box convolution of the tile and limit filtrations. -/
theorem special_fiber_sum_eq_tile_box_limit (P : Nat.Primes) (n : ℕ) (g : IsScaledIntegral) (σ : Gal(L/ℚ)) {Lp : ℕ} (rankProfile : EquivariantLimitData g Lp)
    (iA tileEnd : ℕ) (hAuxiliaryWitnessSpec : iA ≤ tileEnd) (htA : tileEnd ≤ g.K) (hA : IsBoundedDecreasingDigitProfile n (g.intervalBlockDigitProfile iA tileEnd))
    (hB : IsBoundedDecreasingDigitProfile n (rankProfile.prefixRankDropProfile iA)) (E : Unit × Gal(L/ℚ) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, IsLocallyUniform (E i)) :
    (finsetBoxFold univ fun i : Unit × Gal(L/ℚ) ↦
        w.toRationalShuktaData.specialFiberDigitFiltration P n (galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) (rankProfile.rankDropPrefixBox iA) i.2).prefixAggregate (E i)) =
      w.toRationalShuktaData.specialFiberDigitFiltration P n (g.intervalBlockDigitProfile iA tileEnd) (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P n (rankProfile.prefixRankDropProfile iA) (E ((), σ)) := by
  classical
  have hIndexLtGridTop := hAuxiliaryWitnessSpec.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [FiniteDigitModels.finset_box_fold_eq_of_unique_nonzero (a := ((), 1)) (mem_univ _) fun i _ hi ↦ ?_]
    · dsimp only
      convert w.toRationalShuktaData.fiber_digit_filtration_weighted_sum P univ ![g.intervalBlockDigitProfile iA tileEnd, rankProfile.prefixRankDropProfile iA] 1
        (fun i _ ↦ by fin_cases i <;> simpa) (hE _) using 2
      · rw [← g.interval_block_box_prefix_aggregate htA, ← rankProfile.rank_drop_box_prefix_aggregate hIndexLtGridTop]
        funext m μ
        simp only [prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, if_true,
          Fin.sum_univ_two, Pi.one_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases h : i < iA
        · simp [h, show ¬ iA ≤ i by omega]
        · simp [h]
      · rw [FiniteDigitModels.finset_box_fold_split_two]
        simp
    · have h1 : i.2 ≠ 1 := fun h ↦ hi (Prod.ext rfl h)
      convert MatrixDefectCalculus.special_fiber_digit_zero_profile w.toRationalShuktaData P n (hE i) using 2
      funext m μ
      simp [prefixAggregate, galoisIndexedStepBoxes, h1]
  · unfold finsetBoxFold
    rw [foldr_box_eq_pair_of_support_two _ (fun h ↦ hσ (congrArg Prod.snd h).symm : ((), (1 : Gal(L/ℚ))) ≠ ((), σ)) (fun i h1 h2 ↦ ?_) _ (nodup_toList _)]
    · simp only [mem_toList, mem_univ, ite_true]
      rw [← g.interval_block_box_prefix_aggregate htA, ← rankProfile.rank_drop_box_prefix_aggregate hIndexLtGridTop]
      congr 2 <;> funext m μ <;>
        simp [prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, hσ, Ne.symm hσ]
    · have ha : i.2 ≠ 1 := fun h ↦ h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h ↦ h2 (Prod.ext rfl h)
      convert MatrixDefectCalculus.special_fiber_digit_zero_profile w.toRationalShuktaData P n (hE i) using 2
      funext m μ
      simp [prefixAggregate, galoisIndexedStepBoxes, ha, hb]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.TwoTermFiberDecomposition
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
private theorem residue_family_coordinate {ν} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × Gal(L/ℚ) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → DigitSampleSpace → 𝓞 L}
    (hE : w.IsApproximateGaloisResidueFamily P n ε E V) i {q : ℕ}
    (Z : DigitSampleSpace → modularBasisCoordinates w.D q) (hV : V i.1 = w.liftBasisVariable 1 Z) :
    w.IsApproximateUniformReduction P n ε (E i) (w.liftBasisVariable i.2 Z) :=
  ⟨uniform_coordinate_of_joint_uniform hE.1 i, by simpa only [hV, ← w.lift_basis_variable_eq_galois_smul] using hE.2 i.1 i.2⟩

open Real Fintype in
/-- A special fiber decomposition into two terms yields approximate digit reductions for the box convolution of their lifts. -/
theorem digit_reduction_box_of_fiber_identity (sc : DigitApproximationScales) (σ : Gal(L/ℚ)) {q : ℕ} [NeZero q] {a1 a2 : ℕ → ℝ → ℝ≥0}
    (a : Unit × Gal(L/ℚ) → ℕ → ℝ → ℝ≥0) {cap err : ℝ}
    (J1 : w.DigitPatternLiftFamily sc.ω 1 q sc.n a1 cap cap err sc.τ err) (J2 : w.DigitPatternLiftFamily sc.ω σ q sc.n a2 cap cap err sc.τ err)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × Gal(L/ℚ) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n)), (∀ i, IsLocallyUniform (E i)) →
      (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) =
        w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a1 (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a2 (E ((), σ)))
    (hω : w.HasFiniteSupportBound sc.ω) (herr : 0 < err) (he : 60 * err ≤ sc.e) (hcap : 1 ≤ cap)
    (hLogInitialComplexityOverError : log (cap / err) ≤ sc.T) (hG : 200 * w.fieldConstant * sc.T * cap ≤ sc.G)
    (Y : DigitSampleSpace → modularBasisCoordinates w.D q) (hY : IsLocallyUniform Y) :
    w.HasCenteredDigitBoxLift sc a (fun _ ↦ w.liftBasisVariable 1 Y) (J1.Y Y ⊞₂ J2.Y Y) := by
  have hT := sc.hundred_le_scale
  have hep := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hdc := w.card_basis_index_le_field_constant
  have hd1 : (1 : ℝ) ≤ card w.D := by exact_mod_cast w.one_le_card_basis_index
  let S := 2 * (cap + 2)
  let B := 2 * cap + w.fieldConstant * 2 * S * log (2 * S / err)
  have hS : S ≤ 6 * cap := by unfold S; linarith
  have hs : 0 ≤ S := by unfold S; positivity
  have hl : 0 ≤ log (2 * S / err) := log_nonneg (by rw [le_div_iff₀ herr]; unfold S; linarith)
  have hL : log (2 * S / err) ≤ 4 * sc.T := by
    grw [show 2 * S / err ≤ 12 * (cap / err) by rw [← mul_div_assoc]; gcongr 1; linarith]
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  obtain ⟨-, -, h0, hB, -⟩ := MatrixDefectCalculus.DivisibilityBounds.scaledShiftCols
    hd1 hdc (by norm_num : (1 : ℝ) ≤ 2) hT hcap hl hL hl hL
  change 0 ≤ B at h0
  have hBG : B ≤ sc.G := hB.trans (by linarith)
  have hc := hd1.trans hdc
  have hX : 100 * cap ≤ w.fieldConstant * sc.T * cap := by nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ sc.T)]
  have hdG : (card w.D : ℝ) ≤ sc.G := hdc.trans (by nlinarith [show 1 ≤ sc.T * cap by bound])
  have hSG : S ≤ sc.G := by linarith
  have key : (card w.D : ℝ) * (8 * S * 2 ^ 3 * B) / (sc.e / 5) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.weight_normalizer_ge_error_ratio
    have hG' := hT.trans sc.scale_le_size_bound
    grw [hdG, hSG, hBG]
    field_simp
    grw [pow_le_one₀ hep.le (show sc.e ≤ 1 by linarith), ← hG']
    norm_num
  obtain ⟨hr, hp⟩ := MatrixDefectCalculus.box_fold_rational_and_reduction_bound w [J1.Y Y, J2.Y Y]
    (N := 2) le_rfl (by decide) id (fun _ ↦ err) _ hω
    (by simp; exact ⟨J1.approx Y hY, J2.approx Y hY⟩) hcap (by positivity) herr (by linarith)
    (by positivity : 0 < sc.e / 5) (by norm_num [S] : S = ((2 : ℕ) : ℝ) * (cap + 2)) (by push_cast; exact key)
  simp at hr hp
  refine ⟨by rw [ValuedFiltration.slope_moment_box_add, J1.slopeMoment w hY, J2.slopeMoment w hY, add_zero],
    ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hr (by linarith) hBG (by linarith), ?_⟩
  refine (((J1.names Y hY).exceptional_bound_of_comparison _ (J2.names Y hY)).exceptional_bound_of_comparison _ hp).mono _ (by linarith) ?_
  rintro P _ ⟨⟨h1, h2⟩, hm⟩ E hE
  change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [ShuktaAnalysis.ShuktaAnalyticData.assembleDigitBox, hcone P E fun i ↦ (residue_family_coordinate w hE i Y rfl).1]
  refine (dist_triangle _ _ _).trans
    ((add_le_add hm ((dist_box_le_sum_dist _ _ _ _).trans (add_le_add (h1 _ (residue_family_coordinate w hE ((), 1) Y rfl)) (h2 _ (residue_family_coordinate w hE ((), σ) Y rfl))))).trans ?_)
  linarith only [he, herr]

/-- An approximate projective pair supplies digit reductions for its evaluation on a uniform sample. -/
theorem digit_reduction_of_projective_pair {sc : DigitApproximationScales} {β : Gal(L/ℚ)} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) :
    w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile β fun _ : Unit ↦ a) (fun _ ↦ w.liftBasisVariable 1 X) (J.Y X) := by
  classical
  refine ⟨J.toDigitPatternLiftFamily.slopeMoment w hX, J.approx X hX, ?_⟩
  refine (J.names X hX).mono _ (sc.errorParam_le_one_div_hundred.trans (by norm_num)) fun P _ hP E hE ↦ ?_
  change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [w.productSpecialFiber_singleGalois_eq_box β P sc.n (b := fun _ : Unit ↦ a) (fun _ ↦ J.prefixAggregate) E hE.1, Finset.univ_unique, finset_box_fold_singleton]
  exact hP _ (residue_family_coordinate w hE ((), β) X rfl)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedEvaluationBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equivariant_combined_evaluation (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) : Eqv fun E ↦ w.boxGaloisLifts J E := by
  intro g E hE
  unfold ShuktaAnalyticData.boxGaloisLifts
  rw [smul_finset_box_fold]
  exact finset_box_fold_congr_on fun i _ ↦ (J i).eqv g E hE

/-- The pairing of a combined evaluation with a partition of its input is independent of the uniform sample chosen. -/
theorem combined_pairing_eq_of_uniform (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) {X X'} (hX : IsLocallyUniform X) (hX' : IsLocallyUniform X') {Γ : Type} (f : modularBasisCoordinates w.D q → Γ) :
    conePairing (w.boxGaloisLifts J X) (kernelPartitionFiltration w.W (f ∘ X)) = conePairing (w.boxGaloisLifts J X') (kernelPartitionFiltration w.W (f ∘ X')) :=
  Eqv.cone_pairing_eq_joint_moment (x := fun E ↦ w.boxGaloisLifts J E) (y := fun E : DigitSampleSpace → modularBasisCoordinates w.D q ↦ kernelPartitionFiltration w.W (f ∘ E)) (equivariant_combined_evaluation w J)
    (fun g E hE ↦ smul_partitionFiltration g (hE.1.comp f)) hX' hX

open Finset in
/-- The combined evaluation norm is bounded by twice the Galois group cardinality times the square root of the scale. -/
theorem combined_norm_le_card_mul_two_sqrt (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {q : ℕ} [NeZero q] {a}
    (J : w.GaloisProjectiveLiftFamily sc q a) {X} (hX : IsLocallyUniform X) :
    radialNorm (w.boxGaloisLifts J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold ShuktaAnalyticData.boxGaloisLifts
  refine (ZeroWeightPairingBounds.radial_norm_finset_box_le_sum w _ _).trans ((sum_le_sum fun τ' _ ↦ (J τ').radial_norm_le_support_radius w hX).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- A mismatch probability at most the inverse fortieth power gives a Fano bound of twice the inverse tenth power. -/
theorem fano_bound_le_two_inv_pow_ten {T x} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    fanoBound x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  refine FanoErrorBounds.fano_bound_le_two_mul_of_pow_four hx0 (by positivity) (hx.trans ?_) (by rwa [inv_pow, ← pow_mul]) ?_
  · rw [one_div]; exact inv_anti₀ two_pos ((by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ (by linarith) (by norm_num)))
  · exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by field_simp)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedEvaluationBounds
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {componentModulus : κ → ℕ} [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace IndependentDigitBoxes

end IndependentDigitBoxes

namespace AuxiliaryPairingBounds

open Fintype Real in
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
  obtain ⟨h1, hω, hT, he, hτ, hG, -, -⟩ := h₁
  obtain ⟨hFiberCondition, hn', hLowerEndpointDef, hY', hUT, hτeq, -, hGeq, hBasisEmbeddingOrPos, hTotalErrorLeOne, log_node_abs_le_sq⟩ := hU
  have hG' : 50 * w.fieldConstant * ((card w.D : ℝ) + 2) ^ 2 * sU.T * s.G ≤ sU.G := by rw [hGeq, hUT]
  obtain ⟨⟨-, hW⟩, -, -, hAnalyticConstantPowBound⟩ := hScaleIntegralRegime
  obtain ⟨-, -, hScalePowLeBeta, hScalePowLeLo, -⟩ := hW
  have hHundredLeTime := s.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ s.T := by linarith
  have hd1 := w.one_le_card_basis_index
  have hd1' : (1 : ℝ) ≤ card w.D := by exact_mod_cast hd1
  have hdc := w.card_basis_index_le_field_constant
  have hc1 := hd1'.trans hdc
  have hc := (le_self_pow₀ hc1 (by norm_num)).trans hAnalyticConstantPowBound
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hScaleTLtLower : s.T < s.lo := by
    refine lt_of_lt_of_le ?_ hScalePowLeLo
    exact (lt_self_pow₀ (by linarith) (by omega : 1 < a)).trans_le (by gcongr; nlinarith)
  have hlo : 1 < s.lo := by linarith
  have hm0 := w.uniform_field_degree_estimates.clearing_integer_le_constant
  have hA := PrefixProbeFiltrations.component_modulus_eq_base_mul_M_mul_v D α
  have hq := D.full_modulus_eq_component_mul_tail α
  let pre o := lowerFrameTruncation (componentModulus α) (Y o)
  let tail o := tailDigits (componentModulus α) (D.v' α) (Y o)
  let outer o := truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)
  let middle o := middleDigits w.m0 (D.M α) (Y o)
  obtain ⟨hUniformPrefixDigits, hUniformTailDigits, hlt⟩ := locally_uniform_pair_iff.1 (uniform_prefix_tail_digits hA hq hY)
  obtain ⟨hUniformMiddleDigits, hUniformSplitOuter, hMiddleIndepSplitOuter⟩ := (locally_uniform_pair_iff (E := middle)
    (E' := commonRefinement outer tail)).1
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
  have hTruncatedOuterFixedByPrefix := hTruncatedOuterFixed.mono (Z' := pre) (by
    intro o o' h
    unfold pre at h
    refine Prod.ext (by simp only [outer, truncatedOuterDigits, h]) (funext fun j ↦ ?_)
    have := congrFun h j
    have hd : w.m0 ∣ componentModulus α := by rw [hA]; exact (dvd_mul_right _ _).mul_right _
    simp only [outer, truncatedOuterDigits, lowerFrameTruncation, ZMod.natCast_eq_natCast_iff'] at this ⊢
    rw [← Nat.mod_mod_of_dvd _ hd, this, Nat.mod_mod_of_dvd _ hd])
  have hPrefixBoxOuterReplication := (w.toExt.replication_bound_smul_box).2.1 _ _ hPairBoxReplication hTruncatedOuterReplication
  have hExpLogEquality := (box_product_identities_of_indep hlt hAN hBN hPairBoxReplication hAF hAllShearsRealizeBlockSum (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) hTailPartitionFixed).2.2
  simp only [box_zero_right, box_zero_left] at hExpLogEquality
  have hSecondWitness := (box_product_identities_of_indep hlt hPairBoxReplication hTruncatedOuterReplication hPrefixBoxOuterReplication hPrefixBoxFixed hTruncatedOuterFixedByPrefix hTailPartitionFixed (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2.2
  simp only [box_zero_right] at hSecondWitness
  have hMiddleEvalFixed := (CombinedEvaluationBounds.equivariant_combined_evaluation w (J α)).idempotent_fixes_image hUniformMiddleDigits
  have hMN : IsNonpositiveOnFixedPoints (w.boxGaloisLifts (J α) middle) :=
    admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _
      (fun τ' ↦ (J α τ').toDigitPatternLiftFamily.replication_bound _ hUniformMiddleDigits) Finset.univ.toList
  have hCancelScalar := (box_product_identities_of_indep hMiddleIndepSplitOuter hMN ((fun p _ ↦ (cone_pairing_zero_left p).le)) (by rwa [box_zero_right]) hMiddleEvalFixed
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (hTruncatedOuterFixed.mono (DigitProbabilityLemmas.determined_by_pair_left _ _)) (hTailPartitionFixed.mono (DigitProbabilityLemmas.determined_by_pair_right _ _))).2.2
  simp only [box_zero_right, box_zero_left] at hCancelScalar
  have key := Setoid.ext_iff.mp (ker_outer_digits_eq_ker_split_outer (D := w.D) hA hq)
  have hPR : IsDeterminedBy (commonRefinement outer tail)
      (fun o ↦ outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h ↦ (key _ _).1 h
  rw [← (partition_joint_eq_box_of_indep (W := w.W) hct).1, partitionFiltration_eq_of_mutual_factor hPR fun o o' h ↦ (key _ _).2 h] at hCancelScalar
  refine (dist_triangle _ ((((tileProjectivePair α).Y pre) ⊞₂ ((twistedPrefixPair α).Y pre ⊞₂
    kernelPartitionFiltration w.W tail)) ⊞₂ kernelPartitionFiltration w.W outer) _).trans
    (add_le_add ?_ ?_)
  · refine (dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_)
    rw [dist_self, zero_add]
    refine w.dist_box_near_minimizers_affine_le (JB α).prime_support_in_coordinates hc (ν := Unit) ?_ ?_ (CombinedDigitReductions.digit_reduction_of_projective_pair w (twistedPrefixPair α) hUniformPrefixDigits) (CombinedDigitReductions.digit_reduction_of_projective_pair w (JB α) hY) hUniformTailDigits.1 hUniformTailDigits ?_
      (fun _ c ↦ ((componentModulus α) : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
    · intro i
      unfold singleAutomorphismProfile
      split_ifs
      exacts [(JB α).prefixAggregate, Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _]
    · intro i k μ
      unfold singleAutomorphismProfile
      split_ifs
      exacts [(JB α).le_one k μ, by simp]
    · rw [card_fun, ZMod.card, Nat.cast_pow, log_pow]
      have hl := log_le_log (by exact_mod_cast NeZero.pos (D.v' α)) (Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) (Dvd.intro_left _ hq.symm)) : ((D.v' α : ℕ) : ℝ) ≤ commonModulus)
      have hlq := (JB α).log_modulus_le_budget
      have hTopPowFourLeG := s.scale_le_size_bound
      have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (card w.D))
      push_cast
      linarith
    · intro _
      rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦ ht (by
        simpa only [Nat.cast_one, one_mul] using CombinedDigitReductions.lift_eq_prefix_add_mul_tail hq (w.binaryFormBasisPolynomial 1) (Y t))]
      linarith [s.mismatch_tolerance_pos]
    · intro P hP
      exact CombinedDigitReductions.exists_indep_prime_power_digits w ((JB α).prime_support_in_coordinates hP)
        hP (twistedPrefixPair α).hat hUniformPrefixDigits hUniformTailDigits.1 hlt
  · rw [hExpLogEquality, hSecondWitness, ← hCancelScalar]
    refine (dist_box_same_right_le _ _ _).trans ?_
    obtain ⟨hmid, hDecompositionEq, hind⟩ := locally_uniform_pair_iff.1 (uniform_middle_truncated_outer_digits hA hq hY)
    have : (0 : ℝ) < w.m0 := Nat.cast_pos.mpr (NeZero.pos _)
    have : (0 : ℝ) < D.v₁ := Nat.cast_pos.mpr (NeZero.pos _)
    have hTG := s.scale_le_size_bound
    have hT2 := sU.hundred_le_scale
    have he0 := s.entropy_drop_pos
    have hG0 : 0 < s.G := by linarith
    have hd2 : 50 * w.fieldConstant * (card w.D : ℝ) ^ 2 * sU.T * s.G ≤ sU.G := by
      refine le_trans ?_ hG'; gcongr; linarith
    have h4 : 200 * w.fieldConstant * sU.T * s.G ≤ sU.G := by
      refine le_trans ?_ hG'
      rw [show (200 : ℝ) = 50 * 2 ^ 2 by norm_num, mul_right_comm 50]
      gcongr; linarith
    have hNewPrimeSupportValid := hFiberCondition ▸ hω ▸ (tileProjectivePair α).prime_support_in_coordinates
    have lift {σ q} [NeZero q] {b} (F : w.DigitPatternLiftFamily s.ω σ q s.n b s.G s.G s.e s.τ s.e) :
        ∃ K : w.DigitPatternLiftFamily sU.ω σ q sU.n b s.G s.G s.e sU.τ s.e, K.Y = F.Y := by
      rw [hFiberCondition, hn', hτeq]
      exact ⟨F, rfl⟩
    choose ζ hζ using fun τ₀ ↦ lift (J α τ₀).toDigitPatternLiftFamily
    have hx := w.near_minimizer_of_digit_lift_box_sum (sc := sU) (ν := Unit) (ι := Gal(L/ℚ)) Finset.univ
      (by rw [Finset.card_univ, w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]) hd1 (fun τ₀ ↦ ((), τ₀)) (fun i _ j _ h ↦ congrArg Prod.snd h)
      (fun i ↦ (galoisIndexedStepBoxes D.σ (D.g.intervalBlockBox (D.iA α) (D.tileEnd α)) ((D.rankProfile α).rankDropPrefixBox (D.iA α)) i.2).prefixAggregate) (fun i h ↦ absurd rfl (h i.2 (Finset.mem_univ _)))
      (fun i ↦ hn' ▸ (J α i.2).prefixAggregate) ζ hNewPrimeSupportValid he0.le _ (fun _ _ ↦ hmid) (fun _ ↦ w.liftBasisVariable 1 middle) (fun _ _ ↦ rfl)
      he0 hTotalErrorLeOne hBasisEmbeddingOrPos (by linarith) log_node_abs_le_sq (by linarith [add_one_le_exp sU.T]) hd2
    simp only [hζ] at hx
    have hA1 := h1 ▸ (tileProjectivePair α).prefixAggregate
    obtain ⟨J₀, hJ₀⟩ : ∃ J' : w.DigitPatternLiftFamily s.ω 1 (componentModulus α) 1 (D.g.intervalBlockDigitProfile (D.iA α) (D.tileEnd α)) s.G s.G s.e s.τ s.e, J'.Y = (tileProjectivePair α).Y := by
      rw [← hω, ← h1, ← hG, ← he, ← hτ]; exact ⟨(tileProjectivePair α).toDigitPatternLiftFamily, rfl⟩
    obtain ⟨J₁', hJ₁'⟩ := J₀.raise_order_at_node w hA1 s.one_le_digit_depth
    obtain ⟨K₁, hK₁⟩ := lift J₁'
    obtain ⟨K₂, hK₂⟩ := lift (twistedPrefixPair α).toDigitPatternLiftFamily
    have hx' := CombinedDigitReductions.digit_reduction_box_of_fiber_identity w sU D.σ _ K₁ K₂
      (fun P E hE ↦ TwoTermFiberDecomposition.special_fiber_sum_eq_tile_box_limit w P sU.n D.g D.σ (D.rankProfile α) (D.iA α) (D.tileEnd α) (D.tiles α).2.1 (D.tiles α).2.2
        ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm ↦ hA1.2.2.2 m (sU.one_le_digit_depth.trans hm)⟩ (hn' ▸ (twistedPrefixPair α).prefixAggregate) E hE)
      hNewPrimeSupportValid he0 (by linarith [mul_le_mul_of_nonneg_right hd1' he0.le]) (by linarith) log_node_abs_le_sq h4 _ hUniformPrefixDigits
    rw [hK₁, hK₂, hJ₁', hJ₀] at hx'
    refine w.dist_box_near_minimizers_affine_le hNewPrimeSupportValid (hc.trans hUT.ge) (ν := Unit) (fun i ↦ hn' ▸ (J α i.2).prefixAggregate)
      (fun i k μ ↦ (J α i.2).le_one k μ) hx hx' hDecompositionEq.1 hDecompositionEq ?_ (fun _ c ↦ outerDigitShift (w.binaryFormBasisPolynomial 1) w.m0 (D.M α) c) (m := w.m0)
      (NeZero.pos w.m0) (by rw [hLowerEndpointDef]; linarith) ?_ ?_
    · rw [card_prod, card_fun, card_fun, ZMod.card, ZMod.card]
      push_cast
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
      have hvm : (D.v₁ : ℝ) * w.m0 ≤ (componentModulus α) := by
        rw [hA, mul_comm]
        push_cast
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast NeZero.one_le)
      have hl : log D.v₁ + log w.m0 ≤ log (componentModulus α) := by
        rw [← log_mul (by positivity) (by positivity)]
        exact log_le_log (by positivity) hvm
      have hlq := (tileProjectivePair α).log_modulus_le_budget
      rw [hT] at hlq
      have hTopPowFourLeG := sU.scale_le_size_bound
      have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (card w.D))
      linarith
    · intro _
      rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦
        ht (lift_prefix_eq_middle_add_outer_shift hA hq (w.binaryFormBasisPolynomial 1) (Y t))]
      linarith [sU.mismatch_tolerance_pos]
    · intro P hP
      exact CombinedDigitReductions.exists_indep_prime_power_digits w (hNewPrimeSupportValid hP)
        hP (hY' ▸ hn' ▸ hτeq ▸ (J α 1).hat) hmid hDecompositionEq.1 hind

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
    (q : ℕ → ℕ) [∀ k, NeZero (q k)] (a : ℕ → Gal(L/ℚ) → ℕ → ℝ → ℝ≥0) G₀ e₀ ε₀ :=
  ∀ r k σ, w.DigitPatternLiftFamily sc.ω σ (q k) sc.n (a r σ) G₀ G₀ e₀ sc.τ ε₀

/-- The natural tower level represented by an optional side index, with the empty slot denoting the cut. -/
def levelOfSlot (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

/-- The prefix aggregate of the step profile selected by a tower slot and a Galois automorphism. -/
def profileAtSlot {g : IsScaledIntegral} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ShiftedLatticeFiltration g n G.n τ₀ τ₁ ϑ) k :
    Option (Fin k ⊕ Fin (G.n - k)) × Gal(L/ℚ) → ℕ → ℝ → ℝ≥0 :=
  fun i ↦ (C.S (G.n - G.levelOfSlot k i.1) i.2).prefixAggregate

/-- Inserts a value at the cut and uses the supplied tower family on both sides. -/
def familyAtCut k (side : ℕ → DigitSampleSpace → 𝓞 L) (v : DigitSampleSpace → 𝓞 L) :
    Option (Fin k ⊕ Fin (G.n - k)) → DigitSampleSpace → 𝓞 L :=
  fun α ↦ α.elim v fun β ↦ side (G.levelOfSlot k (some β))

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : IsScaledIntegral} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section HasApproximateDigitReductions
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

end HasApproximateDigitReductions

theorem card_galois_eq_card_basis (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_basis_index_eq_finrank, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : IsScaledIntegral} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section HybridReindexing
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The family using original lifted tower inputs below a threshold and the supplied replacement values from that threshold onward. -/
def spliceTowerValues (v : ℕ → DigitSampleSpace → 𝓞 L) (h j : ℕ) : DigitSampleSpace → 𝓞 L := if j < h then fun o ↦ liftModularBasisVector b (G.X j o) else v j

end HybridReindexing

/-- The box sum of the tower evaluations admits the approximate reductions prescribed by the step profiles. -/
private theorem digit_reduction_tower_box_sum (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : LiftedFiltration L} {cap err eps : ℝ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ cap err eps) (hnpos : 0 < G.n)
    {I : Type} [Fintype I] (f : ℕ → I) (d : I → ℕ)
    (df : ∀ j < G.n, d (f j) = j) (fd : ∀ i, d i < G.n → f (d i) = i)
    (q : ℕ → ℕ) [∀ k, NeZero (q k)]
    (liftFamily : TowerLiftFamily w sc q (fun r σ ↦ (C.S r σ).prefixAggregate) cap err eps)
    (Z : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (q k)) (hZ : ∀ k < G.n, IsLocallyUniform (Z k))
    (V : I → DigitSampleSpace → 𝓞 L) (hV : ∀ k < G.n, V (f k) = w.liftBasisVariable 1 (Z k)) :
    w.HasCenteredDigitBoxLift sc (fun i : I × Gal(L/ℚ) ↦ (C.S (G.n - d i.1) i.2).prefixAggregate) V
      (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦ (liftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (Z levelTwist.1)) := by
  classical
  let s := Finset.range G.n ×ˢ (Finset.univ : Finset Gal(L/ℚ))
  have hm : ∀ i ∈ s, i.1 < G.n := by simp [s]
  let e := Prod.map f (id : Gal(L/ℚ) → _)
  have key := w.near_minimizer_of_digit_lift_box_sum (sc := sc) (q := fun i ↦ q i.1) s
    (by rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
    (Nat.mul_pos (Nat.succ_pos _) w.card_basis_index_pos) e
    (fun i hi j hj h ↦ Prod.ext (by simpa [e, df _ (hm _ hi), df _ (hm _ hj)] using congrArg (d ∘ Prod.fst) h) (congrArg (fun z : I × _ ↦ z.2) h))
    (fun i ↦ (C.S (G.n - d i.1) i.2).prefixAggregate) (by
      rintro ⟨i, σ⟩ h
      by_cases hi : d i < G.n
      · exact (h (d i, σ) (by simp [s, hi]) (Prod.ext (fd i hi) rfl)).elim
      · dsimp only
        rw [Nat.sub_eq_zero_of_le (le_of_not_gt hi)]
        funext m μ
        exact Finset.sum_eq_zero fun j _ ↦ by rw [C.binary_eq_zero_of_ne_nonzero _ j, ite_eq_right (by omega)])
    (fun _ ↦ (C.S _ _).prefix_aggregate_bounded_decreasing (C.final_family_le_partition _ _))
    (fun i ↦ liftFamily (G.n - d (f i.1)) i.1 i.2) hF.scale_capacity_bound.2.2.1.2.1
    ((Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P).trans ((liftFamily G.n 0 1).names _ (hZ 0 hnpos)))
    (fun i ↦ Z i.1) (fun i hi ↦ hZ _ (hm i hi)) V (fun i hi ↦ hV _ (hm i hi))
    hF.lift_error_pos (by push_cast; linarith [hF.share]) (by push_cast; linarith [hF.total_lift_error_le_scale])
    hF.one_le_lift_capacity hF.log_lift_ratio_le_T
    (by push_cast; nlinarith [hF.card_le, Real.add_one_le_exp sc.T]) (by push_cast; linarith [hF.lift_capacity_le_scale])
  convert key using 1
  exact finset_box_fold_congr_on fun i hi ↦
    congrArg (fun j ↦ (liftFamily (G.n - j) i.1 i.2).Y (Z i.1)) (df _ (hm _ hi)).symm

/-- Telescopes local distance bounds for individual replacements to compare the full replacement evaluation with the original tower evaluation. -/
theorem place_dist_le_of_tower_step_bounds (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : LiftedFiltration L} {cap err eps : ℝ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ cap err eps) {Y : Type*} [PseudoMetricSpace Y] (ν : w.W.M.F → Y) (v : ℕ → DigitSampleSpace → 𝓞 L) (optionModulus : ℕ → ℕ) [∀ j, NeZero (optionModulus j)]
    (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) cap err eps)
    (replacementLiftFamily : TowerLiftFamily w sc optionModulus (fun r σ ↦ (C.S r σ).prefixAggregate) cap err eps)
    (hu : ∀ j < G.n, IsLocallyUniform fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o))
    (hiv : ∀ j < G.n, w.liftBasisVariable 1 (fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o)) = v j)
    (hPlaceSingleStep : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (v k)) x' →
      dist (ν x') (ν x) ≤ g.β / sc.T) :
    dist (ν (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦
        (replacementLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus levelTwist.1) (v levelTwist.1 o)))
      (ν (G.inputEvaluation w _ inputLiftFamily)) ≤
      G.n * g.β / sc.T := by
  classical
  let q (input : Bool) (k : ℕ) := if input then G.inputModulus k else optionModulus k
  haveI (input : Bool) (k : ℕ) : NeZero (q input k) := by
    cases input <;> dsimp [q] <;> infer_instance
  let J (input : Bool) (r k : ℕ) (σ : Gal(L/ℚ)) :
      w.DigitPatternLiftFamily sc.ω σ (q input k) sc.n (C.S r σ).prefixAggregate cap cap err sc.τ eps :=
    match input with
    | true => inputLiftFamily r k σ
    | false => replacementLiftFamily r k σ
  let Z (input : Bool) (k : ℕ) : DigitSampleSpace → modularBasisCoordinates w.D (q input k) :=
    match input with
    | true => G.X k
    | false => fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus k) (v k o)
  let s : Finset (ℕ × Gal(L/ℚ)) := Finset.range G.n ×ˢ Finset.univ
  let Q (h : ℕ) := finsetBoxFold s fun p ↦ (J (decide (p.1 < h)) (G.n - p.1) p.1 p.2).Y (Z (decide (p.1 < h)) p.1)
  have hSplice : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C r) (G.familyAtCut r (G.spliceTowerValues v r) (G.spliceTowerValues v h r)) (Q h) := by
    intro r hr h h1 h2
    let f (i : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
      if a : i < r then some (.inl ⟨i, a⟩) else if i = r then none
      else some (.inr ⟨min (i - r - 1) (G.n - r - 1), by omega⟩)
    have df i (hi : i < G.n) : G.levelOfSlot r (f i) = i := by
      unfold f
      split_ifs <;> simp [levelOfSlot] <;> omega
    have fd (i) (_ : G.levelOfSlot r i < G.n) : f (G.levelOfSlot r i) = i := by
      rcases i with _ | a | b <;> simp only [levelOfSlot, f] <;> split_ifs <;> first | omega | simp [Fin.ext_iff] <;> omega
    refine digit_reduction_tower_box_sum w G C hF (Nat.zero_lt_of_lt hr) f (G.levelOfSlot r) df fd
      (fun i ↦ q (decide (i < h)) i) (fun t i ↦ J (decide (i < h)) t i)
      (fun i ↦ Z (decide (i < h)) i) (fun i hi ↦ ?_) _ (fun i hi ↦ ?_)
    · cases decide (i < h)
      exacts [hu i hi, G.uniform_input_marginal hi]
    · refine Eq.trans (b := G.spliceTowerValues v h i) ?_ ?_
      · have e := df i hi
        generalize f i = j at e ⊢
        rcases j with _ | a | b <;> simp only [levelOfSlot] at e <;> subst i <;>
          simp [familyAtCut, levelOfSlot, spliceTowerValues] <;> grind
      have (b : Bool) : (if b then w.liftBasisVariable 1 (G.X i) else v i) = w.liftBasisVariable 1 (Z b i) := by
        cases b
        exacts [(hiv i hi).symm, rfl]
      simpa only [spliceTowerValues, decide_eq_true_eq] using this (decide (i < h))
  have step := fun k hk ↦ by
    apply hPlaceSingleStep k hk
    · simpa only [spliceTowerValues, ite_eq_left (Nat.lt_succ_self k)] using hSplice k hk (k + 1) (Nat.le_succ _) le_rfl
    · simpa only [spliceTowerValues, ite_eq_right (lt_irrefl k)] using hSplice k hk k le_rfl (Nat.le_succ _)
  have hn : Q G.n = G.inputEvaluation w _ inputLiftFamily :=
    finset_box_fold_congr_on fun p hp ↦ congrArg (fun input ↦ (J input (G.n - p.1) p.1 p.2).Y (Z input p.1)) (decide_eq_true (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
  rw [← hn, mul_div_assoc]
  exact (dist_le_range_sum_dist (fun h ↦ ν (Q h)) G.n).trans ((Finset.sum_le_sum fun i hi ↦ step i (Finset.mem_range.1 hi)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem tower_prime_power_bounds (sc : DigitApproximationScales) {n d p r B : ℕ} [NeZero r]
    (hd : (1 : ℝ) ≤ d) (hr : (r : ℝ) ≤ B)
    (h : 4 * ((n : ℝ) + 1) * d * (p : ℝ) ^ sc.n / r ≤ sc.τ / 8) :
    p ^ sc.n ≤ B ∧ (d : ℝ) * (p : ℝ) ^ sc.n / B ≤ sc.τ / 4 := by
  have hq : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : (d : ℝ) * (p : ℝ) ^ sc.n / r ≤ sc.τ / 4 := by
    rw [mul_assoc, mul_div_assoc] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ (d : ℝ) * (p : ℝ) ^ sc.n / r by positivity]
  refine ⟨?_, (div_le_div_of_nonneg_left (by positivity) hq hr).trans hx⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  nlinarith [(div_le_iff₀ hq).1 hx, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) sc.n,
    LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc]

open Fintype in
/-- Bounds the displacements from the input evaluation caused by large residue replacement or a tower translation. -/
theorem place_dist_large_and_shifted_inputs_le (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral)
    (p₀ : LiftedFiltration L) (τ₀ τ₁ : Gal(L/ℚ)) (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (cap err eps : ℝ),
    G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ cap err eps →
    ∀ (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) cap err eps),
    (∀ (largeLiftFamily : TowerLiftFamily w sc G.M (fun r σ ↦ (C.S r σ).prefixAggregate) cap err eps),
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.largeEvaluation w _ largeLiftFamily))
          ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w _ inputLiftFamily)) ≤
        G.n * g.β / sc.T) ∧
    ∀ (γ : DigitRenamingGroup),
      (∀ k < G.n, renameDigits γ (G.X k) = w.translateBasisVariable 1 (G.X k) fun o ↦ G.suffixProduct k * w.liftBasisVariable 1 G.R o) →
      dist ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • (γ • G.inputEvaluation w _ inputLiftFamily)))
          ((w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • G.inputEvaluation w _ inputLiftFamily)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, H⟩ := hR
  refine ⟨c, fun w sc g p s t G C R z eps hF inputLiftFamily ↦ ?_⟩
  let ν := fun y : w.W.M.F ↦ (w.toPlaceEmbedding p).centeredFiltrationLift (g.β.toNNReal • y)
  let S k f v := ∀ x x' : w.W.M.F, w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k f (w.liftBasisVariable 1 (G.X k))) x →
    w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k f v) x' → dist (ν x') (ν x) ≤ g.β / sc.T
  have hc : ∀ k < G.n, S k (G.largeHybrid k) (G.has_nontrivial_field_element k) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → S k (G.smallHybrid c' k) (G.small (G.scaledRTop c') k) := open TowerCoordinateSplit in fun k hk ↦ by
    classical
    let r := G.n - 1 - k
    let σ := stepAutomorphism G.n s t r
    let j : Fin (G.n - k) := ⟨0, by omega⟩
    have hj0 : (j : ℕ) = 0 := rfl
    have hr : r < G.n := by omega
    have e1 : G.n - G.levelOfSlot k none = r + 1 := by simp only [levelOfSlot, r]; omega
    have e2 : G.n - G.levelOfSlot k (some (.inr j)) = r := by simp [levelOfSlot, hj0, r]; omega
    have hU := uniform_pair_and_remaining_selected G hk
    have stepBound := H w sc g hF.scale_capacity_bound p (hF.place_prime_eq_tower_prime ▸ hF.base_prime_le_T) (Fin k) (Fin (G.n - k)) j
      (by rw [card_option, card_sum, card_fin, card_fin, Nat.add_sub_of_le hk.le]; push_cast; nlinarith [hF.card_le, Nat.cast_nonneg (α := ℝ) (card w.D)]) σ
      (fun i ↦ C.S (G.n - G.levelOfSlot k i.1) i.2) (fun _ _ ↦ C.field_equiv_apply_eq_pow _ _ _) (fun _ _ ↦ C.final_family_le_partition _ _ _) (C.l r) (C.Lw r)
      (fun i h1 h2 ↦ by rw [e1, e2, C.active_profile_step _ hr i, ite_eq_left ⟨h1, h2⟩])
      (fun i h ↦ by rw [e1, e2, C.active_profile_step _ hr i, ite_eq_right (by omega), add_zero])
      (by rw [hF.place_prime_eq_tower_prime]; exact C.middle_regime_residual _ hr)
      (fun τ' hτ' i ↦ by rw [e1, e2, C.inactive_profile_unchanged _ hr τ' hτ'])
      (G.inputModulus k) (LowerInputs G k) (UpperInputs G k) (G.X k) (low G k) (high G k)
      (card_lower_inputs_le_exp_T hF k) (card_upper_inputs_le_exp_T hF k) hU
    have hX := hU.1.comp fun t ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) t.1
    have cut (f : ℕ → DigitSampleSpace → 𝓞 L) (g : Fin k ⊕ Fin (G.n - k) → DigitSampleSpace → 𝓞 L) (h : ∀ i, g i = f (signedRelRank G k i)) v :
        G.familyAtCut k f v = fun α ↦ α.elim v g := by
      funext α
      rcases α with _ | a | b
      exacts [rfl, (h (.inl a)).symm, (h (.inr b)).symm]
    refine ⟨fun x x' hx hx' ↦ ?_, fun c' hc' x x' hx hx' ↦ ?_⟩
    · rw [cut _ _ (lift_large_side_eq_hybrid G hk)] at hx hx'
      have e : w.liftBasisVariable 1 (largeSideSample G k (.inr j)) = G.has_nontrivial_field_element (k + 1) :=
        (lift_large_side_eq_hybrid G hk (.inr j)).trans (ite_eq_right (by simp [signedRelRank, hj0]))
      rw [dist_comm]
      exact stepBound (largeSideModulus G k) (largeSideSample G k) (uniform_large_side_sample G hk) (large_side_inl_factors_through_low G hk)
        (large_side_inr_factors_through_high G hk) (fun γ ↦ ⟨scale_lower_bound_le_large_side_modulus hF hk γ, dim_mul_log_large_side_le_T hF hk γ⟩)
        (fun P hP ↦ exists_large_side_digit_reduction hF hk hP) (first_large_side_mul_pow_le_input hF hk j hj0) (dim_mul_log_input_modulus_le_T hF k)
        0 ((G.s : ℕ) : 𝓞 L) (by simp) (by
          rw [show σ • ((G.s : ℕ) : 𝓞 L) = (G.s : ℕ) from map_natCast (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ) G.s, map_natCast,
            CharP.cast_eq_zero_iff (primeFieldAlgClosure p.1.P) (p.1.P : ℕ), hF.place_prime_eq_tower_prime]
          exact dvd_pow_self _ (by have := G.one_le_tower_exponent; omega))
        (log_one_add_house_zero_le_T hF) (log_one_add_house_stride_le_T hF hk)
        (w.liftBasisVariable 1 (G.X k)) (G.has_nontrivial_field_element k) hX
        (G.lift_reduce_large_eq hk.le ▸ (G.uniform_large_coords hk.le).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)))
        (by rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by simp)]; linarith [sc.mismatch_tolerance_pos])
        (e ▸ (G.prob_large_step_failure_le hk).trans (dim_div_u_le_tau_quarter hF)) x x' hx hx'
    · rw [cut _ _ (lift_small_side_eq_hybrid G hc' hk)] at hx hx'
      have e : w.liftBasisVariable 1 (smallSideSample G c' k (.inr j)) = G.smallHybrid c' k (k + 1) :=
        lift_small_side_eq_hybrid G hc' hk (.inr j)
      rw [dist_comm]
      exact stepBound (smallSideModulus G k) (smallSideSample G c' k) (uniform_small_side_sample G hc' hk) (small_side_inl_factors_through_low G c' hk)
        (small_side_inr_factors_through_high G c' hk) (fun γ ↦ ⟨scale_lower_bound_le_small_side_modulus hF hk γ, dim_mul_log_small_side_le_T hF hk γ⟩)
        (fun P hP ↦ exists_small_side_digit_reduction hF hc' hk hP) (first_small_side_mul_pow_le_input hF hk j hj0) (dim_mul_log_input_modulus_le_T hF k)
        0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) (by simp) (by
          split_ifs
          · exact hF.twisted_pi_reduces_to_zero k hk
          · rw [smul_mul', map_mul, hF.twisted_pi_reduces_to_zero k hk, zero_mul])
        (log_one_add_house_zero_le_T hF) (log_one_add_house_small_coeff_le_T hF hk hc')
        (w.liftBasisVariable 1 (G.X k)) (G.small (G.scaledRTop c') k) hX
        (G.lift_reduce_small_eq hc' hk ▸ (G.uniform_small_coords hc' hk).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)))
        (by rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by simp)]; linarith [sc.mismatch_tolerance_pos])
        (by
          rw [e]
          refine le_trans (DigitProbability.uniform_event_prob_mono fun o h ↦ ?_) ((G.prob_small_step_failure_le hc' hk).trans (one_div_u_le_tau_quarter hF))
          rcases Nat.eq_or_lt_of_le hk with h1 | h1
          · simpa only [smallHybrid, ite_eq_right (show ¬ k + 1 < k by omega), ite_eq_left h1,
              ite_eq_right (show ¬ k + 1 < G.n by omega), small, Nat.sub_eq_zero_of_le h1.ge,
              smallResidueRec, scaledRTop, mul_assoc] using h
          · simpa [smallHybrid, h1, h1.ne] using h) x x' hx hx'
  refine ⟨fun largeLiftFamily ↦
    place_dist_le_of_tower_step_bounds w G C hF ν G.has_nontrivial_field_element G.M inputLiftFamily largeLiftFamily
      (fun j hj ↦ G.uniform_large_coords hj.le) (fun j hj ↦ G.lift_reduce_large_eq hj.le)
      (fun k hk ↦ (hc k hk).1), fun γ hγ ↦ ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hCardNatPos | hnpos
  · simp [inputEvaluation, hCardNatPos, finsetBoxFold, digit_smul_zero]
  obtain ⟨δ, hActionToZeroTop, -, -, -, hShiftRFailureLe⟩ := G.exists_action_realizing_small_residues
  have hPlaceActionEq : ∀ (h : DigitRenamingGroup) (y : w.W.M.F), ν (h • y) = (w.localSubspaceAction p).actSpacePt h (ν y) := by
    intro h y
    unfold ν
    rw [← smul_comm h]
    exact w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p h (g.β.toNNReal • y)
  let x := G.inputEvaluation w _ inputLiftFamily
  let indices := Finset.range G.n ×ˢ (Finset.univ : Finset Gal(L/ℚ))
  let J (i : ℕ × Gal(L/ℚ)) := inputLiftFamily (G.n - i.1) i.1 i.2
  let smallEval (c' : ℤ) := finsetBoxFold indices fun i ↦
    (J i).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus i.1) (G.small (G.scaledRTop c') i.1 o)
  let W k := renameDigits δ (renameDigits γ (G.X k))
  let P1 := finsetBoxFold indices fun i ↦ (J i).Y (W i.1)
  have hmem : ∀ i ∈ indices, i.1 < G.n := by simp [indices]
  have hTopMomentZero : G.scaledRTop 0 = fun _ ↦ 0 := by ext; simp [scaledRTop]
  have hAuxiliaryCardBound : δ • x = (smallEval 0) := by
    show δ • finsetBoxFold _ _ = _
    rw [smul_finset_box_fold]
    refine finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ ?_
    have hk' := hmem levelTwist hTagWidthCapacity
    rw [(J levelTwist).eqv δ (G.X levelTwist.1) (G.uniform_input_marginal hk'), hActionToZeroTop levelTwist.1 hk', hTopMomentZero]
  have hP1 : δ • γ • x = P1 := by
    show δ • γ • finsetBoxFold _ _ = _
    rw [smul_finset_box_fold, smul_finset_box_fold]
    refine finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ ?_
    have hu := G.uniform_input_marginal (hmem levelTwist hTagWidthCapacity)
    rw [(J levelTwist).eqv γ (G.X levelTwist.1) hu, (J levelTwist).eqv δ _ (hu.renameDigits γ)]
  have iso : dist (ν (γ • x)) (ν x) = dist (ν P1) (ν (smallEval 0)) := by
    rw [← hP1, ← hAuxiliaryCardBound, hPlaceActionEq δ (γ • x), hPlaceActionEq δ x]
    exact (((w.localSubspaceAction p).actSpacePt_isometry δ).dist_eq _ _).symm
  have hScaledPairingBound : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (smallEval c')) (ν x) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v j := if j = G.n then w.liftBasisVariable 1 G.R else G.small (G.scaledRTop c') j
    have statusFlagWeight : ∀ j < G.n, v j = G.small (G.scaledRTop c') j := fun j hj ↦ ite_eq_right (by omega)
    have key := place_dist_le_of_tower_step_bounds w G C hF ν v G.inputModulus inputLiftFamily inputLiftFamily
      (fun j hj ↦ statusFlagWeight j hj ▸ G.uniform_small_coords hc' hj)
      (fun j hj ↦ statusFlagWeight j hj ▸ G.lift_reduce_small_eq hc' hj)
      (fun k hk x x' h1 h2 ↦ (hc k hk).2 c' hc' x x' h1 (statusFlagWeight k hk ▸ h2))
    rwa [finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ by
      rw [statusFlagWeight levelTwist.1 (hmem levelTwist hTagWidthCapacity)]] at key
  have hd : (1 : ℝ) ≤ card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hRef : dist (ν P1) (ν (smallEval 1)) ≤ g.β * (20 * sc.e) := by
    refine ((w.toPlaceEmbedding p).centered_lift_metric_and_slope _ _).1.trans ((ValuedFiltration.centered_dist_le_dist (w.toPlaceEmbedding p).total_valuation_eq_one _ _).trans ?_)
    rw [dist_scale_cone_points, Real.coe_toNNReal _ g.base_scale_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ g.base_scale_pos.le
    have hω := hF.scale_capacity_bound.2.2.1.2.1
    have hScaledRTopOne : G.scaledRTop 1 = w.liftBasisVariable 1 G.R := by
      funext o
      simp [scaledRTop]
    have hu : (0 : ℝ) < G.u := by exact_mod_cast NeZero.pos G.u
    have red := digit_reduction_tower_box_sum w G C hF hnpos
      (fun k ↦ (⟨k % G.n, Nat.mod_lt _ hnpos⟩ : Fin G.n)) Fin.val (fun k h ↦ Nat.mod_eq_of_lt h)
      (fun i h ↦ Fin.ext (Nat.mod_eq_of_lt h)) G.inputModulus inputLiftFamily
    refine ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w
      (red W (fun k hk ↦ ((G.uniform_input_marginal hk).renameDigits γ).renameDigits δ)
        (fun α ↦ w.liftBasisVariable 1 (W α)) fun k h ↦ congrArg (fun j ↦ w.liftBasisVariable 1 (W j)) (Nat.mod_eq_of_lt h))
      (red (fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus k) (G.small (G.scaledRTop 1) k o))
        (fun k hk ↦ G.uniform_small_coords (Or.inr rfl) hk) (fun α ↦ G.small (G.scaledRTop 1) α) fun k h ↦ by simpa [Nat.mod_eq_of_lt h] using (G.lift_reduce_small_eq (Or.inr rfl) h).symm)
      hω ((le_self_pow₀ (hd.trans w.card_basis_index_le_field_constant) (by norm_num)).trans hF.scale_capacity_bound.2.2.2) (fun α ↦ ?_) (fun P hP ↦ ?_)
    · unfold W
      rw [hγ α α.2, hScaledRTopOne]
      refine (hShiftRFailureLe α α.2).trans ?_
      rw [div_le_iff₀ hu]
      nlinarith [(div_le_iff₀ hu).1 hF.tower_carry_error_le_tau, Nat.cast_nonneg (α := ℝ) G.n]
    · obtain ⟨hm, hx⟩ := tower_prime_power_bounds sc hd
        (TowerCoordinateSplit.OmittedLevelReductions.coe_r_modulus_le_base G) (hF.prime_power_error_le_tau_eighth P hP)
      obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions (hω hP) sc.n (q := fun α : Fin G.n ↦ G.inputModulus α) G.B₀
        hm (fun α ↦ Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)) (fun α ↦ W α)
        ((G.unitIntervalMeasure.joint_uniform_fst.renameDigits γ).renameDigits δ)
      exact ⟨E, hE.1, fun α τ' ↦ (hE.2 α τ').trans (by push_cast; exact hx)⟩
  refine iso.trans_le ?_
  have := dist_triangle4 (ν P1) (ν (smallEval 1)) (ν x) (ν (smallEval 0))
  rw [dist_comm (ν x)] at this
  have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by
    nlinarith [mul_nonneg sc.entropy_drop_pos.le g.base_scale_pos.le, (Nat.one_le_cast (α := ℝ)).2 hnpos]
  rw [mul_assoc 2, mul_div_assoc 2]
  linarith [hScaledPairingBound 1 (Or.inr rfl), hScaledPairingBound 0 (Or.inl rfl)]

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DisjointLiftBlocks
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DisjointLiftBlocks
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis ShuktaAnalysis.Field.PrimePowerResidueTower

namespace AuxiliaryConstraintCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

end AuxiliaryConstraintCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Nat AuxiliaryConstraintCoordinates in
/-- Every supported prime admits approximate digit reductions for the full family of large tower residues. -/
theorem exists_large_tower_digit_reductions (w : GaloisShuktaAnalysis.ShuktaAnalyticData L) {sc : DigitApproximationScales} (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant) {c : ℕ} {g : IsScaledIntegral}
    {p₀ : LiftedFiltration L} {τ₀ τ₁ : Gal(L/ℚ)} {G₀ e₀ ε₀ : ℝ} (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × Gal(L/ℚ) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun α : Fin G.n ↦ G.has_nontrivial_field_element α) := by
  classical
  intro P hP
  have hP' := hF.scale_capacity_bound.2.2.1.2.1 hP
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  let b := w.binaryFormBasisPolynomial 1
  let m := (P : ℕ) ^ sc.n
  have hr := TowerCoordinateSplit.OmittedLevelReductions.coe_r_modulus_le_base G
  have hh := hF.prime_power_error_le_tau_eighth P hP
  have hQ : (0 : ℝ) < G.rModulus := cast_pos.mpr (NeZero.pos _)
  have hm := (tower_prime_power_bounds sc (TowerCoordinateSplit.ResidueTowerBounds.one_le_card_basis_index w) hr hh).1
  obtain ⟨F, hU, hpr⟩ := TowerInputReduction.exists_uniform_input_reductions G G.Z
    (DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure
      (Equiv.prodAssoc _ _ _).symm).joint_uniform_fst m hm hm
  simp only [ite_self] at hpr
  -- Invert the recursion by subtracting the contribution of the next residue.
  let f (x : Fin (G.n + 1) → modularBasisCoordinates w.D m) : Fin (G.n + 1) → modularBasisCoordinates w.D m :=
    Fin.snoc (fun i ↦ x i.castSucc - TriangularResidueChains.mulResidueCoords b (G.s : 𝓞 L) (x i.succ)) (x (Fin.last _))
  have hf : Function.Injective f := by
    intro x y h
    funext i
    refine Fin.reverseInduction ?_ (fun k ih ↦ ?_) i
    · simpa [f] using congrFun h (Fin.last _)
    · simpa [f, ih] using congrFun h k.castSucc
  let e := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).symm
  let ρ := w.primePowerResidueHom P hP' sc.n
  refine ⟨fun p o ↦ evalResidueCoordinates b (galoisResidueHom ρ) (e (F o) p.1.castSucc) p.2, ?_, fun α τ ↦ ?_⟩
  · convert joint_uniform_galois_residues (w.coordinate_prime_discriminant_coprime P hP') ρ b
      ((DigitProbabilityLemmas.locally_uniform_comp_equiv hU e).of_reindexing (Fin.castSucc_injective _))
  refine le_trans (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered
    ((ModularCarryProb.uniformEventProb_exists_le_sum _).trans
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hpr j))
    ((ModularCarryProb.uniformEventProb_exists_le_sum _).trans
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ G.prob_large_step_failure_le (j : Fin G.n).2)) ?_) ?_
  · intro ω h1 h2
    push Not at h1 h2
    let y (i : Fin (G.n + 1)) := reduceBasisCoords b m (G.has_nontrivial_field_element i ω)
    have he : e (F ω) = y := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      symm
      change f y = F ω
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [h1, f, y, TowerInputReduction.localPrimeTriple, ResidueRecursion.large_at_height_eq_lift_Z, b]
      · simp only [f, Fin.snoc_castSucc, h1, TowerInputReduction.localPrimeTriple, Fin.val_castSucc, i.2,
          ite_true, y, Fin.val_succ, h2 i, reduce_basis_coords_add, TriangularResidueChains.mulResidueCoords]
        rw [ModularKernelLifts.ModularCoordinateCongruences.modular_repr_mul_congr b _ (reduce_basis_coords_lift b _)]
        simp [b]
    simp [he, y, m, ρ, eval_reduced_basis_coords, galois_residue_hom_apply, w.prime_power_residue_eq_tower_hom hP']
  · simp [nsmul_eq_mul, m, u]
    have hc := hF.tower_carry_error_le_tau
    simp [u] at hc
    grw [← hr]
    nth_grw 2 [show (G.n : ℝ) ≤ G.n + 1 by simp]
    linear_combination hh / 4 + hc / 8 + (3 / 32) * sc.mismatch_tolerance_pos.le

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
theorem dist_large_eval_head_box_tail_le {g : IsScaledIntegral} {p₀ : LiftedFiltration L} {τ₀ τ₁ : Gal(L/ℚ)} {ϑ : ℝ} (C : ShiftedLatticeFiltration g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hCardNatPos : 0 < G.n)
    (largeLiftFamily : TowerLiftFamily w sc G.M (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀) :
    dist (G.largeEvaluation w _ largeLiftFamily)
      (G.largeHeadEvaluation w _ largeLiftFamily ⊞₂ G.largeTailEvaluation w _ largeLiftFamily) ≤
      20 * sc.e := by
  classical
  have hω := hF.scale_capacity_bound.2.2.1.2.1
  let indepCoords : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (G.M k) := fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o)
  let a := fun i : (Fin G.n × Gal(L/ℚ)) ↦ (C.S (G.n - i.1) i.2).prefixAggregate
  let V := fun α : Fin G.n ↦ G.has_nontrivial_field_element α
  have hd := TowerCoordinateSplit.ResidueTowerBounds.one_le_card_basis_index w
  have hc := hd.trans w.card_basis_index_le_field_constant
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hZ (j : Fin G.n) : IsLocallyUniform (indepCoords j) := G.uniform_large_coords j.2.le
  refine ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w (V' := V)
    (digit_reduction_tower_box_sum w G C hF hCardNatPos
      (fun k ↦ (⟨k % G.n, Nat.mod_lt _ hCardNatPos⟩ : Fin G.n)) Fin.val (fun k h ↦ Nat.mod_eq_of_lt h)
      (fun i h ↦ Fin.ext (Nat.mod_eq_of_lt h)) G.M largeLiftFamily indepCoords
      (fun k hk ↦ G.uniform_large_coords hk.le) V (fun k h ↦ by simpa [V, Nat.mod_eq_of_lt h] using (G.lift_reduce_large_eq h.le).symm)) ?_ hω
    ((le_self_pow₀ hc (by norm_num)).trans hF.scale_capacity_bound.2.2.2)
    (fun α ↦ (DigitProbability.eventProb_eq_zero_of_forall_not fun o h ↦ h rfl).trans_le
      (half_pos sc.mismatch_tolerance_pos).le)
    (LargeTowerDigitReductions.exists_large_tower_digit_reductions w G hF)
  let N := (G.n + 1) * Fintype.card w.D
  have hN : 2 ≤ N := (show 2 ≤ G.n + 1 by omega).trans (Nat.le_mul_of_pos_right _ w.card_basis_index_pos)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 := hF.lift_error_pos
  have hG := hF.one_le_lift_capacity
  have herr : 3600 * N * e₀ ≤ sc.e := by unfold N; push_cast; linarith [hF.two_stage_error_le_scale]
  have hsmall : e₀ ≤ 1 := by nlinarith [sc.errorParam_le_one_div_hundred]
  obtain ⟨hB, inner, outer, hR, hC⟩ := MatrixDefectCalculus.iterated_box_budget_bounds hd w.card_basis_index_le_field_constant
    (by linarith : (1 : ℝ) ≤ N) hT sc.scale_le_size_bound he sc.error_le_scale_bound
    sc.weight_normalizer_ge_error_ratio hG h0 hsmall hF.log_lift_ratio_le_T
    (by unfold N; push_cast; linarith [hF.card_le, Real.add_one_le_exp sc.T])
    (by refine le_trans ?_ hF.two_stage_capacity_le_scale; unfold N; push_cast; gcongr; linarith)
  letI : DecidableEq (Fin G.n) := Classical.typeDecidableEq _
  let J := fun i : (Fin G.n × Gal(L/ℚ)) ↦ largeLiftFamily (G.n - i.1) i.1 i.2
  let x := fun i : (Fin G.n × Gal(L/ℚ)) ↦ (J i).Y (indepCoords i.1)
  let clip {ι : Type} (s : Finset ι) (e : ι → (Fin G.n × Gal(L/ℚ))) := fun i ↦ if ∃ j ∈ s, e j = i then a i else 0
  have hb {ι} (s : Finset ι) (e : ι → (Fin G.n × Gal(L/ℚ))) (i) : IsBoundedDecreasingDigitProfile sc.n (clip s e i) := by
    unfold clip
    split
    · exact (C.S _ _).prefix_aggregate_bounded_decreasing (C.final_family_le_partition _ _)
    · exact Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _
  have hdiv : sc.e / (4 * N) ≤ sc.e / 8 := by gcongr; linarith
  have block {ι : Type} (s : Finset ι) (e : ι → (Fin G.n × Gal(L/ℚ))) (hs : s.card ≤ N)
      (hi : ∀ j ∈ s, ∀ k ∈ s, e j = e k → j = k) :
      (finsetBoxFold s (x ∘ e)).slopeMoment = 0 ∧
      w.HasNearbyRationalFiltration (finsetBoxFold s (x ∘ e)) (2 * (N * (G₀ + 2)))
        (N * G₀ + w.fieldConstant * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / (e₀ / N))) (21 * N * e₀) ∧
      w.transfer_shift_invariance sc.ω sc.n (s.card * ε₀ + sc.e / 8) (23 * N * e₀ + sc.e / 8) sc.τ
        (clip s e) V (finsetBoxFold s (x ∘ e)) := by
    obtain ⟨hr, hp⟩ := MatrixDefectCalculus.box_fold_rational_and_reduction_bound w s.toList
      (by simpa using hs : s.toList.length ≤ N) (by omega) (x ∘ e) (fun _ ↦ e₀) _ hω
      (fun j _ ↦ (J (e j)).approx _ (hZ _)) hG (by positivity) (by positivity)
      (by bound) (by positivity) rfl inner
    have hu := sc.ω.exceptional_weight_finset_forall s _ _ fun j _ ↦ (J (e j)).names _ (hZ _)
    have hs' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs) h0.le
    have hcancel : 20 * N * (e₀ / N) = 20 * e₀ := by field_simp
    simp only [List.map_const', List.sum_replicate, Finset.length_toList,
      Finset.sum_const, nsmul_eq_mul, hcancel] at hr hp hu
    have := le_mul_of_one_le_left h0.le (by linarith : (1 : ℝ) ≤ N)
    refine ⟨w.special_fiber_digit_sum_reindex _ _ (fun j _ ↦ (J (e j)).slopeMoment w (hZ _)),
      ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hr le_rfl le_rfl (by linarith),
      (hu.exceptional_bound_of_comparison _ hp).mono _ (by linarith) ?_⟩
    rintro P _ ⟨hname, hred⟩ E hE
    refine (congrArg (dist _) (w.special_fiber_box_sum_eq_full P sc.n _ (hb s e) E hE.1 s e hi
      (fun i h ↦ ite_eq_right (by grind))).symm).trans_le ?_
    refine (dist_triangle _ _ _).trans ((add_le_add hred
      ((dist_finset_box_fold_le_sum s (fun i ↦ w.reducedSubspaceHom P (x (e i))) _).trans
        (Finset.sum_le_card_nsmul _ _ e₀ ?_))).trans (by rw [nsmul_eq_mul]; linarith))
    intro j hj
    simp only [clip, ite_eq_left (show ∃ k ∈ s, e k = e j from ⟨j, hj, rfl⟩)]
    exact hname j hj _ (CombinedDigitReductions.residue_family_coordinate w hE (e j) _ (G.lift_reduce_large_eq (e j).1.2.le).symm)
  let s : Finset (ℕ × Gal(L/ℚ)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
  let head : Gal(L/ℚ) → (Fin G.n × Gal(L/ℚ)) := fun σ ↦ (⟨0, hCardNatPos⟩, σ)
  let tail : ℕ × Gal(L/ℚ) → (Fin G.n × Gal(L/ℚ)) := fun i ↦ (if h : i.1 < G.n then ⟨i.1, h⟩ else ⟨0, hCardNatPos⟩, i.2)
  have hmem : ∀ i ∈ s, i.1 < G.n ∧ i.1 ≠ 0 := fun i hi ↦ by simpa [s] using hi
  have hs : (Finset.univ : Finset Gal(L/ℚ)).card + s.card ≤ N := by
    simp only [N, s, Finset.card_product, Finset.card_univ, card_galois_eq_card_basis w, add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
  obtain ⟨hm, ha, hu⟩ := block Finset.univ head (by omega) (fun _ _ _ _ h ↦ congrArg Prod.snd h)
  obtain ⟨hm', ha', hu'⟩ := block s tail (by omega) (by
    intro i hi j hj
    simp [tail, (hmem i hi).1, (hmem j hj).1, Prod.ext_iff])
  let X := finsetBoxFold Finset.univ (x ∘ head)
  let Y := finsetBoxFold s (x ∘ tail)
  have htail : Y = G.largeTailEvaluation w _ largeLiftFamily :=
    finset_box_fold_congr_on fun i hi ↦ by simp only [Function.comp_apply, tail, dite_eq_left (hmem i hi).1]; rfl
  rw [← htail]
  change w.HasCenteredDigitBoxLift sc a V (X ⊞₂ Y)
  obtain ⟨hr, hp⟩ := MatrixDefectCalculus.box_fold_rational_and_reduction_bound w [X,Y]
    hN (by omega) id (fun _ ↦ 21 * N * e₀) _ hω (by simp; exact ⟨ha, ha'⟩)
    (by nlinarith) hB h0 hsmall (by positivity) rfl outer
  simp at hr hp
  refine ⟨by simp [X, Y, ValuedFiltration.slope_moment_box_add, hm, hm'],
    ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hr hR hC (by linarith), ?_⟩
  unfold ShuktaAnalyticData.transfer_shift_invariance at hu hu'
  refine ((hu.exceptional_bound_of_comparison _ hu').exceptional_bound_of_comparison _ hp).mono _ ?_ ?_
  · have hε := le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P) ((J (head 1)).names _ (hZ _))
    have hb : N * ε₀ + sc.e / 2 ≤ 1 / 10 := by unfold N; push_cast; linarith [hF.share]
    have hsum : (↑(Finset.univ : Finset Gal(L/ℚ)).card : ℝ) + s.card ≤ N := by exact_mod_cast hs
    linarith only [hb, mul_le_mul_of_nonneg_right hsum hε]
  rintro P hP ⟨⟨hu, hv⟩, hp⟩ E hE
  have hsplit : a = clip Finset.univ head + clip s tail := by
    funext ⟨i, σ⟩
    by_cases h : (i : ℕ) = 0
    · have hne : ¬ ∃ j ∈ s, tail j = (i, σ) := by
        rintro ⟨j, hj, h'⟩
        simp [tail, (hmem j hj).1, Fin.ext_iff, h, (hmem j hj).2] at h'
      simp only [clip, Pi.add_apply, ite_eq_right hne, add_zero]
      exact (ite_eq_left ⟨σ, Finset.mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩).symm
    · have hm : ∃ j ∈ s, tail j = (i, σ) := ⟨(i, σ), by simp [s, h], by simp [tail]⟩
      simp only [clip, Pi.add_apply, ite_eq_left hm]
      simp [head, Fin.ext_iff, Ne.symm h]
  change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n a E) ≤ _
  rw [hsplit, ShuktaAnalysis.ShuktaAnalyticData.assemble_digit_box_add _ _ (sc.ω.seven_le_supported_prime P hP)
    (hb _ _) (hb _ _) hE.1]
  exact (dist_triangle _ _ _).trans ((add_le_add hp ((dist_box_le_sum_dist _ _ _ _).trans
    (add_le_add (hu E hE) (hv E hE)))).trans (by linarith))

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Finset Real in
/-- Bounds a common local pairing lower bound summed over jointly uniform samples using their entropy and the distance to the origin. -/
theorem mul_le_of_uniform_local_b_lower (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (n : (w.toPlaceEmbedding p).T.toShiftedLatticeSystem.X) (hn : (w.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → DigitSampleSpace → Γ) (hY : IsLocallyUniform fun ω j ↦ Y j ω) {θ T : ℝ}
    (hcard : log (Fintype.card Γ) ≤ T)
    (hθ : ∀ j, θ ≤ (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W (Y j)) n) :
    N * θ ≤ √(N * T) * dist n ShiftedLatticeFiltration.o := by
  have lower : N * θ ≤ (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W fun ω j ↦ Y j ω) n := by
    induction N with
    | zero =>
      rw [show (fun ω j ↦ Y j ω) = fun _ ↦ (Fin.elim0 : Fin 0 → Γ) from funext fun _ ↦ Subsingleton.elim _ _,
        partitionFiltration_const, FiltrationLift.lift_filtration_bound_of_rank_control]
      simp
    | succ N ih =>
      let e := (Fin.consEquiv (n := N) fun _ ↦ Γ).symm
      obtain ⟨ha, hb, hi⟩ := (locally_uniform_pair_iff (E := Y 0) (E' := fun ω j ↦ Y (Fin.succ j) ω)).mp
        (DigitProbabilityLemmas.locally_uniform_comp_equiv hY e)
      have f := finite_support_image_of_local_expansion (h := w.toNumberFieldLocalShuktaData) ha.1
      have g := finite_support_image_of_local_expansion (h := w.toNumberFieldLocalShuktaData) hb.1
      rw [Nat.cast_succ, add_comm, add_mul, one_mul]
      refine (add_le_add (hθ 0) (ih _ hb fun j ↦ hθ j.succ)).trans ?_
      refine (centered_lift_pairing_of_ray_bounds _ f.slope_moment_zero g.slope_moment_zero
        (f.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions _) p g) hn).trans_eq ?_
      rw [← (partition_joint_eq_box_of_indep hi).1]
      exact congrArg (fun x ↦ (w.toPlaceEmbedding p).b x n)
        (partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg e h) fun _ _ h ↦ e.injective h)
  refine lower.trans ((le_abs_self _).trans (((w.toPlaceEmbedding p).abs_busemann_le_norm_mul_dist _ n).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)))
  refine (ValuedFiltration.centered_norm_le_norm (w.toPlaceEmbedding p).total_valuation_eq_one _).trans ?_
  rw [← sqrt_sq (radial_norm_nonneg _), norm_sq_partitionFiltration hY.1, hY.H, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, log_pow]
  gcongr

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Finset Real in
set_option maxHeartbeats 800000 in
/-- Bounds the inner product of the mod-N₀ sample with the tower-averaged evaluation by 1 / (2 * sc.T). -/
theorem tower_inner_prod_le_inv_two_T (hR : HasLocalDigitIncrementEstimate L) : ∃ c : ℕ, ∀ (w : ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData L) (sc sc' : DigitApproximationScales)
    (g : IsScaledIntegral) (p₀ : LiftedFiltration L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : PrimePowerResidueTower (w.binaryFormBasisPolynomial 1) w.fieldConstant)
    (C : ShiftedLatticeFiltration g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.IsAdmissiblePartitionPair w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (inputLiftFamily : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc'.ω τ' (G.inputModulus k) sc'.n (C.S r τ').prefixAggregate G₀ G₀ e₀ sc'.τ ε₀)
      (largeLiftFamily : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc'.ω τ' (G.M k) sc'.n (C.S r τ').prefixAggregate G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : DigitSampleSpace → modularBasisCoordinates w.D (G.inputModulus k)), IsLocallyUniform X → radialNorm ((inputLiftFamily r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.weightedSuffixSum, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.fieldConstant ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
        ((largeLiftFamily (G.n - k) k τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o))) →
    conePairing (kernelPartitionFiltration w.W fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o))
             (finsetBoxFold univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c, hDist⟩ := place_dist_large_and_shifted_inputs_le hR
  refine ⟨max c 4, ?_⟩
  rintro w sc sc' g p s t G C R δ ε hF hT' hN1 hN2 hβ he hn hM U W hY q _ hq hlog ⟨A, hA, hI, hQ⟩ κ hκ hK hpos
  have hFc := hF.antitone_in_capacity_exponent (Nat.le_max_left _ _)
  have hJ := (hF.antitone_in_capacity_exponent (le_max_right c 4)).tower_factor_lower_bound
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ sc.T := by linarith
  have ht := sc'.hundred_le_scale
  have hu := lt_of_lt_of_le (by positivity) hJ
  have hβ0 := le_trans (by positivity) hβ
  have hβ' := coe_toNNReal _ hβ0
  set d := (Fintype.card w.D : ℝ)
  have hd : 1 ≤ d := TowerCoordinateSplit.ResidueTowerBounds.one_le_card_basis_index w
  have hm : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hu, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    grw [show (G.n : ℝ) ≤ sc'.T by nlinarith [hF.card_le], ← hJ, hT']
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hr : (G.N : ℝ) * w.fieldConstant ^ 2 * A * q / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ (by exact_mod_cast NeZero.pos (G.M 0)), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hQ
  obtain ⟨γ, Y, hshift, hy, hprob⟩ := G.exists_fresh_disjoint_copy_sequence hq hA hI
  set x : ℝ := (G.n : ℝ) / G.u + G.N * w.fieldConstant ^ 2 * A * q / G.M 0
  have hx : x ≤ (sc.T ^ 39)⁻¹ := by
    refine (add_le_add hm hr).trans ?_
    rw [← two_mul]
    field_simp
    linarith
  have half : x ≤ 1 / 2 := by
    rw [one_div]
    exact hx.trans (inv_anti₀ two_pos ((show 2 ≤ sc.T by linarith).trans (by bound)))
  have hFano : fanoBound x sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    refine le_trans (FanoErrorBounds.fano_bound_le_two_mul_of_pow_four (by positivity) (by positivity) half ?_ ?_)
      (show 2 * (sc.T ^ 3)⁻¹ ≤ _ by gcongr; norm_num)
    · rw [inv_pow, ← pow_mul]
      exact hx.trans (by gcongr; norm_num)
    · grw [hx, hT']
      field_simp
      bound
  have hLog : 12 ≤ log (G.u : ℝ) := by
    rw [le_log_iff_exp_le hu]
    refine le_trans ?_ hJ
    rw [show (12 : ℝ) = (12 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    grw [exp_one_lt_d9.le, ← ht]
    norm_num
  have hpow : G.u ^ (2 * G.n) ≤ G.M 0 := by
    unfold M u
    rw [← pow_mul, Nat.sub_zero, mul_left_comm, ← mul_assoc]
    exact Nat.le_mul_of_pos_right _ G.tower_base_pos
  have hs := log_le_log (Nat.cast_pos.mpr (pow_pos (NeZero.pos G.u) _)) (Nat.cast_le (α := ℝ) |>.mpr hpow)
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat] at hs
  have hs' : 24 * (G.n * d) ≤ sc.T := by
    refine le_trans ?_ hM
    grw [← hs, ← hLog]
    exact le_of_eq (by ring)
  let V o := reduceBasisCoords (w.binaryFormBasisPolynomial 1) q (G.has_nontrivial_field_element 0 o)
  have hV : Loc V := by
    unfold V
    rw [← G.lift_reduce_large_eq (Nat.zero_le G.n)]
    exact ((G.uniform_large_coords (Nat.zero_le G.n)).1.comp (liftModularBasisVector _)).comp (reduceBasisCoords _ q)
  have hcard : log (Fintype.card (modularBasisCoordinates w.D q) : ℝ) ≤ sc.T := by
    simpa only [modularBasisCoordinates, Fintype.card_fun, ZMod.card, Nat.cast_pow, log_pow] using hlog
  let X := G.inputEvaluation w _ U
  let H := G.largeHeadEvaluation w _ W
  let Z := H ⊞₂ G.largeTailEvaluation w _ W
  let v := w.toPlaceEmbedding p
  let Lf := fun y ↦ v.centeredFiltrationLift (g.β.toNNReal • y)
  have hX : radialNorm X ≤ G.n * d * (2 * √sc.T) := by
    have h := (dist_finset_box_fold_le_sum (range G.n ×ˢ (univ : Finset Gal(L/ℚ))) (fun i ↦ (U (G.n - i.1) i.1 i.2).Y (G.X i.1)) fun _ ↦ 0).trans
      (sum_le_sum fun i hi ↦ hY _ _ _ _ (G.uniform_input_marginal (mem_range.1 (mem_product.1 hi).1)))
    simpa [X, inputEvaluation, radialNorm, box_sum_const_zero, card_galois_eq_card_basis w, d] using h
  let K := kernelPartitionFiltration w.W (Γ := modularBasisCoordinates w.D q)
  have htail : conePairing (K V) H - G.n * d * κ ≤ conePairing (K V) Z := by
    refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
    rw [sub_eq_add_neg]
    refine add_le_add le_rfl (le_trans (le_trans ?_ (card_nsmul_le_sum _ _ (-κ) ?_)) (pairing_finset_box_fold _ _ _))
    · rw [nsmul_eq_mul, card_product, card_univ, card_galois_eq_card_basis w, Nat.cast_mul, mul_neg, neg_le_neg_iff]
      gcongr
      exact (card_le_card sdiff_subset).trans (card_range _).le
    · rintro ⟨k, τ⟩ hk
      simp only [mem_product, mem_sdiff, mem_range, mem_singleton] at hk
      exact hpos k (Nat.pos_of_ne_zero hk.1.2) hk.1.1 τ
  have hdef y := (v.centered_lift_metric_and_slope (g.β.toNNReal • y) 0).2.1
  have hD : dist (Lf X) ShiftedLatticeFiltration.o ≤ g.β * radialNorm X := by
    unfold Lf
    rw [v.dist_centered_lift_origin]
    exact (ValuedFiltration.centered_norm_le_norm v.total_valuation_eq_one _).trans_eq (by rw [radial_norm_smul, hβ'])
  have hL : log (Fintype.card (modularBasisCoordinates w.D q) : ℝ) ≤ sc'.T :=
    hcard.trans (by rw [hT']; bound)
  have vary {B} (hb : Loc B) {y} {D : ℝ} (h : dist (Lf y) (Lf X) ≤ D) :
      v.b (K B) (Lf y) - v.b (K B) (Lf X) ≤ √sc'.T * D := by
    refine (abs_sub_le_iff.mp (IntegerPrimePowerResidueTower.abs_sub_b_le_norm_mul_dist v _ (hdef y) (hdef X))).1.trans
      (mul_le_mul ?_ h dist_nonneg (sqrt_nonneg _))
    refine (ValuedFiltration.centered_norm_le_norm v.total_valuation_eq_one _).trans ?_
    rw [← sqrt_sq (radial_norm_nonneg _), norm_sq_partitionFiltration hb]
    exact sqrt_le_sqrt ((entropy_le_log_fintype_card hb).trans hL)
  have hc := (v.centered_lift_pairing_and_dist_bounds (K V) (g.β.toNNReal • Z)).1
  rw [ValuedFiltration.centered_innerProd_eq_sub_means v.total_valuation_eq_one,
    (finite_support_image_of_local_expansion (h := w.toNumberFieldLocalShuktaData) hV).slope_moment_zero,
    zero_mul, sub_zero, cone_pairing_smul_right, hβ'] at hc
  have hv := vary hV (y := Z) (D := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (by
    refine (dist_triangle _ _ _).trans (le_trans (add_le_add ((v.centered_lift_metric_and_slope _ _).1.trans
      (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ _))
      ((hDist w sc' g p s t G C R δ ε hFc U).1 W)) ?_)
    rw [dist_scale_cone_points, hβ', dist_comm]
    linarith only [mul_le_mul_of_nonneg_left (dist_large_eval_head_box_tail_le w G C hF hn W) hβ0])
  have hnn := Nat.cast_nonneg (α := ℝ) G.n
  refine TowerPairingArithmetic.pairing_le_inv_two_T_of_aggregate (c := 0) (α := conePairing (K V) H)
    (F := fanoBound x sc'.T) hT hT' hN1 hN2 hβ he hnn
    (le_mul_of_one_le_right hnn hd) hs' hκ (by linarith only [hK]) (sqrt_nonneg _) hFano
    (radial_norm_nonneg _) hX dist_nonneg hD le_rfl le_rfl le_rfl (by positivity) ?_
  simp only [mul_zero, zero_mul, zero_div, add_zero]
  refine (mul_le_of_uniform_local_b_lower w p _ (hdef X) (fun j : Fin G.N ↦ Y j) hy hcard
    ?_).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)
  intro j
  have hz := hV.renameDigits (γ j)
  have hs := vary hz (y := γ j • X) (D := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    ((hDist w sc' g p s t (G.selectRCopy j j.2) C R δ ε (hFc.selectRCopy j j.2) U).2
      (γ j) (hshift j j.2).1)
  have heq := EquivariantRankArrow.submodule_realizations_equivariant w.toNumberFieldLocalShuktaData p
    (γ j) (K V) (g.β.toNNReal • X)
  rw [smul_partitionFiltration _ hV, smul_comm] at heq
  have hp := (abs_sub_le_iff.mp (IntegerPrimePowerResidueTower.abs_sub_b_le_dist_mul_dist_origin v
    (K (renameDigits (γ j) V)) (K (Y j)) (hdef X))).1.trans
    (mul_le_mul ((ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one _ _).trans
      (dist_partitionFiltration2_le_two_fano w.W hz (hy.1.comp fun y ↦ y j) (hprob j j.2) half hL))
      hD dist_nonneg (by unfold fanoBound; positivity))
  linear_combination g.β * htail + hc + hv + hs - heq + hp

end ShuktaAnalysis.Field.PrimePowerResidueTower
open scoped NumberField BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Ideal Finset in
/-- Constructs tower coefficients at a completely split prime with bounded houses, prescribed twisted reductions and a uniform ideal norm bound. -/
theorem exists_tower_coefficients_of_split (w : ShuktaAnalyticData L) (p₀ : LiftedFiltration L) (hs : (p₀.1.P : ℕ) ∈ completelySplitPrimeSet L) R (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.fieldConstant ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (stepAutomorphism R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → absNorm (span {∑ k ∈ range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let f σ := p₀.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)
  let Q σ := RingHom.ker (f σ)
  have hnorm σ : absNorm (Q σ) = p₀.1.P := by
    haveI := RingHom.ker_isPrime (f σ)
    refine (abs_norm_eq_and_discr_of_split hs (𝔓 := Q σ) ⟨this,
      ⟨(int_span_nat_prime_is_maximal p₀.1.P.2).eq_of_le (IsPrime.under ℤ _).ne_top
        ((span_singleton_le_iff_mem _).2 ?_)⟩⟩).1
    rw [under, mem_comap, map_natCast]
    exact prime_mem_residue_hom_ker _
  have E σ := PrimePowerResidueTower.exists_uniformizer_house_le
    (w.uniform_field_degree_estimates.binary_form_basis_height_bound 1) p₀.1.P (Q σ)
    (RingHom.ker_isPrime _) (prime_mem_residue_hom_ker _)
  obtain ⟨a, ha, hSecondConstraint, hao, hFirstElementHouseLe⟩ := E τ₀
  obtain ⟨b, hb, hb2, hbo, hRemainingWitnessProperty⟩ := E τ₁
  refine ⟨fun k ↦ if k = 0 then a else b, ?_, ?_, ?_⟩
  · rintro (_|_) <;> assumption
  · intro k hk
    dsimp only [stepAutomorphism]
    split_ifs <;> first | omega | exact ha | exact hb
  · intro e he
    exact PrimePowerResidueTower.abs_norm_tower_span_le_prime_pow p₀.1.P e R (fun k ↦ if k = 0 then a else b) _ _
      (hnorm τ₀) (hnorm τ₁) he hR ⟨ha, hSecondConstraint⟩
      (fun k hCastLower _ ↦ by rw [ite_eq_right (by omega)]; exact ⟨hb, hb2⟩)
      hao (fun k hCastLower _ ↦ by rw [ite_eq_right (by omega)]; exact hbo)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations


/-- Accumulates the total error budget for global projective convolution lower bounds across k nodes. -/
def globalProjectiveErrorTerm (exclSet T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  projectiveFanoErrorTerm exclSet T τ card k + 100 * k ^ 2 * (e₁ + 3) * exclSet * T + 10 * exclSet ^ 2 * T + 1

/-- Computes the integer rank-cutoff parameter ⌈M² T²⌉₊ for finitely generated filtration approximations. -/
def filtrationRankCutoff (exclSet T : ℝ) : ℕ := ⌈exclSet ^ 2 * T ^ 2⌉₊


end ShuktaAnalysis
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveDerivativeLowerBound
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}












section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}





end PiecewiseExcessIntegrals



end ShuktaAnalysis.ProjectiveDerivativeLowerBound
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

open Cone Function in
/-- Shows that pairwise rebalancing preserves the bounded decreasing digit profile condition on all coordinates. -/
theorem rebalanced_profile_family_is_bounded (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ DigitFiltrationSynthesis.openDigitInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, IsBoundedDecreasingDigitProfile n ((update (update A α (A α - uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + uniformDigitTransfer k (A α) (A γ))) β) := by
  set t := uniformDigitTransfer k (A α) (A γ)
  have G m μ : A γ m μ + t m μ ≤ A α m μ ∧ A α (m + 1) μ ≤ A γ m μ := by
    by_cases hμ : 1 < μ ∧ μ < p
    · refine ⟨?_, (hac m μ hμ).2⟩
      simp [t, uniformDigitTransfer]
      split_ifs with h
      · simp_all
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (zero_le_one.trans hμ.1.le)]
      linarith [((hd m μ hμ).resolve_left h).1, (hac m μ hμ).1, mul_div_assoc (2 : ℝ) μ k]
    · simp [t, uniformDigitTransfer, not_imp_comm.1 (hsupp _ _ μ) hμ]
  have M : ∀ m, Measurable (t m) := fun m ↦
    Measurable.ite (measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)) measurable_const (by fun_prop)
  obtain ⟨B, hB⟩ := (hA α).2.1
  have bounded {f} (hf : ∀ m, Measurable (f m)) (h : ∀ m μ, A γ m μ ≤ f m μ ∧ f m μ ≤ A α m μ) :
      IsBoundedDecreasingDigitProfile n f :=
    ⟨hf, ⟨B, fun m μ ↦ (h m μ).2.trans (hB m μ)⟩, fun m μ ↦ ((h (m + 1) μ).2.trans (G m μ).2).trans (h m μ).1,
      fun m hm ↦ funext fun μ ↦ by simpa [(hA α).2.2.2 m hm] using (h m μ).2⟩
  intro β
  simp [update_apply]
  split_ifs
  · exact bounded (fun m ↦ ((hA γ).1 m).add (M m)) fun m μ ↦ ⟨le_self_add, (G m μ).1⟩
  · exact bounded (fun m ↦ ((hA α).1 m).sub (M m)) fun m μ ↦
      ⟨le_tsub_of_add_le_right (G m μ).1, tsub_le_self⟩
  exact hA β

open Cone Function in
/-- Bounds the scaled L2 distance after transferring mass between two interlaced digit profiles. -/
theorem rebalanced_profile_family_l2_le (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {T exclSet lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ exclSet)
    (hac : ∀ i, ∀ μ ∈ DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (profile_gap_bounds : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, submoduleDimensionGap p n ((update (update A α (A α - uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + uniformDigitTransfer k (A α) (A γ))) β) (A β)) ≤ 2 * exclSet * T := by
  set s := uniformDigitTransfer k (A α) (A γ)
  have hE : 0 < exclSet := by linarith
  have hs : ∀ m μ, (s m μ : ℝ) ≤ exclSet / k := by
    intro m μ
    simp only [s, uniformDigitTransfer]
    split_ifs with h
    · positivity
    have hμ := (profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))).1
    simp [Real.coe_toNNReal']
    gcongr
    exact max_le (hμ.2.trans hhi) hE.le
  have hg {c d : ℕ → ℝ → ℝ≥0} (h : ∀ m μ, |(c m μ : ℝ) - d m μ| ≤ s m μ) :
      submoduleDimensionGap p n c d ≤ (exclSet / k) ^ 2 * T :=
    (ProfileShiftEnergy.profile_dist_sq_le_of_pointwise_bound fun m μ ↦ (h m μ).trans (hs m μ)).trans (by
      linear_combination (exclSet / k) ^ 2 * hn)
  rw [← le_div_iff₀' (by positivity), Real.sqrt_le_left (by positivity), Fintype.sum_eq_add α γ hαγ fun β h ↦ by
    simp [h, submoduleDimensionGap, DigitFiltrationSynthesis.digitWeightDistSq],
    update_self, update_of_ne hαγ, update_self]
  refine (add_le_add (hg ?_) (hg fun i μ ↦ by simp)).trans ?_
  · intro i μ
    simpa using FourierProfileStability.abs_nnreal_tsub_sub_le (A α i μ) 0 (A α i μ) (s i μ)
  · have h : 2 * T ≤ (2 * T) ^ 2 := by nlinarith
    linear_combination (exclSet / k) ^ 2 * h

namespace ScaleParamBounds

open Real in
/-- The interpolation error is bounded by beta squared times T to the thirtieth, and eight times the cardinality times the input error is at most one half. -/
theorem interpolation_and_entropy_error_bounds {T β tauCap : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hTauCapNonneg : 0 ≤ tauCap) (tau_le_tau_cap : tauCap ≤ (T ^ 900)⁻¹) :
    globalProjectiveErrorTerm (β * T ^ 2) T tauCap (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * tauCap ≤ 1 / 2 := by
  have h1 : 1 ≤ T := by linarith
  have hb := (one_le_pow₀ h1).trans hβ
  have hx : 8 * card * tauCap ≤ (T ^ 800)⁻¹ := by
    grw [hcard, tau_le_tau_cap]
    field_simp
    exact (show 8 ≤ T by linarith).trans (by bound)
  have hh : 8 * card * tauCap ≤ 1 / 2 := by
    grw [hx, ← show 2 ≤ T ^ 800 from (show 2 ≤ T by linarith).trans (by bound)]
    simp
  have hf : fanoBound (8 * card * tauCap) (3 * T ^ 2) ≤ 2 * (T ^ 200)⁻¹ := by
    refine Field.FanoErrorBounds.fano_bound_le_two_mul_of_pow_four (by positivity) (by positivity) hh
      (by rwa [inv_pow, ← pow_mul]) ?_
    grw [hx]
    field_simp
    exact (show 3 ≤ T by linarith).trans (by bound)
  refine ⟨?_, hh⟩
  have hF : 0 ≤ fanoBound (8 * card * tauCap) (3 * T ^ 2) := sqrt_nonneg _
  have h3 : 3 ≤ β * (T ^ 190)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    grw [show 3 ≤ T by linarith, ← hβ]
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have hf' : k ^ 2 * fanoBound (8 * card * tauCap) (3 * T ^ 2) ≤ 1 := by
    grw [hk, hf]
    field_simp
    exact (show 2 ≤ T by linarith).trans (by bound)
  have h2 : 100 * k ^ 2 * (β * (T ^ 190)⁻¹ + 3) * (β * T ^ 2) * T ≤ 200 * β ^ 2 * T ^ 8 := by
    grw [hk, h3]
    rw [← two_mul]
    field_simp
    linarith [one_le_pow₀ h1 (n := 73)]
  unfold globalProjectiveErrorTerm projectiveFanoErrorTerm
  grw [hf', h2]
  have h5 : 1 ≤ β ^ 2 * T ^ 5 := by bound
  linarith [mul_le_mul_of_nonneg_left (show T ^ 5 ≤ T ^ 8 by bound) (sq_nonneg β),
    mul_le_mul_of_nonneg_left (show 30000 ≤ T ^ 22 from (by nlinarith : 30000 ≤ T ^ 3).trans (by bound)) (by positivity : 0 ≤ β ^ 2 * T ^ 8)]

end ScaleParamBounds

open Classical Finset Function in
theorem node_conv_eq_fourier_kernel {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Injective fun v ↦ (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    integerNodeProjectiveConv p c z u = realPlaceFourierKernel p (univ.image fun v ↦ ((c v : ZMod p) : OnePoint (ZMod p))) (extendFamilyToOnePoint x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hcast : ∀ n : ℤ, primePointEmbedding p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    aesop
  unfold integerNodeProjectiveConv realPlaceFourierKernel
  simp only [map_eq_image, image_image]
  apply projective_conv_congr_nodes
  simp only [mem_image]
  rintro _ ⟨i, -, rfl⟩
  split_ifs with h
  rw [show h.choose = i from hc ((algebraMap _ (PrimeFieldClosure p)).injective (by simpa using OnePoint.coe_injective h.choose_spec)), hz i, ← hcast (c i), leftInverse_invFun (primePointEmbedding p).injective _]
  apply hx
  simp [← ZMod.intCast_eq_intCast_iff]
  simp_all


end ShuktaAnalysis
end
end
end
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical Finset Function in
/-- Lower-bounds the squared norm of a sheared digit-filtration family after inserting a coupled node. -/
theorem shear_family_fourier_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis (E i) (E j) v L L')
    {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') (A : Finset σ) (hEventualTailBound : i ∉ A) (hSecondPivotNotMem : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (complementVar : DigitSampleSpace → Δ), Indep (E α) complementVar ∧ IsDeterminedBy (commonRefinement L Z') (commonRefinement (E α) complementVar) ∧
      IsDeterminedBy (commonRefinement (E α) complementVar) (commonRefinement L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) r) ^ 2 +
            2 * (t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ b i) fun _ ↦ b j) +
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ b i) - fun _ ↦ b j) m))
                (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, totalValuation p n (b α) -
              3 * t * excessGapTotalValuation p n N (fun _ ↦ b i) (fun _ ↦ b j) / (N.card - 2)) ≤
      radialNorm (realPlaceFourierKernel p (insert v N) (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) v
        (t • kernelPartitionFiltration W (commonRefinement L Z'))) r) ^ 2 := by
  set Q := fun α ↦ α = i ∨ α = j
  have hR := (uniform_coordinate_partition hE Q).snd
  have hu := (locally_uniform_pi_iff.1 hE).1
  have hC := pair_conv_pairing_ge_of_zero_err S hW (fun _ ↦ hb _) (fun _ ↦ hb _)
    (fun _ ↦ hint) (uniform_fourier_profiles_eq_transfers hW (hb _) (hb _) hint hk hd).1 hk (DigitFrameOperations.uniform_pair_of_uniform_frame hE hij)
    (indep_of_disjoint_uniform_coordinates hE Q (fun _ _ h ↦ by simp [commonRefinement, h, Q]) fun _ _ h ↦ funext fun a ↦ h a.1 a.2)
    ⟨(digit_box_replication_family S (hb ·.1)).replication_bound _ hR, digit_box_stabilizer_fixed S (hb ·.1) hR⟩ statusFlagWeight hF t hZ'
  have H := prime_point_complex_kernel_properties N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j))
  rw [shiftedPairProfileConv, ← dist_le_zero.1 ((H.dist_le_of_near_minimizers (prime_point_complex_kernel_properties N _)).trans_eq ?_)] at hC
  · have he := H.eq
    simp only [FourierKernelPairing.radialNorm_fourierKernel_eq_lift]
    refine le_trans ?_ ((prime_point_complex_kernel_properties _ _).two_objective_sub_norm_sq_le H.fin |>.trans (sub_le_self _ (by positivity)))
    simp only [CompletedFamilyFiltration.divisorDegree, sum_map, ProjectiveDigit.invFun_prime_field_point_apply, sum_insert statusFlagWeight, update_self] at he ⊢
    have hip : ∑ α ∈ A, totalValuation p n (b α) ≤ conePairing (kernelPartitionFiltration W (commonRefinement L Z')) (assembleDigitBox S n (fun α : Subtype (¬Q ·) ↦ b α) fun ω α ↦ E α ω) := by
      have hl := hZ'.1.commonRefinement hZ'.2.1
      refine (sum_subtype_of_mem _ ?_).symm.trans_le ((sum_le_sum fun a ha ↦ ?_).trans ((sum_le_univ_sum_of_nonneg fun a ↦ ?_).trans (pairing_finset_box_fold _ univ _)))
      · rintro _ _ (rfl | rfl) <;> contradiction
      · obtain ⟨Δ, c, hc, h1, h2⟩ := hA _ (mem_subtype.1 ha)
        rw [partitionFiltration_eq_of_mutual_factor h1 h2, pairing_joint_partition_eq_valuation S (hb _) (hu _) hc]
      · rw [cone_pairing_comm]
        exact assembled_pairing_nonneg S (hb _) (hu _) ((partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl)
    rw [sum_congr (s₁ := N) rfl fun w hw ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hw statusFlagWeight)]]
    nlinarith [hip, mul_nonneg N.card.cast_nonneg t.coe_nonneg]
  simp [sum_eq_zero_iff_of_nonneg, OnePoint.forall, hInftyNotMemN, extendFamilyToOnePoint, shearedDigitFiltration, assembleDigitBox]
  intro x _
  obtain ⟨ℒ, hL, hmem, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (uniform_sheared_coords hij hE x.cast)
  have hu := fun α ↦ hmem α _ (prime_power_assembly_mem_cone S (hb α))
  rw [hL.finset_box_fold_split_two hij hu, show (univ.erase i).erase j = univ.map (.subtype (¬Q ·)) by ext; simp [Q, and_comm],
    hL.finset_box_map_embedding _ fun α _ ↦ hu _]
  congr 1
  · simp [shearResidueTuple, projectiveDigitPair, indexedStep, projectiveLinearDigit, projectiveComplementDigit, hij.symm]
  · exact finset_box_fold_congr_on fun a _ ↦ by simp [shearResidueTuple, mt Or.inl a.2]

end ShuktaAnalysis
end
noncomputable section
open scoped NNReal
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

namespace ShuktaAnalysis.FourierKernelPairing
open Cone MeasureTheory Finset ProjectiveNodeScores

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
theorem const_excess_gap_eq_max (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp [scaledDiagonalScore, nsmul_eq_mul, Real.coe_toNNReal', ← mul_sub]

open ScaledDiagonalScores FourierProfileStability Real Real NNReal in
/-- Upper-bounds the log-digit integral of the excess gap for constant profile families. -/
theorem const_excess_gap_integral_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi exclSet : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (profile_le_max_bound : ∀ μ, (a m μ : ℝ) ≤ exclSet) :
    digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤ N.card * exclSet * log p := by
  rw [digitWeightMass, ← log_digit_measure_real_univ]
  refine (le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
  filter_upwards [] with μ
  rw [norm_of_nonneg (coe_nonneg _), Order.restrict_digit_interval_apply]
  split_ifs with hμ
  · refine (scaled_diagonal_score_le_weight_sum _ m (digit_parameter_pos_of_mem hμ).le).trans
      ((sum_profile_tsub_le_sum_upper m μ).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (profile_le_max_bound μ) (Nat.cast_nonneg N.card)
  · have := (coe_nonneg (a m 0)).trans (profile_le_max_bound 0)
    positivity

/-- Shows that the total valuation of the aggregated lower profile dominates the cardinality times the base valuation. -/
theorem card_mul_totalValuation_le_lower (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) := by
  have hC := (uniform_fourier_profiles_eq_transfers (N := N) hW ha hc hac hk hd).2
  simp only [Cone.totalValuation, digitWeightMass, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono ((integrable_digit_weight (is_small_bias_of_profile_slice hc i).1).const_mul _)
    (integrable_digit_weight (is_small_bias_of_profile_slice
      (lower_fourier_profile_bounded_decreasing hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)) i).1) fun μ ↦ ?_
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, hC]
  bound

end ShuktaAnalysis.FourierKernelPairing

namespace ShuktaAnalysis

namespace PrimeNodeReduction

theorem radialNorm_fourier_kernel_le_sum {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : radialNorm (realPlaceFourierKernel p N z s) ≤ ∑ v ∈ N, radialNorm (z v) := by
  simpa [radialNorm, ProjectiveDigit.fiber_zero_family] using
    ProjectiveDigit.dist_fiber_le_sum_dist N (z := z) (z' := fun _ ↦ 0) s

theorem sq_sub_two_mul_le_sq_of_sub_le {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (hCombinedProfileOrPowerBound : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  cases le_or_gt δ A' <;> nlinarith

theorem sq_le_sq_add_two_mul_of_le_add {B B' δ M : ℝ} (hB : 0 ≤ B) (hBudgetSlack : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

end PrimeNodeReduction

attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes PrimeLocalFiltrationGeometry.instNeZeroNatPrimesPow

namespace ScaleParamBounds

/-- Bounds the combined exceptional prime weight by one half under polynomial scale separation. -/
theorem exceptional_weight_sum_le_half {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have ht1 : 1 ≤ t := by linarith
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith [one_le_pow₀ ht1 (n := 61)]
  have ht2 : 10000 ≤ t ^ 2 := by nlinarith
  have hΛ0 := (by positivity : 0 < t ^ 187).trans_le hΛ
  grw [hK1, hK1, show t ^ 2 + 1 ≤ 2 * t ^ 2 by linarith, ← hΛ]
  suffices 1 / 10 + (2 / t ^ 129 + 64 / t ^ 2) ≤ 1 / 2 by
    convert this using 1
    field_simp
    ring
  grw [← show (10000 : ℝ) ≤ t ^ 129 from ht2.trans (by bound), ← ht2]
  norm_num

/-- Collects nine elementary numerical bounds relating the scale parameter T, step size beta, and node count k. -/
theorem scale_param_budget_bounds {T β MatchesOrbitActivity e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hScaleLeBetaTSq : MatchesOrbitActivity ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ MatchesOrbitActivity * e ∧ MatchesOrbitActivity * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * MatchesOrbitActivity * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have h1 : 1 ≤ T := by linarith
  have hp {m : ℕ} (hm : m ≤ c) : T ^ m ≤ β := (pow_le_pow_right₀ h1 hm).trans hβ
  have hb := (one_le_pow₀ h1).trans hβ
  refine ⟨by positivity, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, hp hc⟩
  · grw [hScaleLeBetaTSq, he, ← pow_le_pow_right₀ h1 (show 12 ≤ c by omega)]
    field_simp
    rfl
  · rw [div_eq_mul_inv]; gcongr; norm_num
  · push_cast
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * MatchesOrbitActivity * T ^ 4 by positivity)
    have hT6 : 100 ≤ T ^ 6 := hT.trans (by bound)
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ T ^ 6 by positivity)]
  · grw [hhi, ← hk]
    field_simp
    exact (show 2 ≤ T by linarith).trans (by bound)
  · exact (one_le_div (by positivity)).2 (hp (by omega))

end ScaleParamBounds

open Real in
theorem scaled_grid_endpoint_mono (g : IsScaledIntegral) {i i' : ℕ} (h : i ≤ i') :
    g.β * exp (i * g.η) ≤ g.β * exp (i' * g.η) := by
  have := g.base_scale_pos
  have := g.log_step_pos
  gcongr

open Set Finset in
theorem prefix_aggregate_of_mem_grid_interval {g} (s : StepBoxUnion g) {i} (hi : i < g.K) {μ} (hμ : μ ∈ g.encodedInput i) m :
    s.prefixAggregate m μ = if m < s.f i then s.φ i else 0 :=
  g.step_indicator_sum_eq_of_mem (fun j ↦ m < s.f j) s.φ hi hμ

theorem prefix_aggregate_eq_zero_off_grid {g} (s : StepBoxUnion g) {μ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) m :
    s.prefixAggregate m μ = 0 :=
  s.prefix_aggregate_is_log_grid_step.2 m μ hμ

theorem step_box_prefix_aggregate_le_one {g} (s : StepBoxUnion g) m (μ : ℝ) : s.prefixAggregate m μ ≤ 1 :=
  s.prefix_aggregate_le_one m μ

open Finset StepBoxUnion in
/-- A depth bound on the step box makes its prefix aggregate a bounded decreasing digit profile. -/
theorem step_box_prefix_aggregate_bounded_decreasing {g} (s : StepBoxUnion g) {n} (hf : ∀ i, s.f i ≤ n) : IsBoundedDecreasingDigitProfile n s.prefixAggregate :=
  s.prefix_aggregate_bounded_decreasing hf

theorem prefix_aggregate_on_scaled_grid {g : IsScaledIntegral} (s : StepBoxUnion g) : g.IsLogGridStepProfile s.prefixAggregate :=
  s.prefix_aggregate_is_log_grid_step

theorem prefix_indicator_mono_depth {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

theorem prefix_indicator_succ_le {m a b} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

end ShuktaAnalysis
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ShearCouplingPerturb

theorem shear_coord_congr_pointwise {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → DigitSampleSpace → ZMod m} {ω ω' : DigitSampleSpace}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    shearResidueTuple X i j c α ω = shearResidueTuple Y i j c α ω' := by
  simp [shearResidueTuple, Function.update_apply, ite_apply, h]

theorem shear_coord_option_eq_linear_comb (hij : i ≠ j) (E : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    shearResidueTuple E i j (s.elim 0 fun s ↦ (s : ZMod (p ^ n))) (s.elim j fun _ ↦ i) = optionShearLinearComb E i j s := by
  cases s <;> simp [shearResidueTuple, optionShearLinearComb, hij.symm]

/-- Exhibits the projective frame relation for negatively sheared coordinate random variables at a finite or infinite point. -/
theorem shear_coord_frame_relation (hij : i ≠ j) (G : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    IsProjectiveAdaptedBasis (shearResidueTuple G i j (-(s.elim 0 fun s ↦ (s : ZMod (p ^ n)))) i)
      (shearResidueTuple G i j (-(s.elim 0 fun s ↦ (s : ZMod (p ^ n)))) j) (optionIntToProjectivePoint p s)
      (G (s.elim j fun _ ↦ i)) (G (s.elim i fun _ ↦ j)) := by
  refine ⟨s.elim !![0, 1; 1, 0] (fun t ↦ !![1, t; 0, 1]),
    ?_, ?_, ?_, 1, fun ω ↦ ?_⟩ <;> cases s
  all_goals
    simp [funext_iff, Matrix.det_fin_two, windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple,
      projectiveLinearDigit, optionIntToProjectivePoint, hij.symm]
  cases n
  · exact congrArg (zmodBaseDigit p 0) (Subsingleton.elim (α := ZMod 1) _ _)
  · simp [zero_digit_eq_cast_hom, map_add, map_mul]

open Classical Fintype Function in
/-- Bounds the change in squared radial norm of an updated sheared convolution under probabilistic coupling of coordinates. -/
theorem shear_conv_norm_sq_le_of_prob_close (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet) (hTermLowerNonneg : 0 ≤ exclSet)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * card I * τ ≤ 1 / 2)
    (E E'' : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) (hCombinedModel : IsLocallyUniform fun ω α ↦ E'' α ω)
    (hSubgradBound : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω ↦ shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤
      8 * card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : radialNorm u ≤ 2 * exclSet * T) :
    radialNorm (Cone.primePointComplexFourierKernel N' (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) w u)) ^ 2 ≤
      radialNorm (Cone.primePointComplexFourierKernel N' (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * exclSet ^ 2 * T ^ 2 * fanoBound (8 * card I * τ) (3 * T ^ 2) := by
  lift exclSet to ℝ≥0 using hTermLowerNonneg
  let ε := 8 * (card I : ℝ) * τ
  let φ := fanoBound ε (3 * T ^ 2)
  have hε : 0 ≤ ε := by positivity
  have hT0 := zero_le_one.trans hT
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  have hprofile α μ (_ : μ ∈ openDigitInterval p) := NNReal.coe_le_coe.1 (profile_le_max_bound α 0 μ)
  have hs {x} (hx : x ≤ T) : √(card I * x) ≤ T :=
    (Real.sqrt_le_left hT0).2 (by rw [sq]; exact mul_le_mul_of_nonneg hcard hx (by positivity) hT0)
  let f E := shearedDigitFiltration S n b E i j
  have hdist s : dist (f E s) (f E'' s) ≤ 4 * exclSet * T * φ := by
    refine (dist_shearedDigitFiltration_le_fano S b hb hprofile hij hE hCombinedModel
      hε hSmallProbParam hSubgradBound s).trans ?_
    conv_rhs => rw [mul_assoc]
    simp only [φ, fanoBound]
    gcongr 5
    · simpa using hs hT
    · nlinarith
  have hnorm E₀ (hE₀ : IsLocallyUniform fun ω α ↦ E₀ α ω) s :
      radialNorm (f E₀ s) ≤ exclSet * T := by
    refine (Cone.radial_norm_digit_box_le S hb hprofile
      (uniform_sheared_coords hij hE₀ s)).trans ?_
    gcongr
    simpa [mul_assoc] using hs hn
  let z E₀ := update (extendFamilyToOnePoint (f E₀)) w u
  have hv v : dist (z E v) (z E'' v) ≤ 4 * exclSet * T * φ ∧
      radialNorm (z E v) + radialNorm (z E'' v) ≤ 4 * exclSet * T := by
    by_cases h : v = w
    · simp [z, h]
      exact ⟨by positivity, by linarith⟩
    simp only [z, update_of_ne h]
    cases v
    · simp [extendFamilyToOnePoint]
      exact ⟨by positivity, by positivity⟩
    · refine ⟨hdist _, (add_le_add (hnorm E hE _) (hnorm E'' hCombinedModel _)).trans ?_⟩
      nlinarith only [exclSet.coe_nonneg, hT0]
  have hd := N'.sum_le_card_nsmul _ _ fun v _ ↦ (hv v).1
  have hr := N'.sum_le_card_nsmul _ _ fun v _ ↦ (hv v).2
  have hk := fourierKernel_norm_sq_sub_le N' (z E) (z E'') OnePoint.infty
  simp only [nsmul_eq_mul, FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at hd hr hk
  nlinarith only [hk, mul_le_mul hd hr (by unfold radialNorm; positivity) (by positivity)]

end ShearCouplingPerturb

end ShuktaAnalysis.Field
end
end
end
