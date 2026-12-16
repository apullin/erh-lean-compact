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

/-- The enlarged scale has prescribed error and capacity growth sufficient for combining digit lifts. -/
def IsEnlargedLiftScale (w : ShuktaAnalyticData L) (s sU : DigitApproximationScales) :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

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
  have hK1 : (1 : ℝ) ≤ 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hK : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h3 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.fieldConstant) ^ 2 := by gcongr; linarith
    have h4 : (200 : ℝ) ≤ w.fieldConstant ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h3 hc0.le, mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ w.fieldConstant ^ 3),
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 5 ≤ 10)]
  have h6 : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by
    nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by norm_num : 10 ≠ 0)]
  let s : DigitApproximationScales :=
    { sc with e := (sc.T ^ a)⁻¹, entropy_drop_pos := by positivity, error_le_scale_bound := hN.trans hU
              mismatch_le_error_ratio_pow := hm, weight_normalizer_ge_error_ratio := hΛ }
  let s₁ : DigitApproximationScales :=
    { s with n := 1, one_le_digit_depth := le_rfl, depth_mul_log_endpoint_le := by simpa using sc.log_upperY_le_scaleT }
  let sU : DigitApproximationScales :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             entropy_drop_pos := by positivity, error_le_scale_bound := hU
             scale_le_size_bound := by nlinarith [le_mul_of_one_le_right h0.le (by linarith : 1 ≤ sc.G)]
             mismatch_le_error_ratio_pow := hm.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hN h0.le) 4)
             weight_normalizer_ge_error_ratio := le_trans (pow_le_pow_left₀ (by positivity) (by
               rw [div_le_div_iff₀ (by positivity) (by positivity)]
               linarith [mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹)]) 20) hΛ }
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, hI⟩, hCA.1⟩, hCA⟩⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, mul_le_mul_of_nonneg_right h6 hu, ?_, s.log_G_div_e_le_scaleT⟩⟩
  dsimp only [s, sU]
  linarith [mul_le_mul_of_nonneg_right h6 hu, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hT]

end AuxiliaryPairingBounds
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal
noncomputable section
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
      have := zero_le_one.trans hY₀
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

/-- Constructs prime power digit reductions for a uniform modular sample while preserving independence from an auxiliary variable. -/
theorem exists_indep_prime_power_digits {sc : DigitApproximationScales} {P}
    (hP : P ∈ w.CoordinateSubspace) (hPsc : P ∈ sc.ω.S) {q : ℕ} [NeZero q]
    (hSize : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {Δ} [Fintype Δ] {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun _ ↦ w.liftBasisVariable 1 X) ∧
        Indep (fun t i ↦ E i t) Z := by
  classical
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h := pow_le_pow_left₀ hP0 (sc.has_bounded_filtration_support P hPsc).2 sc.n
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hτ := sc.mismatch_tolerance_pos
  have hτ1 := PrimePowerResidueTower.LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc
  have hd' : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have := pow_nonneg hP0 sc.n
  have hDenomFactorization : (P : ℕ) ^ sc.n ≤ q := by exact_mod_cast (by nlinarith : (P : ℝ) ^ sc.n ≤ q)
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero sc.n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n
  obtain ⟨F, quotientSample, hFirstCodeUniform, hFamilyCompatibility, hpr⟩ := locally_uniform_of_interval_shear (σ := Unit) (m := m) (fun _ ↦ w.binaryFormBasisPolynomial 1)
    (q := fun _ ↦ q) (X := fun _ ↦ X) (DigitLiftEquivariance.uniform_unit_family hX) integerNodeProjectiveConv
    (Indep.mono hXZ (fun _ _ h ↦ funext fun _ ↦ h) (DigitProbabilityLemmas.determined_by_refl Z)) (fun _ ↦ hDenomFactorization)
  let conjugateResidueHoms : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' ↦
    (w.primePowerResidueHom P hP sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  refine ⟨fun i o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F i.1 o) i.2, ⟨?_, fun α τ' ↦ ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (w.bijective_coordinate_prime_galois_eval hP sc.n)
      (DigitProbabilityLemmas.locally_uniform_fst_of_pair (E' := fun o (u : Unit) ↦ quotientSample u o)
        (DigitProbabilityLemmas.locally_uniform_comp_equiv hFirstCodeUniform (Equiv.arrowProdEquivProdArrow Unit _ _)))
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
  · refine Indep.mono hFamilyCompatibility (fun ω ω' h ↦ ?_) (DigitProbabilityLemmas.determined_by_refl Z)
    funext i
    simp only [show F i.1 ω = F i.1 ω' from congrFun (congrArg (fun p ↦ p.2.1) h) i.1]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.CombinedDigitReductions
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.TwoTermFiberDecomposition
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- A duplicate free list supported on two distinguished indices reduces to their conditional box convolution. -/
theorem foldr_box_eq_box_of_support_pair {X ι : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [DecidableEq ι] (u : ι → X) {a b}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro hnd hz
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.foldr_cons, ih hnd.2 fun j hj ↦ hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hnd.1, Ne.symm hab]
    by_cases hib : i = b
    · subst hib
      simp only [hnd.1, hab, if_false, box_zero_right, List.mem_cons, true_or, false_or, if_true]
      exact cone_box_comm _ _
    rw [hz i List.mem_cons_self hia hib, box_zero_left]
    simp [Ne.symm hia, Ne.symm hib]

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
    · dsimp only
      convert w.toRationalShuktaData.fiber_digit_filtration_weighted_sum P Finset.univ ![g.intervalBlockDigitProfile iA tileEnd, rankProfile.prefixRankDropProfile iA] 1
        (fun i _ ↦ by fin_cases i <;> simpa) (hE _) using 2
      · rw [← IsScaledIntegral.interval_block_box_prefix_aggregate g htA, ← EquivariantLimitData.rank_drop_box_prefix_aggregate rankProfile hIndexLtGridTop]
        funext m μ
        simp only [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, if_true,
          Fin.sum_univ_two, Pi.one_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : i < iA
        · simp [h, show ¬ iA ≤ i by omega]
        · simp [h]
      · rw [FiniteDigitModels.finset_box_fold_split_two]
        simp
    · have h1 : i.2 ≠ 1 := fun h ↦ hi (Prod.ext rfl h)
      convert MatrixDefectCalculus.special_fiber_digit_zero_profile w.toRationalShuktaData P n (hE i) using 2
      funext m μ
      simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, h1]
  · unfold finsetBoxFold
    rw [foldr_box_eq_box_of_support_pair _ (fun h ↦ hσ (congrArg Prod.snd h).symm : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ)) _ (Finset.nodup_toList _)
      fun i _ h1 h2 ↦ ?_]
    · simp only [Finset.mem_toList, Finset.mem_univ, ite_true]
      rw [← IsScaledIntegral.interval_block_box_prefix_aggregate g htA, ← EquivariantLimitData.rank_drop_box_prefix_aggregate rankProfile hIndexLtGridTop]
      congr 2 <;> funext m μ <;>
        simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox, EquivariantLimitData.rankDropPrefixBox, hσ, Ne.symm hσ]
    · have ha : i.2 ≠ 1 := fun h ↦ h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h ↦ h2 (Prod.ext rfl h)
      convert MatrixDefectCalculus.special_fiber_digit_zero_profile w.toRationalShuktaData P n (hE i) using 2
      funext m μ
      simp [StepBoxUnion.prefixAggregate, galoisIndexedStepBoxes, ha, hb]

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
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hdc := w.card_basis_index_le_field_constant
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hc1 := hd1.trans hdc
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS2 : S = 2 * G₀ + 4 := by rw [hS]; push_cast; ring
  have hl0 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h := Real.log_le_log (div_pos (by linarith) he₀) (show 2 * S / e₀ ≤ 12 * (G₀ / e₀) by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) he₀.le)
    rw [Real.log_mul (by norm_num) (div_pos (by linarith) he₀).ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  have h18 := mul_le_mul_of_nonneg_left (mul_le_mul (show S ≤ 6 * G₀ by linarith) hL hl0 (by linarith)) (by linarith : (0 : ℝ) ≤ w.fieldConstant)
  have hcT : 100 ≤ w.fieldConstant * sc.T := by nlinarith
  have hX : 100 * G₀ ≤ w.fieldConstant * sc.T * G₀ := by nlinarith
  have hB0 : 0 ≤ w.fieldConstant * (S * Real.log (2 * S / e₀)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hl0)
  have hBG : ((2 : ℕ) : ℝ) * G₀ + w.fieldConstant * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀) ≤ sc.G := by push_cast; linarith
  have hdG : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have key : ∀ B, 0 ≤ B → B ≤ sc.G → (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * B) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := fun B h0 h1 ↦ by
    refine le_trans ?_ sc.weight_normalizer_ge_error_ratio
    have h17 : 4096 ≤ sc.G ^ 17 / sc.e ^ 17 := by
      rw [le_div_iff₀ (by positivity)]
      calc 4096 * sc.e ^ 17 ≤ 100 ^ 17 * 1 := mul_le_mul (by norm_num) (pow_le_one₀ hep.le (by linarith)) (by positivity) (by norm_num)
        _ ≤ sc.G ^ 17 := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) (by linarith) 17
    have h3 : (Fintype.card w.D : ℝ) * (S * B) ≤ sc.G ^ 3 := by
      calc _ ≤ sc.G * (sc.G * sc.G) := mul_le_mul hdG (mul_le_mul (by linarith) h1 h0 (by linarith)) (mul_nonneg hS0 h0) (by linarith)
        _ = sc.G ^ 3 := by ring
    calc _ = 4096 * ((Fintype.card w.D : ℝ) * (S * B) / sc.e ^ 3) := by push_cast; ring
      _ ≤ sc.G ^ 17 / sc.e ^ 17 * (sc.G ^ 3 / sc.e ^ 3) := by gcongr
      _ = _ := by ring
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y]
  have hu0 : ∀ i, (u i).slopeMoment = 0 ∧ w.HasNearbyRationalFiltration (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨J₁.slopeMoment w hY, J₁.approx Y hY⟩, ⟨J₂.slopeMoment w hY, J₂.approx Y hY⟩]
  obtain ⟨hBW, hRL⟩ := w.nearby_rat_and_reduction_weighted_sum Finset.univ (N := 2) (by simp) (by norm_num) u
    (fun _ ↦ 1) sc.ω hω (fun i _ ↦ (hu0 i).1) (fun i _ ↦ (hu0 i).2) (fun _ _ ↦ le_rfl) hG₀
    (by linarith) he₀ (by linarith) (by positivity) hS (key _ (by push_cast; linarith) hBG)
  simp only [one_smul] at hBW hRL
  have hx := FiniteDigitModels.finset_box_fold_split_two u
  rw [hx] at hBW hRL
  refine ⟨hx ▸ w.special_fiber_digit_sum_reindex Finset.univ u (fun i _ ↦ (hu0 i).1),
    ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hBW (by linarith) hBG (by push_cast; linarith), ?_⟩
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono (ω := sc.ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := sc.ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := sc.ω) (J₁.names Y hY) (J₂.names Y hY)) hRL)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  convert_to dist (w.reducedSubspaceHom P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₁ (E ((), 1)) ⊞₂ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E fun i ↦ (residue_family_coordinate w hE i Y rfl).1
  rw [FiniteDigitModels.finset_box_fold_split_two] at hm
  refine (dist_triangle _ ((w.reducedSubspaceHom P (J₁.Y Y)) ⊞₂ (w.reducedSubspaceHom P (J₂.Y Y))) _).trans
    ((add_le_add hm ((dist_box_le_sum_dist _ _ _ _).trans (add_le_add (h₁ _ (residue_family_coordinate w hE ((), 1) Y rfl)) (h₂ _ (residue_family_coordinate w hE ((), σ) Y rfl))))).trans ?_)
  push_cast
  linarith only [he, he₀]

private theorem shrink_lift_tolerance {sc sc' : DigitApproximationScales} (hω : sc'.ω = sc.ω)
    (hn : sc'.n = sc.n) (hτ : sc'.τ ≤ sc.τ) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.DigitPatternLiftFamily sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e) :
    ∃ K : w.DigitPatternLiftFamily sc'.ω β q sc'.n a sc.G sc.G sc.e sc'.τ sc.e, K.Y = J.Y := by
  rw [hω, hn]
  exact J.mono w le_rfl le_rfl le_rfl hτ le_rfl

/-- An approximate projective pair supplies digit reductions for its evaluation on a uniform sample. -/
theorem digit_reduction_of_projective_pair {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) :
    w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile β fun _ : Unit ↦ a) (fun _ ↦ w.liftBasisVariable 1 X) (J.Y X) := by
  classical
  refine ⟨J.toDigitPatternLiftFamily.slopeMoment w hX, J.approx X hX, ?_⟩
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (J.names X hX)
    (sc.errorParam_le_one_div_hundred.trans (by norm_num)) fun P _ hP E hE ↦ ?_
  change dist _ (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [w.productSpecialFiber_singleGalois_eq_box β P sc.n (b := fun _ : Unit ↦ a) (fun _ ↦ J.prefixAggregate) E hE.1, Finset.univ_unique]
  simp only [finsetBoxFold, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_right]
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
  unfold ShuktaAnalyticData.boxGaloisLifts finsetBoxFold
  generalize (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList = l
  induction l with
  | nil => intro g E _; simp [digit_smul_zero]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons]; exact Eqv.box (J a).eqv ih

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
  have h0 : 0 < T := by linarith
  refine FanoErrorBounds.fano_bound_le_two_mul_of_pow_four hx0 (by positivity) (hx.trans ?_) (by rwa [inv_pow, ← pow_mul]) ?_
  · rw [one_div]; exact inv_anti₀ two_pos ((by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ (by linarith) (by norm_num)))
  · calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
      _ = ((T ^ 10)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]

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
  have hd : m0 ∣ componentModulus := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [truncatedOuterDigits]
  refine Prod.ext (funext fun j ↦ by simp only [h]) (funext fun j ↦ ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [cast_val_eq_cast_val_mod_of_dvd hd (Y o j), cast_val_eq_cast_val_mod_of_dvd hd (Y o' j)]
  exact congrArg (fun t : ZMod componentModulus ↦ ((t.val : ℕ) : ZMod m0)) (congrFun h j)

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
  obtain ⟨h1, hω, hT, he, hτ, hG, -, -⟩ := h₁
  obtain ⟨hFiberCondition, hn', hLowerEndpointDef, hY', hUT, hτeq, -, hGeq, hBasisEmbeddingOrPos, hTotalErrorLeOne, log_node_abs_le_sq⟩ := hU
  have hτ' := hτeq.le
  have hG' : 50 * w.fieldConstant * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sU.T * s.G ≤ sU.G := by rw [hGeq, hUT]
  obtain ⟨⟨-, hW⟩, -, -, hAnalyticConstantPowBound⟩ := hScaleIntegralRegime
  obtain ⟨-, -, hScalePowLeBeta, hScalePowLeLo, -⟩ := hW
  have hHundredLeTime := s.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ s.T := by linarith
  have hd1 := w.one_le_card_basis_index
  have hd1' : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd1
  have hdc := w.card_basis_index_le_field_constant
  have hc1 := hd1'.trans hdc
  have hc : w.fieldConstant ≤ s.T := (le_self_pow₀ hc1 (by norm_num)).trans hAnalyticConstantPowBound
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hBetaMulScaleGeOne : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) hOneLeScale
  have hTermwiseComparison :=
    (pow_le_pow_right₀ hSummationOrLowerBound (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) hBetaMulScaleGeOne a)
  have hScaleTLtLower : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo := lt_of_le_of_lt hc hScaleTLtLower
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
  have hCancelScalar := (box_product_identities_of_indep hMiddleIndepSplitOuter hMN ((fun p _ ↦ (cone_pairing_zero_left p).le)) (by rwa [box_zero_right]) hMiddleEvalFixed
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (hTruncatedOuterFixed.mono (DigitProbabilityLemmas.determined_by_pair_left _ _)) (hTailPartitionFixed.mono (DigitProbabilityLemmas.determined_by_pair_right _ _))).2.2
  simp only [box_zero_right, box_zero_left] at hCancelScalar
  have key := Setoid.ext_iff.mp (ker_outer_digits_eq_ker_split_outer (D := w.D) hA hq)
  have hPR : IsDeterminedBy (commonRefinement (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o)) (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))
      (fun o ↦ outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h ↦ (key _ _).1 h
  rw [← (partition_joint_eq_box_of_indep (W := w.W) hct).1, partitionFiltration_eq_of_mutual_factor hPR fun o o' h ↦ (key _ _).2 h] at hCancelScalar
  refine (dist_triangle _ ((((tileProjectivePair α).Y fun o ↦ lowerFrameTruncation (componentModulus α) (Y o)) ⊞₂ ((twistedPrefixPair α).Y (fun o ↦ lowerFrameTruncation (componentModulus α) (Y o)) ⊞₂
    kernelPartitionFiltration w.W (fun o ↦ tailDigits (componentModulus α) (D.v' α) (Y o)))) ⊞₂ kernelPartitionFiltration w.W (fun o ↦ truncatedOuterDigits w.m0 (D.M α) D.v₁ (componentModulus α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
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
    · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hl := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (D.v' α))) (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Dvd.intro_left _ hq.symm)) : ((D.v' α : ℕ) : ℝ) ≤ commonModulus)
      have hlq := (JB α).log_modulus_le_budget
      have hTopPowFourLeG := s.scale_le_size_bound
      have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Fintype.card w.D))
      push_cast at this ⊢
      linarith
    · intro _
      rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦ ht (by
        simpa only [Nat.cast_one, one_mul] using CombinedDigitReductions.lift_eq_prefix_add_mul_tail hq (w.binaryFormBasisPolynomial 1) (Y t))]
      linarith [s.mismatch_tolerance_pos]
    · intro P hP
      exact CombinedDigitReductions.exists_indep_prime_power_digits w ((JB α).prime_support_in_coordinates hP)
        hP (twistedPrefixPair α).hat hUniformPrefixDigits hUniformTailDigits.1 hlt
  · rw [hExpLogEquality, hSecondWitness, ← hCancelScalar]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    obtain ⟨hmid, hDecompositionEq, hind⟩ := locally_uniform_pair_iff.1 (uniform_middle_truncated_outer_digits hA hq hY)
    have hM1 : (1 : ℝ) ≤ (D.M α) := by exact_mod_cast NeZero.one_le
    have hBaseModulusPositiveReal : (1 : ℝ) ≤ w.m0 := by exact_mod_cast NeZero.one_le
    have hInnerRadixGeOneReal : (1 : ℝ) ≤ D.v₁ := by exact_mod_cast NeZero.one_le
    have hTG := s.scale_le_size_bound
    have hT2 := sU.hundred_le_scale
    have he0 := s.entropy_drop_pos
    have hG0 : 0 < s.G := by linarith
    have h0 : 0 ≤ 50 * w.fieldConstant * sU.T * s.G := by positivity
    have hd2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2 : (Fintype.card w.D : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2) h0
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) 2 : (2 : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2) h0
    have hNewPrimeSupportValid : w.HasFiniteSupportBound sU.ω := by rw [hFiberCondition, ← hω]; exact (tileProjectivePair α).prime_support_in_coordinates
    choose ζ hζ using fun τ₀ ↦ CombinedDigitReductions.shrink_lift_tolerance w hFiberCondition hn' hτ' (J α τ₀).toDigitPatternLiftFamily
    have hx := ShuktaAnalyticData.near_minimizer_of_digit_lift_box_sum w (sc := sU) (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
      (by rw [Finset.card_univ, w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]) hd1 (fun τ₀ ↦ ((), τ₀)) (fun i _ j _ h ↦ congrArg Prod.snd h)
      (fun i ↦ (galoisIndexedStepBoxes D.σ (D.g.intervalBlockBox (D.iA α) (D.tileEnd α)) ((D.rankProfile α).rankDropPrefixBox (D.iA α)) i.2).prefixAggregate) (fun i h ↦ absurd rfl (h i.2 (Finset.mem_univ _)))
      (fun i ↦ by rw [hn']; exact (J α i.2).prefixAggregate) ζ hNewPrimeSupportValid he0.le _ (fun _ _ ↦ hmid) (fun _ ↦ w.liftBasisVariable 1 fun o ↦ middleDigits w.m0 (D.M α) (Y o)) (fun _ _ ↦ rfl)
      he0 hTotalErrorLeOne hBasisEmbeddingOrPos (by linarith) log_node_abs_le_sq (by linarith [Real.add_one_le_exp sU.T]) (by linarith)
    simp only [hζ] at hx
    have hA1 := h1 ▸ (tileProjectivePair α).prefixAggregate
    obtain ⟨J₀, hJ₀⟩ : ∃ J' : w.DigitPatternLiftFamily s.ω 1 (componentModulus α) 1 (D.g.intervalBlockDigitProfile (D.iA α) (D.tileEnd α)) s.G s.G s.e s.τ s.e, J'.Y = (tileProjectivePair α).Y := by
      rw [← hω, ← h1, ← hG, ← he, ← hτ]; exact ⟨(tileProjectivePair α).toDigitPatternLiftFamily, rfl⟩
    obtain ⟨J₁', hJ₁'⟩ := ShuktaAnalyticData.DigitPatternLiftFamily.raise_order_at_node w hA1 J₀ s.one_le_digit_depth
    obtain ⟨K₁, hK₁⟩ := CombinedDigitReductions.shrink_lift_tolerance w hFiberCondition hn' hτ' J₁'
    obtain ⟨K₂, hK₂⟩ := CombinedDigitReductions.shrink_lift_tolerance w hFiberCondition hn' hτ' (twistedPrefixPair α).toDigitPatternLiftFamily
    have hx' := CombinedDigitReductions.digit_reduction_box_of_fiber_identity w sU D.σ _ K₁ K₂
      (fun P E hE ↦ TwoTermFiberDecomposition.special_fiber_sum_eq_tile_box_limit w P sU.n D.g D.σ (D.rankProfile α) (D.iA α) (D.tileEnd α) (D.tiles α).2.1 (D.tiles α).2.2
        ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm ↦ hA1.2.2.2 m (sU.one_le_digit_depth.trans hm)⟩ (hn' ▸ (twistedPrefixPair α).prefixAggregate) E hE)
      hNewPrimeSupportValid he0 (by linarith [mul_le_mul_of_nonneg_right hd1' he0.le]) (by linarith) log_node_abs_le_sq (by linarith) _ hUniformPrefixDigits
    rw [hK₁, hK₂, hJ₁', hJ₀] at hx'
    refine w.dist_box_near_minimizers_affine_le hNewPrimeSupportValid (hc.trans hUT.ge) (ν := Unit) (fun i ↦ by rw [hn']; exact (J α i.2).prefixAggregate)
      (fun i k μ ↦ (J α i.2).le_one k μ) hx hx' hDecompositionEq.1 hDecompositionEq ?_ (fun _ c ↦ outerDigitShift (w.binaryFormBasisPolynomial 1) w.m0 (D.M α) c) (m := w.m0)
      (Nat.pos_of_ne_zero (NeZero.ne w.m0)) (by rw [hLowerEndpointDef]; linarith) ?_ ?_
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hvm : (D.v₁ : ℝ) * w.m0 ≤ (componentModulus α) := by
        rw [hA]; push_cast
        linarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ D.v₁ * w.m0)]
      have hl : Real.log D.v₁ + Real.log w.m0 ≤ Real.log (componentModulus α) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hvm
      have hlq := (tileProjectivePair α).log_modulus_le_budget
      rw [hT] at hlq
      have hTopPowFourLeG := sU.scale_le_size_bound
      have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Fintype.card w.D))
      linarith
    · intro _
      rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun t ht ↦
        ht (lift_prefix_eq_middle_add_outer_shift hA hq (w.binaryFormBasisPolynomial 1) (Y t))]
      linarith [sU.mismatch_tolerance_pos]
    · intro P hP
      exact CombinedDigitReductions.exists_indep_prime_power_digits w (hNewPrimeSupportValid hP)
        hP (by rw [hY', hn', hτeq]; exact (J α 1).hat) hmid hDecompositionEq.1 hind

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
  · simp [levelOfSlot, digitCoordinate, a.2]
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
  rw [w.card_basis_index_eq_finrank, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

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
    (hF : G.IsAdmissiblePartitionPair w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {Y : Type*} [PseudoMetricSpace Y] (ν : w.W.M.F → Y) (v : ℕ → DigitSampleSpace → 𝓞 L) (optionModulus : ℕ → ℕ) [∀ j, NeZero (optionModulus j)]
    (inputLiftFamily : TowerLiftFamily w sc G.inputModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (replacementLiftFamily : TowerLiftFamily w sc optionModulus (fun r σ ↦ (C.S r σ).prefixAggregate) G₀ e₀ ε₀)
    (hu : ∀ j < G.n, IsLocallyUniform fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o))
    (hiv : ∀ j < G.n, w.liftBasisVariable 1 (fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus j) (v j o)) = v j)
    (hPlaceSingleStep : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.spliceTowerValues v k) (v k)) x' →
      dist (ν x') (ν x) ≤ g.β / sc.T) :
    dist (ν (finsetBoxFold (Finset.range G.n ×ˢ Finset.univ) fun levelTwist ↦
        (replacementLiftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (optionModulus levelTwist.1) (v levelTwist.1 o)))
      (ν (G.inputEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) inputLiftFamily)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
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
  have hSplice : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C r) (G.familyAtCut r (G.spliceTowerValues v r) (G.spliceTowerValues v h r)) (Q h) := by
    intro r hr h h1 h2
    have hmem : ∀ i ∈ s, i.1 < G.n := fun _ hi ↦ Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have hZ : ∀ k < G.n, IsLocallyUniform (Z (decide (k < h)) k) := fun k hk ↦ by
      cases decide (k < h)
      exacts [hu k hk, G.uniform_input_marginal hk]
    let e (i : ℕ × (L ≃ₐ[ℚ] L)) := (G.digitCoordinate r hr i.1, i.2)
    let J' (i : ℕ × (L ≃ₐ[ℚ] L)) : w.DigitPatternLiftFamily sc.ω i.2 (q (decide (i.1 < h)) i.1) sc.n (G.profileAtSlot C r (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
      cast (congrArg (fun a ↦ w.DigitPatternLiftFamily sc.ω i.2 (q (decide (i.1 < h)) i.1) sc.n a G₀ G₀ e₀ sc.τ ε₀)
        (G.profile_at_encoded_level C hr i.1 i.2).symm) (J (decide (i.1 < h)) i.1 i.2)
    have hY (i) : (J' i).Y = (J (decide (i.1 < h)) i.1 i.2).Y := lift_family_eval_cast_profile (G.profile_at_encoded_level C hr i.1 i.2).symm _
    have key := w.near_minimizer_of_digit_lift_box_sum (sc := sc) s
      (by rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
      (Nat.mul_pos (Nat.succ_pos _) w.card_basis_index_pos) e
      (fun i hi j hj h ↦ Prod.ext (G.digit_coordinate_eq_iff_copy_eq hr (hmem i hi).le (hmem j hj).le (congrArg Prod.fst h)) (congrArg (fun p ↦ p.2) h))
      (G.profileAtSlot C r) (fun α hα ↦ by
        by_cases h : G.levelOfSlot r α.1 < G.n
        · exact (hα (G.levelOfSlot r α.1, α.2) (Finset.mem_product.2 ⟨Finset.mem_range.2 h, Finset.mem_univ _⟩)
            (Prod.ext (G.encode_level_of_slot hr α.1 h) rfl)).elim
        · show (C.S (G.n - G.levelOfSlot r α.1) α.2).prefixAggregate = 0
          rw [show G.n - G.levelOfSlot r α.1 = 0 by omega]
          exact C.prefix_aggregate_of_zero_steps _) (fun α ↦ C.bounded_decreasing_prefix_profile _ _) J' hF.scale_capacity_bound.2.2.1.2.1
      (le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P) ((J (decide (0 < h)) 0 1).names (Z _ 0) (hZ 0 (Nat.zero_lt_of_lt hr))))
      (fun i ↦ Z (decide (i.1 < h)) i.1) (fun i hi ↦ hZ i.1 (hmem i hi)) (G.familyAtCut r (G.spliceTowerValues v r) (G.spliceTowerValues v h r))
      (fun i hi ↦ by
        rw [G.family_at_cut_encode_eq_splice v hr h1 h2 (hmem i hi).le]
        have (input : Bool) : (if input then w.liftBasisVariable 1 (G.X i.1) else v i.1) = w.liftBasisVariable 1 (Z input i.1) := by
          cases input
          exacts [(hiv i.1 (hmem i hi)).symm, rfl]
        simpa only [spliceTowerValues, decide_eq_true_eq] using this (decide (i.1 < h)))
      hF.lift_error_pos (by push_cast; linarith [hF.share]) (by push_cast; linarith [hF.total_lift_error_le_scale]) hF.one_le_lift_capacity hF.log_lift_ratio_le_T
      (by push_cast; nlinarith [hF.card_le, Real.add_one_le_exp sc.T]) (by push_cast; linarith [hF.lift_capacity_le_scale])
    simpa only [hY] using key
  let f (h : ℕ) := ν (Q h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := fun k hk ↦ by
    apply hPlaceSingleStep k hk
    · simpa only [spliceTowerValues, ite_eq_left (Nat.lt_succ_self k)] using hSplice k hk (k + 1) (Nat.le_succ _) le_rfl
    · simpa only [spliceTowerValues, ite_eq_right (lt_irrefl k)] using hSplice k hk k le_rfl (Nat.le_succ _)
  have hn : Q G.n = G.inputEvaluation w _ inputLiftFamily :=
    finset_box_fold_congr_on fun p hp ↦ congrArg (fun input ↦ (J input p.1 p.2).Y (Z input p.1)) (decide_eq_true (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
  have hb := (dist_le_range_sum_dist f G.n).trans (Finset.sum_le_sum fun i hi ↦ step i (Finset.mem_range.1 hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc] at hb
  unfold f at hb
  rwa [hn] at hb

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
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a := fun i : Fin G.n × (L ≃ₐ[ℚ] L) ↦ (C.S (G.n - i.1) i.2).prefixAggregate
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun levelTwist ↦ (if h : levelTwist.1 < G.n then ⟨levelTwist.1, h⟩ else ⟨0, hnpos⟩, levelTwist.2)
  have he : ∀ k (hk : k < G.n) τ', e (k, τ') = (⟨k, hk⟩, τ') := fun k hk τ' ↦ by simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi ↦ Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily sc.ω (e i).2 (q i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i ↦ liftFamily (G.n - ((e i).1 : ℕ)) i.1 i.2
  have hPointwiseRewrite : (finsetBoxFold s fun i ↦ (J i).Y (Z i.1)) =
      finsetBoxFold s fun levelTwist ↦ (liftFamily (G.n - levelTwist.1) levelTwist.1 levelTwist.2).Y (Z levelTwist.1) := by
    refine finset_box_fold_congr_on fun i hi ↦ ?_
    obtain ⟨k, τ'⟩ := i
    show (liftFamily (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have key := w.near_minimizer_of_digit_lift_box_sum (sc := sc) (q := fun i ↦ q i.1) s
    (by rw [Finset.card_product, Finset.card_range, Finset.card_univ, card_galois_eq_card_basis w]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
    (Nat.mul_pos (Nat.succ_pos _) w.card_basis_index_pos) e
    (by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      cases hij
      rfl)
    a (by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]) (fun α ↦ C.bounded_decreasing_prefix_profile _ _) J
    hF.scale_capacity_bound.2.2.1.2.1 hε₀ (fun i ↦ Z i.1) (fun i hi ↦ integerNodeProjectiveConv i.1 (hmem i hi)) V
    (by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact hV ⟨k, hmem _ hi⟩) hF.lift_error_pos (by push_cast; linarith [hF.share]) (by push_cast; linarith [hF.total_lift_error_le_scale])
    hF.one_le_lift_capacity hF.log_lift_ratio_le_T
    (by push_cast; nlinarith [hF.card_le, Real.add_one_le_exp sc.T, Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)])
    (by push_cast; linarith [hF.lift_capacity_le_scale])
  rwa [hPointwiseRewrite] at key

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.PrimePowerResidueTower
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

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
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF inputLiftFamily ↦ ?_⟩
  let ν := fun y : w.W.M.F ↦ (w.toPlaceEmbedding p₀).centeredFiltrationLift (g.β.toNNReal • y)
  have hc : ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.largeHybrid k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.largeHybrid k) (G.has_nontrivial_field_element k)) x' →
      dist (ν x') (ν x) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.smallHybrid c' k) (w.liftBasisVariable 1 (G.X k))) x →
      w.HasCenteredDigitBoxLift sc (G.profileAtSlot C k) (G.familyAtCut k (G.smallHybrid c' k) (G.small (G.scaledRTop c') k)) x' →
      dist (ν x') (ν x) ≤ g.β / sc.T := open TowerCoordinateSplit in fun k hk ↦ by
    classical
    let r := G.n - 1 - k
    let σ := stepAutomorphism G.n τ₀ τ₁ r
    let j : Fin (G.n - k) := ⟨0, by omega⟩
    have hj0 : (j : ℕ) = 0 := rfl
    have hr : r < G.n := by omega
    have e1 : G.n - G.levelOfSlot k none = r + 1 := by simp only [levelOfSlot, r]; omega
    have e2 : G.n - G.levelOfSlot k (some (.inr j)) = r := by simp only [levelOfSlot, hj0, r]; omega
    have hU := uniform_pair_and_remaining_selected G hk
    have stepBound := H w sc g hF.scale_capacity_bound p₀ (by rw [hF.place_prime_eq_tower_prime]; exact hF.base_prime_le_T) (Fin k) (Fin (G.n - k)) j
      (by rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hk.le]; push_cast; nlinarith [hF.card_le, Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)]) σ
      (fun i ↦ C.S (G.n - G.levelOfSlot k i.1) i.2) (fun _ _ ↦ C.field_equiv_apply_eq_pow _ _ _) (fun _ _ ↦ C.final_family_le_partition _ _ _) (C.l r) (C.Lw r)
      (fun i h1 h2 ↦ by beta_reduce; rw [e1, e2, C.active_profile_step _ hr i, if_pos ⟨h1, h2⟩])
      (fun i h ↦ by beta_reduce; rw [e1, e2, C.active_profile_step _ hr i, if_neg (by omega), add_zero])
      (by rw [hF.place_prime_eq_tower_prime]; exact C.middle_regime_residual _ hr)
      (fun τ' hτ' i ↦ by beta_reduce; rw [e1, e2, C.inactive_profile_unchanged _ hr τ' hτ'])
      (G.inputModulus k) (LowerInputs G k) (UpperInputs G k) (G.X k) (low G k) (high G k)
      (card_lower_inputs_le_exp_T hF k) (card_upper_inputs_le_exp_T hF k) hU
    have hX := hU.1.comp fun t ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) t.1
    refine ⟨fun x x' hx hx' ↦ ?_, fun c' hc' x x' hx hx' ↦ ?_⟩
    · rw [show ∀ v, G.familyAtCut k (G.largeHybrid k) v = fun α ↦ α.elim v fun γ ↦ w.liftBasisVariable 1 (largeSideSample G k γ) from fun v ↦ funext fun α ↦ by
        rcases α with _ | a | j
        exacts [rfl, (lift_large_side_eq_hybrid G hk (.inl a)).symm, (lift_large_side_eq_hybrid G hk (.inr j)).symm]] at hx hx'
      have e : w.liftBasisVariable 1 (largeSideSample G k (.inr j)) = G.has_nontrivial_field_element (k + 1) := by
        refine (lift_large_side_eq_hybrid G hk (.inr j)).trans ?_
        simp only [signedRelRank, Sum.elim_inr, hj0, add_zero, largeHybrid]
        rw [if_neg (by omega)]
      rw [dist_comm]
      exact stepBound (largeSideModulus G k) (largeSideSample G k) (uniform_large_side_sample G hk) (large_side_inl_factors_through_low G hk)
        (large_side_inr_factors_through_high G hk) (fun γ ↦ ⟨scale_lower_bound_le_large_side_modulus hF hk γ, dim_mul_log_large_side_le_T hF hk γ⟩)
        (fun P hP ↦ exists_large_side_digit_reduction hF hk hP) (first_large_side_mul_pow_le_input hF hk j hj0) (dim_mul_log_input_modulus_le_T hF k)
        0 ((G.s : ℕ) : 𝓞 L) (by simp) (by
          rw [show σ • ((G.s : ℕ) : 𝓞 L) = (G.s : ℕ) from map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) G.s, map_natCast,
            CharP.cast_eq_zero_iff (primeFieldAlgClosure p₀.1.P) (p₀.1.P : ℕ), hF.place_prime_eq_tower_prime]
          exact dvd_pow_self _ (by have := G.one_le_tower_exponent; omega))
        (log_one_add_house_zero_le_T hF) (log_one_add_house_stride_le_T hF hk)
        (w.liftBasisVariable 1 (G.X k)) (G.has_nontrivial_field_element k) hX
        (by rw [← G.lift_reduce_large_eq hk.le]; exact (G.uniform_large_coords hk.le).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)))
        (by rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by simp)]; linarith [sc.mismatch_tolerance_pos])
        (by rw [e]; exact (G.prob_large_step_failure_le hk).trans (dim_div_u_le_tau_quarter hF)) x x' hx hx'
    · rw [show ∀ v, G.familyAtCut k (G.smallHybrid c' k) v = fun α ↦ α.elim v fun γ ↦ w.liftBasisVariable 1 (smallSideSample G c' k γ) from fun v ↦ funext fun α ↦ by
        rcases α with _ | a | j
        exacts [rfl, (lift_small_side_eq_hybrid G hc' hk (.inl a)).symm, (lift_small_side_eq_hybrid G hc' hk (.inr j)).symm]] at hx hx'
      have e : w.liftBasisVariable 1 (smallSideSample G c' k (.inr j)) = G.smallHybrid c' k (k + 1) := by
        refine (lift_small_side_eq_hybrid G hc' hk (.inr j)).trans ?_
        simp only [signedRelRank, Sum.elim_inr, hj0, add_zero]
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
        (by rw [← G.lift_reduce_small_eq hc' hk]; exact (G.uniform_small_coords hc' hk).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1)))
        (by rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by simp)]; linarith [sc.mismatch_tolerance_pos])
        (by
          rw [e]
          refine le_trans (DigitProbability.uniform_event_prob_mono fun o h ↦ ?_) ((G.prob_small_step_failure_le hc' hk).trans (one_div_u_le_tau_quarter hF))
          by_cases h1 : k + 1 < G.n
          · simp only [smallHybrid, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega), if_pos h1] at h
            exact h
          · simp only [smallHybrid, if_neg (show ¬ k + 1 < k by omega), if_pos (show k + 1 = G.n by omega), if_neg h1] at h
            rw [show G.small (G.scaledRTop c') (k + 1) o = (c' : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (G.R o) by
              simp only [small, show G.n - (k + 1) = 0 by omega, smallResidueRec, scaledRTop]]
            intro h'
            apply h
            rw [h']
            ring) x x' hx hx'
  refine ⟨fun largeLiftFamily ↦
    place_dist_le_of_tower_step_bounds w G C hF ν G.has_nontrivial_field_element G.M inputLiftFamily largeLiftFamily
      (fun j hj ↦ G.uniform_large_coords hj.le) (fun j hj ↦ G.lift_reduce_large_eq hj.le)
      (fun k hk ↦ (hc k hk).1), fun γ hγ ↦ ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hCardNatPos | hnpos
  · simp [inputEvaluation, hCardNatPos, finsetBoxFold, digit_smul_zero]
  obtain ⟨γ₀, hActionToZeroTop, -, -, -, hShiftRFailureLe⟩ := G.exists_action_realizing_small_residues
  have hPlaceActionEq : ∀ (h : DigitRenamingGroup) (y : w.W.M.F), ν (h • y) = (w.localSubspaceAction p₀).actSpacePt h (ν y) := by
    intro h y
    dsimp only [ν]
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, ← FilteredSubspaceSystem.filtration_action_nnreal_smul]
    exact w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p₀ h (g.β.toNNReal • y)
  let x₀ := G.inputEvaluation w _ inputLiftFamily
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
    have key := place_dist_le_of_tower_step_bounds w G C hF ν v G.inputModulus inputLiftFamily inputLiftFamily
      (fun j hj ↦ by rw [statusFlagWeight j hj]; exact G.uniform_small_coords hc' hj)
      (fun j hj ↦ by rw [statusFlagWeight j hj]; exact G.lift_reduce_small_eq hc' hj)
      (fun k hk x x' h1 h2 ↦ (hc k hk).2 c' hc' x x' h1
        (by rw [statusFlagWeight k hk] at h2; exact h2))
    rwa [finset_box_fold_congr_on fun levelTwist hTagWidthCapacity ↦ by
      rw [statusFlagWeight levelTwist.1 (hmem levelTwist hTagWidthCapacity)]] at key
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hRef : dist (ν P₁) (ν (smallEval 1)) ≤ g.β * (20 * sc.e) := by
    refine ((w.toPlaceEmbedding p₀).centered_lift_metric_and_slope _ _).1.trans ((ValuedFiltration.centered_dist_le_dist (w.toPlaceEmbedding p₀).total_valuation_eq_one _ _).trans ?_)
    rw [dist_scale_cone_points, Real.coe_toNNReal _ g.base_scale_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ g.base_scale_pos.le
    have hω := hF.scale_capacity_bound.2.2.1.2.1
    have hScaledRTopOne : G.scaledRTop 1 = w.liftBasisVariable 1 G.R := by
      funext o
      show ((1 : ℤ) : 𝓞 L) * _ = _
      rw [Int.cast_one, one_mul]
    have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
    refine GaloisShuktaAnalysis.ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w
      (digit_reduction_tower_box_sum w G C hF hnpos G.inputModulus inputLiftFamily (fun k ↦ renameDigits γ₀ (renameDigits γ (G.X k)))
        (fun k hk ↦ ((G.uniform_input_marginal hk).renameDigits γ).renameDigits γ₀) (fun α ↦ w.liftBasisVariable 1 (renameDigits γ₀ (renameDigits γ (G.X α)))) fun α ↦ rfl)
      (digit_reduction_tower_box_sum w G C hF hnpos G.inputModulus inputLiftFamily (fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.inputModulus k) (G.small (G.scaledRTop 1) k o))
        (fun k hk ↦ G.uniform_small_coords (Or.inr rfl) hk) (fun α ↦ G.small (G.scaledRTop 1) α) fun α ↦ (G.lift_reduce_small_eq (Or.inr rfl) α.2).symm)
      hω ((le_self_pow₀ (hd.trans w.card_basis_index_le_field_constant) (by norm_num)).trans hF.scale_capacity_bound.2.2.2) (fun α ↦ ?_) (fun P hP ↦ ?_)
    · beta_reduce
      rw [hγ α α.2, hScaledRTopOne]
      refine (hShiftRFailureLe α α.2).trans ?_
      rw [div_le_iff₀ hu]
      nlinarith [(div_le_iff₀ hu).1 hF.tower_carry_error_le_tau, Nat.cast_nonneg (α := ℝ) G.n]
    · have hQR : (0 : ℝ) < (G.rModulus : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.rModulus)
      have hR := TowerCoordinateSplit.OmittedLevelReductions.coe_r_modulus_le_base G
      have hh := hF.prime_power_error_le_tau_eighth P hP
      have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) ≤ sc.τ / 32 := by
        rw [show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) =
            4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ)) by ring] at hh
        have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.rModulus : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) G.n]
      have hCU : IsLocallyUniform fun o (α : Fin G.n) ↦ G.X α o := (G.unitIntervalMeasure.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.fst _ _) Prod.fst_surjective) :)
      obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions (hω hP) sc.n (q := fun α : Fin G.n ↦ G.inputModulus α) G.B₀
        (by exact_mod_cast (show ((P : ℕ) : ℝ) ^ sc.n ≤ (G.rModulus : ℝ) by nlinarith [(div_le_iff₀ hQR).1 hX, pow_nonneg (Nat.cast_nonneg (α := ℝ) (P : ℕ)) sc.n, LargeTowerDigitReductions.AuxiliaryConstraintCoordinates.scale_tau_le_one sc]).trans hR)
        (fun α ↦ Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _))
        (fun α ↦ renameDigits γ₀ (renameDigits γ (G.X α)))
        ((hCU.renameDigits γ).renameDigits γ₀)
      refine ⟨E, hE.1, fun α τ' ↦ (hE.2 α τ').trans ?_⟩
      push_cast
      exact (div_le_div_of_nonneg_left (by positivity) hQR hR).trans (by linarith [sc.mismatch_tolerance_pos])
  refine iso.trans_le ?_
  have := dist_triangle4 (ν P₁) (ν (smallEval 1)) (ν x₀) (ν (smallEval 0))
  rw [dist_comm (ν x₀)] at this
  have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by
    nlinarith [mul_nonneg sc.entropy_drop_pos.le g.base_scale_pos.le, (Nat.one_le_cast (α := ℝ)).2 hnpos]
  linarith [hScaledPairingBound 1 (Or.inr rfl), hScaledPairingBound 0 (Or.inl rfl), show 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T by ring]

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
  let fiber i := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)
  have hFiber {ι : Type} (s : Finset ι) (e : ι → ν × (L ≃ₐ[ℚ] L))
      (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) :
      (finsetBoxFold s (fiber ∘ e)) = _ :=
    (FiniteDigitModels.finset_box_fold_congr_on fun i hi ↦ by simp only [Function.comp_apply, fiber, clip, ite_eq_left (show ∃ j ∈ s, e j = e i from ⟨i, hi, rfl⟩)]).trans
      (w.special_fiber_box_sum_eq_full P sc.n (clip s e) (hclip s e) E hE.1 s e he fun α hα ↦
        ite_eq_right (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  set T₁ := finsetBoxFold s₁ (fiber ∘ e₁)
  set T₂ := finsetBoxFold s₂ (fiber ∘ e₂)
  have hd₁ : dist (w.reducedSubspaceHom P x₁) T₁ ≤ _ :=
    (dist_triangle _ _ _).trans (add_le_add hp₁ ((dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi ↦
      hn₁ i hi _ (CombinedDigitReductions.residue_family_coordinate w hE (e₁ i) (Z₁ i) (hV₁ i hi))).trans_eq (nsmul_eq_mul _ _))))
  have hd₂ : dist (w.reducedSubspaceHom P x₂) T₂ ≤ _ :=
    (dist_triangle _ _ _).trans (add_le_add hp₂ ((dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj ↦
      hn₂ j hj _ (CombinedDigitReductions.residue_family_coordinate w hE (e₂ j) (Z₂ j) (hV₂ j hj))).trans_eq (nsmul_eq_mul _ _))))
  have hfin : (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [show T₁ = _ from hFiber s₁ e₁ he₁, show T₂ = _ from hFiber s₂ e₂ he₂]
    by_cases h7 : 7 ≤ (P : ℕ)
    · rw [hsplit]; exact ShuktaAnalyticData.assemble_digit_box_add w.toRationalShuktaData P h7 (hclip s₁ e₁) (hclip s₂ e₂) hE.1
    · have hz : ∀ b : _ → _, (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (b i) (E i)) = 0 := fun b ↦
        FiniteDigitModels.filtration_convolution_eq_zero fun i _ ↦ by simp [ShuktaAnalyticData.specialFiberDigitFiltration, h7]
      rw [hz, hz, hz, box_zero_right]
  exact (congrArg (dist _) hfin).trans_le ((dist_triangle _ _ _).trans ((add_le_add (by rw [hConvolutionClosed, FiniteDigitModels.finset_box_fold_split_two] at hp; push_cast at hp; exact hp : _ ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6) (dist_box_le_sum_dist (w.reducedSubspaceHom P x₁) (w.reducedSubspaceHom P x₂) T₁ _)).trans (by linarith [mul_le_mul_of_nonneg_right hcs he₀.le])))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DisjointLiftBlocks
namespace ShuktaAnalysis.Field.PrimePowerResidueTower.LargeTowerDigitReductions
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis ShuktaAnalysis.Field.PrimePowerResidueTower

namespace AuxiliaryConstraintCoordinates

theorem uniform_congr_fintype {Γ : Type} {i₁ i₂ : Fintype Γ} {E} (h : @IsLocallyUniform Γ i₁ E) : @IsLocallyUniform Γ i₂ E :=
  Subsingleton.elim i₁ i₂ ▸ h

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
    Function.Surjective (prependResidueHom n hCardNatPos T A s) := fun y ↦
  ⟨Sum.elim (fun q ↦ if h : (q.1 : ℕ) + 1 < n then y (⟨q.1 + 1, h⟩, q.2) else 0)
    (fun τ ↦ y (⟨0, hCardNatPos⟩, τ) - s * if h : 1 < n then y (⟨1, h⟩, τ) else 0), funext fun ⟨⟨k, hk⟩, τ⟩ ↦ by
    cases k <;> simp [prependResidueHom, hk]⟩

/-- The errors from the initial reduction, large hybrid approximation and first recursive step sum to at most one quarter of tau. -/
theorem combined_large_error_le_tau_quarter {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (hCombinedCardBound : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  rw [mul_assoc, mul_div_assoc] at h1
  rw [mul_div_assoc] at h2
  have hX : 0 ≤ d * m / Q := by positivity
  have hY : 0 ≤ d / u := by positivity
  have : d * (2 * N * m / B + N / u) = 2 * N * (d * m / B) + N * (d / u) := by ring
  linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ d * m) hQ (hCombinedCardBound.trans hBN), mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity : 0 ≤ d * m) hQ hCombinedCardBound) (by linarith : (0:ℝ) ≤ N), mul_nonneg (sub_nonneg.2 hN) hX, mul_nonneg (sub_nonneg.2 hN) hY]

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c} (G : PrimePowerResidueTower b c)

/-- The first tower input is uniform and independent of the local tuple of remaining inputs and Z. -/
theorem uniform_zero_input_indep_local_tail hCardNatPos :
    IsLocallyUniform (G.X 0) ∧ Indep (G.X 0) (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) ∧
      Loc (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) := by
  classical
  obtain ⟨hX, -, hI⟩ := (locally_uniform_pair_iff (E := G.X 0) (E' := fun ω ↦
    ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N ↦ (G.rCopies j ω, G.zCopies j ω))))).1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv G.unitIntervalMeasure ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, hCardNatPos⟩ : Fin G.n)
      (fun k : Fin G.n ↦ modularBasisCoordinates D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
      (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  exact ⟨hX, hI.mono (fun _ _ h ↦ h) fun ω ω' h ↦ Prod.ext (congrArg Prod.fst h :) (congrArg (fun x ↦ x.2.1) h :),
    Loc.local_of_determined_by hI.2.1 fun ω ω' h ↦ Prod.ext (congrArg Prod.fst h :) (congrArg (fun x ↦ x.2.1) h :)⟩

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
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hh : 4 * ((G.n : ℝ) + 1) * Fintype.card w.D * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / G.rModulus ≤ sc.τ / 8 := by
    exact_mod_cast hF.prime_power_error_le_tau_eighth P hP
  have hN1 : (1 : ℝ) ≤ G.n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hMatrixOrIndexCompatibility : (P : ℕ) ^ sc.n ≤ G.rModulus := by
    have := AuxiliaryConstraintCoordinates.scale_tau_le_one sc
    exact_mod_cast (by nlinarith [(div_le_iff₀ hQ).1 hh, mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hN1 hd) (Nat.cast_nonneg (α := ℝ) ((P : ℕ) ^ sc.n))] : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ G.rModulus)
  have hRModulusLeBaseNat : G.rModulus ≤ G.B₀ := by exact_mod_cast hCombinedCardBound
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  · have hM := hRModulusLeBaseNat.trans (TowerCoordinateSplit.ResidueTowerBounds.base_le_level_modulus G 0)
    obtain ⟨E, h1, h2⟩ := w.exists_uniform_galois_digit_reductions hP' sc.n (q := fun _ : Fin G.n ↦ G.M 0) (G.M 0) (hMatrixOrIndexCompatibility.trans hM)
      (fun _ ↦ le_rfl) (fun _ o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o))
      ((G.uniform_large_coords (Nat.zero_le G.n)).comp (equal_fiber_sizes_of_surjective_add_hom (Pi.constAddMonoidHom (Fin G.n) _) fun y ↦ ⟨y ⟨0, hCardNatPos⟩, funext fun k ↦ congrArg y (Fin.ext (by have := k.2; simp only; omega))⟩))
    refine ⟨E, h1, fun ⟨k, hk⟩ τ' ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    rw [mul_assoc, mul_div_assoc] at hh
    have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Fintype.card w.D * (((P : ℕ) ^ sc.n : ℕ) : ℝ)) hQ (by exact_mod_cast hM : (G.rModulus : ℝ) ≤ (G.M 0 : ℕ))
    have : (0 : ℝ) ≤ Fintype.card w.D * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / G.rModulus := by positivity
    exact (congrArg (fun f : DigitSampleSpace → 𝓞 L ↦ uniformEventProb fun o ↦ E (⟨0, hk⟩, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • f o)) (G.lift_reduce_large_eq (Nat.zero_le G.n))).symm.le.trans
      ((h2 _ τ').trans (by linarith [mul_nonneg (sub_nonneg.2 hN1) this]))
  · obtain ⟨ρ, hReductionEqRho⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ∀ x, w.readIndexedCoordinate P sc.n x = ρ x :=
      ⟨_, fun x ↦ by simp only [ShuktaAnalyticData.readIndexedCoordinate, dif_pos hP']; rfl⟩
    obtain ⟨E₀, hAuxiliaryUniform, hpr⟩ := G.exists_uniform_large_hybrid_approx (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    obtain ⟨hX, hXZ, integerNodeProjectiveConv⟩ := AuxiliaryConstraintCoordinates.uniform_zero_input_indep_local_tail G hCardNatPos
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), IsDeterminedBy (fun ω ↦ galoisResidueHom ρ β.2 (G.has_nontrivial_field_element ((β.1 : ℕ) + 1) ω))
        (fun ω ↦ ((fun j : {j : Fin G.n // j ≠ ⟨0, hCardNatPos⟩} ↦ G.X j ω), G.Z ω)) := fun β ω ω' h ↦
      congrArg (galoisResidueHom ρ β.2) (G.large_factors_through_tail_Z (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega) ω ω'
        (Prod.ext (funext fun j ↦ congrFun (congrArg Prod.fst h) ⟨j.1, fun he ↦ absurd j.2 (by simp [he])⟩) (congrArg Prod.snd h :)))
    obtain ⟨E', hFreshResidueUniform, hLeftMismatchLe, hRightMismatchLe⟩ := exists_extended_uniform_mod_approx integerNodeProjectiveConv
      (hMatrixOrIndexCompatibility.trans (hRModulusLeBaseNat.trans (TowerCoordinateSplit.ResidueTowerBounds.base_le_input_modulus G 0))) (w.binaryFormBasisPolynomial 1) (galoisResidueHom ρ)
      (bijective_galois_residue_coordinates (w.coordinate_prime_discriminant_coprime P hP') ρ (w.binaryFormBasisPolynomial 1)) hX hXZ ht
      (E := fun β o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) (galoisResidueHom ρ) (E₀ o β.1.succ) β.2)
      (by convert joint_uniform_galois_residues (w.coordinate_prime_discriminant_coprime P hP') ρ (w.binaryFormBasisPolynomial 1) (hAuxiliaryUniform.of_reindexing (Fin.succ_injective G.n)))
    have hTailDigitMismatch : ∀ β, uniformEventProb (fun o ↦ E' (Sum.inl β) o ≠ galoisResidueHom ρ β.2 (G.has_nontrivial_field_element ((β.1 : ℕ) + 1) o)) ≤ _ := fun β ↦
      (hLeftMismatchLe β).trans ((DigitProbability.uniform_event_prob_mono fun o ho ↦
        ⟨β.1.succ, by simp, fun heq ↦ ho (by rw [heq, eval_reduced_basis_coords]; simp [largeHybrid])⟩).trans hpr)
    have htop := AuxiliaryConstraintCoordinates.combined_large_error_le_tau_quarter (by positivity) (by norm_cast; omega) (by positivity) hQ hu hCombinedCardBound
      (by exact_mod_cast TowerCoordinateSplit.ResidueTowerBounds.base_le_input_modulus G 0 : (G.B₀ : ℝ) ≤ ((G.inputModulus 0 : ℕ) : ℝ)) hh hF.tower_carry_error_le_tau
    refine ⟨fun p o ↦ AuxiliaryConstraintCoordinates.prependResidueHom G.n hCardNatPos (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i ↦ E' i o) p, AuxiliaryConstraintCoordinates.uniform_congr_fintype (hFreshResidueUniform.comp (equal_fiber_sizes_of_surjective_add_hom _
        (AuxiliaryConstraintCoordinates.prepend_residue_hom_surjective G.n hCardNatPos _ _ _))), fun α τ' ↦ ?_⟩
    by_cases h0 : (α : ℕ) = 0
    · obtain rfl : α = ⟨0, hCardNatPos⟩ := Fin.ext h0
      refine le_trans (DigitProbability.uniform_event_prob_mono fun o ho ↦ ?_)
        ((DigitFiltrationStabilizerProjection.event_prob_or_le_add
          (le_trans (DigitProbability.uniform_event_prob_mono fun o h ↦ ⟨τ', h⟩) hRightMismatchLe)
          (DigitFiltrationStabilizerProjection.event_prob_or_le_add (hTailDigitMismatch (⟨0, hCardNatPos⟩, τ')) (G.prob_large_step_failure_le hCardNatPos))).trans htop)
      by_contra! hno
      obtain ⟨h1, h2, h3⟩ := hno
      apply ho
      dsimp only
      rw [AuxiliaryConstraintCoordinates.prepend_residue_hom_apply_zero, h1, h2, hReductionEqRho, h3, ← galois_residue_hom_apply]
      simp only [map_add, map_mul, map_natCast]
    · refine ((hTailDigitMismatch (⟨(α : ℕ) - 1, (Nat.sub_le _ _).trans_lt α.2⟩, τ')).trans ?_).trans' (DigitProbability.uniform_event_prob_mono fun o ho hSideCondition ↦ ho ?_)
      · linarith [(by positivity : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / ((G.inputModulus 0 : ℕ) : ℝ)), (by positivity : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u)]
      · dsimp only
        rw [AuxiliaryConstraintCoordinates.prepend_residue_hom_apply_ne_zero hCardNatPos _ _ α τ' h0, hSideCondition, hReductionEqRho, galois_residue_hom_apply]
        simp only [show (α : ℕ) - 1 + 1 = α by omega]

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
  let indepCoords : ∀ k, DigitSampleSpace → modularBasisCoordinates w.D (G.M k) := fun k o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M k) (G.has_nontrivial_field_element k o)
  let a := fun i : Fin G.n × (L ≃ₐ[ℚ] L) ↦ (C.S (G.n - i.1) i.2).prefixAggregate
  let V := fun α : Fin G.n ↦ G.has_nontrivial_field_element α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun levelTwist ↦ (if h : levelTwist.1 < G.n then ⟨levelTwist.1, h⟩ else ⟨0, hCardNatPos⟩, levelTwist.2)
  have he : ∀ k (hk : k < G.n) τ', e (k, τ') = (⟨k, hk⟩, τ') := fun k hk τ' ↦ by simp only [e, dif_pos hk]
  let J := fun i : ℕ × (L ≃ₐ[ℚ] L) ↦ largeLiftFamily (G.n - ((e i).1 : ℕ)) i.1 i.2
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.mul_pos G.n.succ_pos w.card_basis_index_pos
  let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
  have hT : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := fun i hi ↦ by simpa [s₂] using hi
  let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' ↦ (⟨0, hCardNatPos⟩, τ')
  refine GaloisShuktaAnalysis.ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers w (V' := V)
    (digit_reduction_tower_box_sum w G C hF hCardNatPos G.M largeLiftFamily indepCoords
      (fun k hk ↦ G.uniform_large_coords hk.le) V (fun k ↦ (G.lift_reduce_large_eq k.2.le).symm)) ?_ hω
    ((le_self_pow₀ ((show (1 : ℝ) ≤ Fintype.card w.D by exact_mod_cast w.one_le_card_basis_index).trans w.card_basis_index_le_field_constant) (by norm_num)).trans hF.scale_capacity_bound.2.2.2)
    (fun α ↦ ?_) (LargeTowerDigitReductions.exists_large_tower_digit_reductions w G hF hCardNatPos)
  · rw [← show (finsetBoxFold s₂ fun i ↦ (J i).Y (indepCoords i.1)) = G.largeTailEvaluation w (fun r τ' ↦ (C.S r τ').prefixAggregate) largeLiftFamily from
      finset_box_fold_congr_on fun ⟨k, τ'⟩ hi ↦ by
        show (largeLiftFamily (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (indepCoords k) = _
        rw [he k (hT _ hi).1 τ']]
    exact DisjointLiftBlocks.digit_reduction_of_two_disjoint_blocks w (sc := sc) (q₁ := fun _ ↦ G.M 0)
      (q₂ := fun i ↦ G.M i.1) Finset.univ s₂
      (by
        rw [Finset.card_univ, Finset.card_product, Finset.card_univ, card_galois_eq_card_basis w]
        nlinarith [Nat.mul_le_mul_right (Fintype.card w.D) ((Finset.card_le_card (Finset.sdiff_subset (s := Finset.range G.n) (t := {0}))).trans (Finset.card_range G.n).le)])
      hN1 e₁ e (fun i _ j _ h ↦ congrArg Prod.snd h)
      (by
        rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
        rw [he k (hT _ hi).1, he l (hT _ hj).1] at hij
        cases hij
        rfl)
      (by
        rintro τ' _ ⟨k, τ''⟩ hj hij
        rw [he k (hT _ hj).1] at hij
        exact (hT _ hj).2 (congrArg (fun x ↦ (x.1 : ℕ)) hij).symm)
      a
      (by
        rintro ⟨k, τ'⟩ h₁ h₂
        by_cases hk : (k : ℕ) = 0
        · exact (h₁ τ' (Finset.mem_univ _) (Prod.ext (Fin.ext hk.symm) rfl)).elim
        · exact (h₂ (k, τ') (by simp [s₂, hk]) (he k k.2 τ')).elim)
      (fun α ↦ C.bounded_decreasing_prefix_profile _ _) (largeLiftFamily G.n 0) J hω
      (le_trans (Finset.sum_nonneg fun P _ ↦ sc.ω.nonneg P) ((largeLiftFamily (G.n - 0) 0 1).names (indepCoords 0) (G.uniform_large_coords (Nat.zero_le _))))
      (fun _ ↦ indepCoords 0) (fun _ _ ↦ G.uniform_large_coords (Nat.zero_le _)) (fun i ↦ indepCoords i.1)
      (fun i hi ↦ G.uniform_large_coords (hT i hi).1.le) V (fun _ _ ↦ (G.lift_reduce_large_eq (Nat.zero_le _)).symm)
      (by
        rintro ⟨k, τ'⟩ hi
        rw [he k (hT _ hi).1]
        exact (G.lift_reduce_large_eq (hT _ hi).1.le).symm)
      hF.lift_error_pos (by push_cast; linarith [hF.share]) (by push_cast; linarith [hF.two_stage_error_le_scale]) hF.one_le_lift_capacity hF.log_lift_ratio_le_T
      (by push_cast; linarith [hF.card_le, Real.add_one_le_exp sc.T, (show (1 : ℝ) ≤ Fintype.card w.D by exact_mod_cast w.one_le_card_basis_index)])
      (by push_cast; linarith [hF.two_stage_capacity_le_scale])
  · have : uniformEventProb (fun o ↦ V α o ≠ V α o) = 0 := DigitProbability.eventProb_eq_zero_of_forall_not fun o h ↦ h rfl
    linarith [sc.mismatch_tolerance_pos]

end ShuktaAnalysis.Field.PrimePowerResidueTower
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_sub_shift_errors_le_local_b (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {Γ} [Fintype Γ] [Nonempty Γ] {V Y' : DigitSampleSpace → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : DigitRenamingGroup) (pB hRestrictedDifferenceOrVector J₀ : w.W.M.F) (β : ℝ≥0) {T τ comparisonDistanceBound shiftDistanceBound K : ℝ}
    (hτ : uniformEventProb (fun o ↦ renameDigits γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (shift_scale_tendsto_atTop : conePairing (kernelPartitionFiltration w.W V) J₀ - K ≤ conePairing (kernelPartitionFiltration w.W V) pB)
    (hStrictThresholdCondition : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • pB)) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ≤ comparisonDistanceBound)
    (hshift : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • (γ • hRestrictedDifferenceOrVector))) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ≤ shiftDistanceBound) :
    (β : ℝ) * conePairing (kernelPartitionFiltration w.W V) J₀ - (β * K + √T * (comparisonDistanceBound + shiftDistanceBound) + 2 * fanoBound τ T * (β * radialNorm hRestrictedDifferenceOrVector)) ≤
      (w.toPlaceEmbedding p).b (kernelPartitionFiltration w.W Y') ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) := by
  have hm := RankedSubspaceSystem.total_valuation_eq_total_mass.trans w.W.mass
  have hIntegratedFormula : ∀ {Z : DigitSampleSpace → Γ}, Loc Z → (kernelPartitionFiltration w.W Z).slopeMoment = 0 := fun h ↦ (w.W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local h)).1
  have hNormPreservation : ∀ {Z : DigitSampleSpace → Γ}, Loc Z → radialNorm (kernelPartitionFiltration w.W Z).centerBySlopeMoment ≤ √T := by
    intro Z h
    have h1 : radialNorm (kernelPartitionFiltration w.W Z).centerBySlopeMoment ^ 2 = H Z := by rw [ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm, hIntegratedFormula h, norm_sq_partitionFiltration h]; ring
    have h2 := IntegerPrimePowerResidueTower.entropy_le_log_two_add_log_card h
    rw [← Real.sqrt_sq (radial_norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 := ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • pB) 0).2.1
  have hv2 := ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • hRestrictedDifferenceOrVector) 0).2.1
  have hv3 := ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (β • (γ • hRestrictedDifferenceOrVector)) 0).2.1
  have s2 := ((w.toPlaceEmbedding p).centered_lift_pairing_and_dist_bounds (kernelPartitionFiltration w.W V) (β • pB)).1
  rw [ValuedFiltration.centered_innerProd_eq_sub_means hm, hIntegratedFormula hV, zero_mul, sub_zero] at s2
  have e2 : w.W.actOnFiltration γ (kernelPartitionFiltration w.W V) = kernelPartitionFiltration w.W (renameDigits γ V) := by rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact smul_partitionFiltration γ hV
  have e3 := w.toNumberFieldLocalShuktaData.ultralimit_pairing_equivariant p γ (kernelPartitionFiltration w.W V) ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector))
  rw [e2, ← w.toNumberFieldLocalShuktaData.ultralimit_projection_equivariant p γ, w.W.filtration_action_nnreal_smul, ← FilteredSubspaceSystem.smul_eq_act_on_filtration] at e3
  have h1 := IntegerPrimePowerResidueTower.abs_sub_b_le_norm_mul_dist (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W V) hv1 hv2
  have h2 := IntegerPrimePowerResidueTower.abs_sub_b_le_norm_mul_dist (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W (renameDigits γ V)) hv3 hv2
  have h3 := IntegerPrimePowerResidueTower.abs_sub_b_le_dist_mul_dist_origin (w.toPlaceEmbedding p) (kernelPartitionFiltration w.W (renameDigits γ V)) (kernelPartitionFiltration w.W Y') hv2
  have ho : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (β • hRestrictedDifferenceOrVector)) ShiftedLatticeFiltration.o ≤ β * radialNorm hRestrictedDifferenceOrVector := by
    rw [(w.toPlaceEmbedding p).dist_centered_lift_origin, ValuedFiltration.centered_filtration_smul, radial_norm_smul]
    exact mul_le_mul_of_nonneg_left (ValuedFiltration.centered_norm_le_norm hm _) β.2
  have hf : 0 ≤ 2 * fanoBound τ T := by unfold fanoBound; positivity
  linarith [mul_le_mul_of_nonneg_left shift_scale_tendsto_atTop β.coe_nonneg, cone_pairing_smul_right β (kernelPartitionFiltration w.W V) pB, (abs_sub_le_iff.1 h1).1, (abs_sub_le_iff.1 h2).1, (abs_sub_le_iff.1 h3).1, mul_le_mul (le_trans (ValuedFiltration.centered_dist_le_dist hm _ _) (dist_partitionFiltration2_le_two_fano w.W (hV.renameDigits γ) hY hτ hτ2 (by linarith [Real.log_nonneg one_le_two]))) ho dist_nonneg hf, mul_le_mul (hNormPreservation hV) hStrictThresholdCondition dist_nonneg (Real.sqrt_nonneg _),
    mul_le_mul (hNormPreservation (hV.renameDigits γ)) hshift dist_nonneg (Real.sqrt_nonneg _), le_trans dist_nonneg hStrictThresholdCondition]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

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
    have hInductionEstimate := ih hl'.2
    rw [← ht] at hInductionEstimate
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    exact (add_le_add le_rfl hInductionEstimate).trans hb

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
    rw [← Real.sqrt_sq (radial_norm_nonneg _), norm_sq_partitionFiltration (W := w.W) hY.1, hGridDegreeBoundLeG]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard (by positivity))
  have hbv := (le_abs_self _).trans ((w.toPlaceEmbedding p).abs_busemann_le_norm_mul_dist (kernelPartitionFiltration w.W (fun ω j ↦ Y j ω)) n)
  rw [center_eq_self_of_slope_moment_zero h0] at hbv
  have hθs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) ↦ hθ j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hθs
  have data_const_le_T := le_trans (by positivity) w.card_basis_index_le_field_constant
  have : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact hθs.trans (hlist.trans (hbv.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hnb.trans (le_add_of_nonneg_right (by positivity))) dist_nonneg) (by positivity))))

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
  rintro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ hBasisEmbeddingOrPos hCardNatPos hNormNonzeroOrSign inputLiftFamily largeLiftFamily hY N₀ _ hN₀ hDimLogNZeroLeT ⟨A, hA0, hA1, hA2⟩ κ hκ hOutsideOrCardBound hpos
  have hFc := hF.antitone_in_capacity_exponent (Nat.le_max_left _ _)
  have hJ := (hF.antitone_in_capacity_exponent (le_max_right c 4)).tower_factor_lower_bound
  have hT := sc.hundred_le_scale
  have hT0 : (0 : ℝ) < sc.T := by linarith
  have hT1 : (1 : ℝ) ≤ sc.T := by linarith
  have hT'1 := sc'.hundred_le_scale
  have hu0 := lt_of_lt_of_le (by positivity) hJ
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have hβ0 := le_trans (by positivity) hβ
  have hβ' := Real.coe_toNNReal _ hβ0
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast w.one_le_card_basis_index
  have hGd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by rw [hd, card_galois_eq_card_basis w]
  have hc : w.fieldConstant ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact hF.scale_capacity_bound.2.2.2
  have hnT : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have h40 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hu0]
    have : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith [sc'.hundred_le_scale]
    linarith [mul_le_mul_of_nonneg_left hJ (inv_nonneg.2 (pow_nonneg hT0.le 40))]
  have hCM : (G.N : ℝ) * w.fieldConstant ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hA2
  obtain ⟨gc, residueCopies, hLevelRepresentationFormula, hScaledWindowGeOne, hBlockProfilesMutuallyCompatible⟩ := G.exists_fresh_disjoint_copy_sequence hN₀ hA0 hA1
  set copyMismatch : ℝ := (G.n : ℝ) / G.u + G.N * w.fieldConstant ^ 2 * A * N₀ / G.M 0
  have hx0 : 0 ≤ copyMismatch := by positivity
  have hx2 : copyMismatch ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have hu : copyMismatch ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ hT1 (by norm_num)))
    have : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
      rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hB := (hDist w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hFc inputLiftFamily).1 largeLiftFamily
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    nlinarith [pow_le_pow_right₀ hT1 (show 2 ≤ 20 by norm_num)]
  have hLogCard : Real.log (Fintype.card (modularBasisCoordinates w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hDimLogNZeroLeT
  have hX : radialNorm (G.inputEvaluation w _ inputLiftFamily) ≤ (G.n * d) * (2 * √sc.T) := by
    have h := (dist_finset_box_fold_le_sum (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) (fun x ↦ (inputLiftFamily (G.n - x.1) x.1 x.2).Y (G.X x.1)) fun _ ↦ 0).trans
      (Finset.sum_le_sum fun x hx ↦ hY _ _ _ _ (G.uniform_input_marginal (Finset.mem_range.1 (Finset.mem_product.1 hx).1)))
    rw [box_sum_const_zero, Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul] at h
    push_cast at h
    rw [hGd] at h
    exact h
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos hT0 a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ hT1 hab
  have hFano : fanoBound copyMismatch sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : copyMismatch ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans hx2 (key _ _ (by norm_num))
    have hTopTimeX : copyMismatch * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc copyMismatch * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right hx2 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := FanoErrorBounds.fano_bound_le_two_mul_of_pow_four hx0 hε.le hu hx hTopTimeX
    linarith
  have hLogShearHouseLe : 12 ≤ Real.log (G.u : ℝ) := by
    rw [Real.le_log_iff_exp_le hu0]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 12 := by gcongr
      _ ≤ 100 ^ 4 := by norm_num
      _ ≤ sc'.T ^ 4 := by gcongr
      _ ≤ G.u := hJ
  have hUPowTwiceHeightLeMZero : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [M, u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have h := Real.log_le_log (by positivity) hUPowTwiceHeightLeMZero
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have hn0 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hStepIndexBound : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ d), mul_nonneg (mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ d)) (by linarith : 0 ≤ 2 * Real.log (G.u : ℝ) - 24)]
  have hloc : Loc (G.has_nontrivial_field_element 0) := by
    rw [← G.lift_reduce_large_eq (Nat.zero_le G.n)]
    exact (G.uniform_large_coords (Nat.zero_le G.n)).1.comp (liftModularBasisVector (w.binaryFormBasisPolynomial 1))
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤ G.n * d := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, hGd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le) (by linarith)
  refine TowerPairingArithmetic.pairing_le_inv_two_T_of_aggregate hT hT' hN1 hN2 hβ hBasisEmbeddingOrPos hn0 (le_mul_of_one_le_right hn0 hd1) hStepIndexBound hκ
    (by linarith) (by unfold fanoBound; positivity) hFano (radial_norm_nonneg _) hX dist_nonneg (by rw [(w.toPlaceEmbedding p₀).dist_centered_lift_origin]; exact (ValuedFiltration.centered_norm_le_norm (w.toPlaceEmbedding p₀).total_valuation_eq_one _).trans (by rw [radial_norm_smul, hβ'])) le_rfl le_rfl (le_trans (by positivity) w.card_basis_index_le_field_constant) hc
    (mul_le_of_uniform_local_b_lower w p₀ _ ((w.toPlaceEmbedding p₀).centered_lift_metric_and_slope (g.β.toNNReal • G.inputEvaluation w _ inputLiftFamily) 0).2.1
      (fun j : Fin G.N ↦ residueCopies j) hScaledWindowGeOne hT0.le hLogCard hε (inv_le_one_of_one_le₀ (one_le_pow₀ hT1)) fun j ↦ ?_)
  have key := pairing_sub_shift_errors_le_local_b w p₀ (T := sc'.T) (K := G.n * d * κ) (comparisonDistanceBound := G.n * g.β / sc'.T + 20 * sc'.e * g.β)
    (shiftDistanceBound := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (V := fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀ (G.has_nontrivial_field_element 0 o)) (Y' := residueCopies j) (hloc.comp (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N₀)) (hScaledWindowGeOne.1.comp fun x ↦ x j) (gc j)
    (G.largeHeadEvaluation w _ largeLiftFamily ⊞₂ G.largeTailEvaluation w _ largeLiftFamily)
    (G.inputEvaluation w _ inputLiftFamily)
    (finsetBoxFold Finset.univ fun τ' ↦ (largeLiftFamily G.n 0 τ').Y fun o ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (G.M 0) (G.has_nontrivial_field_element 0 o))
    g.β.toNNReal (hBlockProfilesMutuallyCompatible j j.2) hu (by linarith [Real.log_two_lt_d9]) (by
      refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
      rw [sub_eq_add_neg]
      refine add_le_add le_rfl (le_trans (le_trans ?_ (Finset.card_nsmul_le_sum _ _ (-κ) ?_)) (pairing_finset_box_fold _ _ _))
      · rw [nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right hcard hκ]
      · intro x hx
        obtain ⟨h1, -⟩ := Finset.mem_product.1 hx
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h1
        exact hpos x.1 (Nat.pos_of_ne_zero (by simpa using h2)) (Finset.mem_range.1 h1) x.2) (by
      refine (dist_triangle _ _ _).trans (le_trans (add_le_add (((w.toPlaceEmbedding p₀).centered_lift_metric_and_slope _ _).1.trans
        (ValuedFiltration.centered_dist_le_dist (w.toPlaceEmbedding p₀).total_valuation_eq_one _ _)) hB) ?_)
      rw [dist_scale_cone_points, hβ', dist_comm]
      linarith [mul_le_mul_of_nonneg_left (dist_large_eval_head_box_tail_le w G C hF hCardNatPos largeLiftFamily) hβ0])
    ((hDist w sc' g p₀ τ₀ τ₁ (G.selectRCopy j j.2) C G₀ e₀ ε₀ (hFc.selectRCopy j j.2) inputLiftFamily).2 (gc j) fun k hk ↦ (hLevelRepresentationFormula j j.2).1 k hk)
  rw [hβ'] at key
  linarith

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
  have E σ := PrimePowerResidueTower.exists_uniformizer_house_le (w.uniform_field_degree_estimates.binary_form_basis_height_bound 1) p₀.1.P (𝔮 σ) (hprime σ) (hq σ)
  obtain ⟨a, ha, hSecondConstraint, hao, hFirstElementHouseLe⟩ := E τ₀
  obtain ⟨b, hb, hb2, hbo, hRemainingWitnessProperty⟩ := E τ₁
  refine ⟨fun k ↦ if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> assumption
  · intro k hk
    dsimp only [stepAutomorphism]
    split_ifs <;> first | omega | exact ha | exact hb
  · intro e he
    exact PrimePowerResidueTower.abs_norm_tower_span_le_prime_pow p₀.1.P e R (fun k ↦ if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, hSecondConstraint⟩
      (fun k hCastLower _ ↦ by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      hao (fun k hCastLower _ ↦ by rw [if_neg (by omega)]; exact hbo)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ResidueTowerConstruction
end
end
@[expose] public section

noncomputable section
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
end
end

section
@[expose] public section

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
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

/-- Shows that pairwise rebalancing preserves the bounded decreasing digit profile condition on all coordinates. -/
theorem rebalanced_profile_family_is_bounded (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, IsBoundedDecreasingDigitProfile n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) := by
  set t := Cone.uniformDigitTransfer k (A α) (A γ)
  have G m μ : A γ m μ + t m μ + t m μ ≤ A α m μ ∧ A α (m + 1) μ ≤ A γ m μ := by
    by_cases hμ : 1 < μ ∧ μ < p
    · refine ⟨?_, (hac m μ hμ).2⟩
      simp [t, Cone.uniformDigitTransfer]
      split_ifs with h
      · simp_all
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (zero_le_one.trans hμ.1.le)]
      linarith [((hd m μ hμ).resolve_left h).1, mul_div_assoc (2 : ℝ) μ k]
    · simp [t, Cone.uniformDigitTransfer, not_imp_comm.1 (hsupp _ _ μ) hμ]
  have M : ∀ m, Measurable (t m) := fun m =>
    Measurable.ite (measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)) measurable_const (by fun_prop)
  obtain ⟨B, hB⟩ := (hA α).2.1
  have bounded {f} (hf : ∀ m, Measurable (f m)) (h : ∀ m μ, A γ m μ ≤ f m μ ∧ f m μ ≤ A α m μ) :
      IsBoundedDecreasingDigitProfile n f :=
    ⟨hf, ⟨B, fun m μ => (h m μ).2.trans (hB m μ)⟩, fun m μ => ((h (m + 1) μ).2.trans (G m μ).2).trans (h m μ).1,
      fun m hm => funext fun μ => by simpa [(hA α).2.2.2 m hm] using (h m μ).2⟩
  intro β
  simp [Function.update_apply]
  split_ifs
  · exact bounded (fun m => ((hA γ).1 m).add (M m)) fun m μ => ⟨le_self_add, le_self_add.trans (G m μ).1⟩
  · exact bounded (fun m => ((hA α).1 m).sub (M m)) fun m μ =>
      ⟨le_tsub_of_add_le_right (le_self_add.trans (G m μ).1), tsub_le_self⟩
  exact hA β

/-- Bounds the scaled L2 distance after transferring mass between two interlaced digit profiles. -/
theorem rebalanced_profile_family_l2_le (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {T exclSet lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ exclSet)
    (hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (profile_gap_bounds : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.submoduleDimensionGap p n ((Function.update (Function.update A α (A α - Cone.uniformDigitTransfer k (A α) (A γ))) γ
        (A γ + Cone.uniformDigitTransfer k (A α) (A γ))) β) (A β)) ≤ 2 * exclSet * T := by
  set s := Cone.uniformDigitTransfer k (A α) (A γ)
  have hE : 0 < exclSet := by linarith
  have hs : ∀ m μ, (s m μ : ℝ) ≤ exclSet / k := by
    intro m μ
    simp only [s, Cone.uniformDigitTransfer]
    split_ifs with h
    · positivity
    have hμ := (profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))).1
    push_cast [Real.coe_toNNReal _ (hlo.le.trans hμ.1)]
    gcongr
    exact hμ.2.trans hhi
  have hg {c d : ℕ → ℝ → ℝ≥0} (h : ∀ m μ, |(c m μ : ℝ) - d m μ| ≤ s m μ) :
      Cone.submoduleDimensionGap p n c d ≤ (exclSet / k) ^ 2 * T :=
    (ProfileShiftEnergy.profile_dist_sq_le_of_pointwise_bound fun m μ => (h m μ).trans (hs m μ)).trans (by
      linear_combination (exclSet / k) ^ 2 * hn)
  rw [← le_div_iff₀' (by positivity), Real.sqrt_le_left (by positivity), Fintype.sum_eq_add α γ hαγ fun β h => by
    simp [h, Cone.submoduleDimensionGap, DigitFiltrationSynthesis.digitWeightDistSq],
    Function.update_self, Function.update_of_ne hαγ, Function.update_self]
  have h₁ := hg (c := A α - s) (d := A α) fun i μ => by
    simpa using Cone.FourierProfileStability.abs_nnreal_tsub_sub_le (A α i μ) 0 (A α i μ) (s i μ)
  have h₂ := hg (c := A γ + s) (d := A γ) fun i μ => by simp
  calc _ ≤ 2 * ((exclSet / k) ^ 2 * T) := by linarith
    _ = (exclSet / k) ^ 2 * (2 * T) := by ring
    _ ≤ (exclSet / k) ^ 2 * (2 * T) ^ 2 := by
      gcongr
      nlinarith [mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.mpr hT)]
    _ = _ := by ring

namespace ScaleParamBounds

/-- The interpolation error is bounded by beta squared times T to the thirtieth, and eight times the cardinality times the input error is at most one half. -/
theorem interpolation_and_entropy_error_bounds {T β tauCap : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (hTauCapNonneg : 0 ≤ tauCap) (tau_le_tau_cap : tauCap ≤ (T ^ 900)⁻¹) :
    globalProjectiveErrorTerm (β * T ^ 2) T tauCap (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * tauCap ≤ 1 / 2 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have p : ∀ n, 100 ≤ T * T ^ n := fun n => by nlinarith [one_le_pow₀ h1 (n := n)]
  have hb : 100 ≤ β := by linarith [p 999]
  have hx : 8 * card * tauCap * T ^ 899 ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ tauCap * T ^ 899),
      mul_le_mul_of_nonneg_right tau_le_tau_cap (pow_nonneg h0 900), inv_mul_cancel₀ (by positivity : T ^ 900 ≠ 0)]
  have hk2 := pow_le_pow_left₀ (by positivity) hk 2
  have hF : ∀ x, 0 ≤ x → x * T ^ 899 ≤ 8 → k ^ 2 * fanoBound x (3 * T ^ 2) ≤ 1 := by
    intro x hx0 hx
    have hs : √x * T ^ 300 ≤ 1 := by
      rw [← Real.sqrt_sq (pow_nonneg h0 300), ← Real.sqrt_mul hx0, Real.sqrt_le_one]
      nlinarith [p 298]
    refine (mul_le_mul_of_nonneg_right hk2 (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_sq (sq_nonneg (T ^ 61)), ← Real.sqrt_mul (by positivity), Real.sqrt_le_one]
    linarith [mul_le_mul_of_nonneg_left (BinEntropyHelpers.binEntropy_le_two_sqrt_add hx0 (by nlinarith [p 898])) (sq_nonneg ((T ^ 61) ^ 2)),
      mul_le_mul_of_nonneg_left (p 55) (by positivity : 0 ≤ √x * T ^ 244),
      mul_le_mul_of_nonneg_left (p 652) (by positivity : 0 ≤ x * T ^ 246),
      mul_le_mul_of_nonneg_left (p 654) (by positivity : 0 ≤ x * T ^ 244)]
  refine ⟨?_, by nlinarith [p 898]⟩
  have hc := mul_le_mul_of_nonneg_right hk2 (pow_nonneg h0 3)
  have hw : k ^ 2 * T ^ 3 * (T ^ 190)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 190)]
  have hS : 0 ≤ β ^ 2 * T ^ 8 := by positivity
  unfold globalProjectiveErrorTerm projectiveFanoErrorTerm
  linarith [mul_le_mul_of_nonneg_left (hF _ (by positivity) hx) hS, mul_le_mul_of_nonneg_left hw (sq_nonneg β),
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by norm_num : 125 ≤ 1000)).trans hβ) (by positivity : 0 ≤ β),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT 22) hS,
    mul_le_mul_of_nonneg_left (p 2) (by positivity : 0 ≤ β ^ 2 * T ^ 5),
    mul_le_mul_of_nonneg_left (p 7) (sq_nonneg β), pow_le_pow_left₀ (by norm_num) hb 2]

end ScaleParamBounds

open Classical in
theorem node_conv_eq_fourier_kernel {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    integerNodeProjectiveConv p c z u = realPlaceFourierKernel p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendFamilyToOnePoint x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hcast : ∀ n : ℤ, primePointEmbedding p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    aesop
  unfold integerNodeProjectiveConv realPlaceFourierKernel
  simp only [Finset.map_eq_image, Finset.image_image]
  apply projective_conv_congr_nodes
  simp only [Finset.mem_image]
  rintro _ ⟨i, -, rfl⟩
  split_ifs with h
  rw [show h.choose = i from hc ((algebraMap _ (PrimeFieldClosure p)).injective (by simpa using OnePoint.coe_injective h.choose_spec)), hz i, ← hcast (c i), Function.leftInverse_invFun (primePointEmbedding p).injective _]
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

open Classical Finset in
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
      radialNorm (realPlaceFourierKernel p (insert v N) (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) v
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
    simp only [CompletedFamilyFiltration.divisorDegree, sum_map, ProjectiveDigit.invFun_prime_field_point_apply, sum_insert statusFlagWeight, Function.update_self] at he ⊢
    have hip : ∑ α ∈ A, totalValuation p n (b α) ≤ conePairing (kernelPartitionFiltration W (commonRefinement L Z')) (assembleDigitBox S n (fun α : Subtype (¬Q ·) ↦ b α) fun ω α ↦ E α ω) := by
      have hl := hZ'.1.commonRefinement hZ'.2.1
      refine (sum_subtype_of_mem _ ?_).symm.trans_le ((sum_le_sum fun a ha ↦ ?_).trans ((sum_le_univ_sum_of_nonneg fun a ↦ ?_).trans (pairing_finset_box_fold _ univ _)))
      · rintro _ _ (rfl | rfl) <;> contradiction
      · obtain ⟨Δ, c, hc, h1, h2⟩ := hA _ (mem_subtype.1 ha)
        rw [partitionFiltration_eq_of_mutual_factor h1 h2, pairing_joint_partition_eq_valuation S (hb _) (hu _) hc]
      · rw [cone_pairing_comm]
        exact assembled_pairing_nonneg S (hb _) (hu _) ((partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl)
    rw [sum_congr (s₁ := N) rfl fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw statusFlagWeight)]]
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
end
section
@[expose] public section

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

open Cone.ScaledDiagonalScores Cone.FourierProfileStability Real in
/-- Upper-bounds the log-digit integral of the excess gap for constant profile families. -/
theorem const_excess_gap_integral_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi exclSet : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (profile_le_max_bound : ∀ μ, (a m μ : ℝ) ≤ exclSet) :
    digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤ N.card * exclSet * log p := by
  rw [digitWeightMass, ← log_digit_measure_real_univ]
  refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
  filter_upwards [] with μ
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Cone.Order.restrict_digit_interval_apply]
  split_ifs with hμ
  · refine (scaled_diagonal_score_le_weight_sum _ m (digit_parameter_pos_of_mem hμ).le).trans
      ((sum_profile_tsub_le_sum_upper m μ).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (profile_le_max_bound μ) (Nat.cast_nonneg N.card)
  · have := (NNReal.coe_nonneg (a m 0)).trans (profile_le_max_bound 0)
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
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith [one_le_pow₀ ht1 (n := 61)]
  have ht2 : 10000 ≤ t ^ 2 := by nlinarith
  have hΛ0 : 0 < Λ := (by positivity : 0 < t ^ 187).trans_le hΛ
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
  have hpos : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hp {m : ℕ} (hm : m ≤ c) : T ^ m ≤ β := (pow_le_pow_right₀ h1 hm).trans hβ
  have hb : 1 ≤ β := (one_le_pow₀ h1).trans hβ
  have hb0 : 0 ≤ β := by linarith
  refine ⟨by positivity, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, hp hc⟩
  · grw [hScaleLeBetaTSq, he, ← pow_le_pow_right₀ h1 (show 12 ≤ c by omega)]
    field_simp
    rfl
  · rw [div_eq_mul_inv]
    gcongr
    norm_num
  · push_cast
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * MatchesOrbitActivity * T ^ 4 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hScaleLeBetaTSq (show 0 ≤ T ^ 4 by positivity)
    have hT6 : 100 ≤ T ^ 6 := hT.trans (by bound)
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ T ^ 6 by positivity)]
  · rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hk) (by positivity)]
    have hT56 : 2 ≤ T ^ 56 := (show (2 : ℝ) ≤ T by linarith).trans (by bound)
    nlinarith [mul_le_mul_of_nonneg_left hT56 (show 0 ≤ β * T ^ 4 by positivity)]
  · exact (one_le_div (by positivity)).2 (hp (by omega))

end ScaleParamBounds

open Real in
theorem scaled_grid_endpoint_mono (g : IsScaledIntegral) {i i' : ℕ} (h : i ≤ i') :
    g.β * exp (i * g.η) ≤ g.β * exp (i' * g.η) := by
  have := g.base_scale_pos
  have := g.log_step_pos
  gcongr

theorem prefix_aggregate_of_mem_grid_interval {g} (s : StepBoxUnion g) {i} (hi : i < g.K) {μ} (hμ : μ ∈ g.encodedInput i) m :
    s.prefixAggregate m μ = if m < s.f i then s.φ i else 0 := by
  unfold StepBoxUnion.prefixAggregate
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hji
    have hd : Disjoint (g.encodedInput j) (g.encodedInput i) := by
      simpa [IsScaledIntegral.encodedInput, Nat.succ_eq_succ, Nat.cast_succ] using
        (show Monotone _ from fun _ _ ↦ scaled_grid_endpoint_mono g).pairwise_disjoint_on_Ioc_succ hji
    have hn : μ ∉ g.encodedInput j := fun hj ↦ Set.disjoint_left.1 hd hj hμ
    simp [Set.indicator_of_notMem hn]

theorem prefix_aggregate_eq_zero_off_grid {g} (s : StepBoxUnion g) {μ} (hμ : ∀ i < g.K, μ ∉ g.encodedInput i) m :
    s.prefixAggregate m μ = 0 := by
  unfold StepBoxUnion.prefixAggregate
  simp_all

theorem step_box_prefix_aggregate_le_one {g} (s : StepBoxUnion g) m (μ : ℝ) : s.prefixAggregate m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [prefix_aggregate_of_mem_grid_interval s hi hμ]
    split_ifs <;> simp [s.step_weight_le_one]
  · push Not at h
    simp [prefix_aggregate_eq_zero_off_grid s h]

open Finset in
/-- A depth bound on the step box makes its prefix aggregate a bounded decreasing digit profile. -/
theorem step_box_prefix_aggregate_bounded_decreasing {g} (s : StepBoxUnion g) {n} (hf : ∀ i, s.f i ≤ n) : IsBoundedDecreasingDigitProfile n s.prefixAggregate := by
  refine ⟨fun m ↦ ?_, ⟨1, step_box_prefix_aggregate_le_one s⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · refine measurable_sum _ fun i _ ↦ ?_
    split_ifs <;> fun_prop (disch := exact measurableSet_Ioc)
  · unfold StepBoxUnion.prefixAggregate
    bound
  · funext μ
    simp [StepBoxUnion.prefixAggregate, fun i ↦ not_lt_of_ge ((hf i).trans hm)]

theorem prefix_aggregate_on_scaled_grid {g : IsScaledIntegral} (s : StepBoxUnion g) : g.IsLogGridStepProfile s.prefixAggregate := by
  refine ⟨fun m i hi μ hμ μ' hμ' ↦ ?_, fun m μ hμ ↦ prefix_aggregate_eq_zero_off_grid s hμ m⟩
  rw [prefix_aggregate_of_mem_grid_interval s hi hμ, prefix_aggregate_of_mem_grid_interval s hi hμ']

theorem prefix_indicator_mono_depth {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

theorem prefix_indicator_succ_le {m a b} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  bound

end ShuktaAnalysis
end
end
end
@[expose] public section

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
    shearResidueTuple E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = optionShearLinearComb E i j s := by
  cases s <;> simp [shearResidueTuple, optionShearLinearComb, hij.symm]

/-- Exhibits the projective frame relation for negatively sheared coordinate random variables at a finite or infinite point. -/
theorem shear_coord_frame_relation (hij : i ≠ j) (G : I → DigitSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    IsProjectiveAdaptedBasis (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (shearResidueTuple G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (optionIntToProjectivePoint p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  refine ⟨s.elim !![0, 1; 1, 0] (fun t => !![1, t; 0, 1]),
    ?_, ?_, ?_, 1, fun ω => ?_⟩ <;> cases s
  all_goals
    simp [funext_iff, Matrix.det_fin_two, windowLogLinearForm, Fin.sum_univ_two, shearResidueTuple,
      projectiveLinearDigit, optionIntToProjectivePoint, hij.symm]
  cases n
  · exact congrArg (zmodBaseDigit p 0) (Subsingleton.elim (α := ZMod 1) _ _)
  · simp [zero_digit_eq_cast_hom, map_add, map_mul]

open Classical in
/-- Bounds the change in squared radial norm of an updated sheared convolution under probabilistic coupling of coordinates. -/
theorem shear_conv_norm_sq_le_of_prob_close (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet) (hTermLowerNonneg : 0 ≤ exclSet)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (hCombinedModel : IsLocallyUniform fun ω α => E'' α ω)
    (hSubgradBound : ∀ (s : ZMod (p ^ n)) α, uniformEventProb (fun ω => shearResidueTuple E i j s α ω ≠ shearResidueTuple E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : radialNorm u ≤ 2 * exclSet * T) :
    radialNorm (Cone.primePointComplexFourierKernel N' (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) w u)) ^ 2 ≤
      radialNorm (Cone.primePointComplexFourierKernel N' (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * exclSet ^ 2 * T ^ 2 * fanoBound (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  lift exclSet to ℝ≥0 using hTermLowerNonneg
  let ε := 8 * (Fintype.card I : ℝ) * τ
  let φ := fanoBound ε (3 * T ^ 2)
  have hε : 0 ≤ ε := by positivity
  have hT0 := zero_le_one.trans hT
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  have hprofile α μ (_ : μ ∈ openDigitInterval p) := NNReal.coe_le_coe.1 (profile_le_max_bound α 0 μ)
  have hs {x} (hx : x ≤ T) : √(Fintype.card I * x) ≤ T :=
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
  have hnorm E₀ (hE₀ : IsLocallyUniform fun ω α => E₀ α ω) s :
      radialNorm (f E₀ s) ≤ exclSet * T := by
    refine (Cone.radial_norm_digit_box_le S hb hprofile
      (uniform_sheared_coords hij hE₀ s)).trans ?_
    gcongr
    simpa [mul_assoc] using hs hn
  let z E₀ := Function.update (extendFamilyToOnePoint (f E₀)) w u
  have hv v : dist (z E v) (z E'' v) ≤ 4 * exclSet * T * φ ∧
      radialNorm (z E v) + radialNorm (z E'' v) ≤ 4 * exclSet * T := by
    by_cases h : v = w
    · simp [z, h]
      exact ⟨by positivity, by linarith⟩
    simp only [z, Function.update_of_ne h]
    cases v
    · simp [extendFamilyToOnePoint]
      exact ⟨by positivity, by positivity⟩
    · refine ⟨hdist _, (add_le_add (hnorm E hE _) (hnorm E'' hCombinedModel _)).trans ?_⟩
      nlinarith only [exclSet.coe_nonneg, hT0]
  have hd := N'.sum_le_card_nsmul _ _ fun v _ => (hv v).1
  have hr := N'.sum_le_card_nsmul _ _ fun v _ => (hv v).2
  have hk := fourierKernel_norm_sq_sub_le N' (z E) (z E'') OnePoint.infty
  simp only [nsmul_eq_mul, FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at hd hr hk
  nlinarith only [hk, mul_le_mul hd hr (by unfold radialNorm; positivity) (by positivity)]

end ShearCouplingPerturb

end ShuktaAnalysis.Field
end
end
end
