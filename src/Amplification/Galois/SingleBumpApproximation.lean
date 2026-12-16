module

public import Amplification.Galois.ThetaTableAssembly
public import Amplification.Galois.ThetaWitnesses
public import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.SplitErrorBounds
public import Amplification.Windows.ModulusBootstrap
public import Amplification.Windows.TrimmedWeights
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Galois.ThreeNodeBumps
public import Amplification.Galois.IndicatorLiftBootstrap

/-! Proves the Shukta approximation bound for a single rescaled smoothed bump and controls its numerical parameters. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

theorem ShuktaAnalyticData.HasValuationTableEntry.congr_on_prime_support {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) : w.HasValuationTableEntry ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE ↦ by rw [← hab P hP]; exact hd P hP E hE⟩

theorem ShuktaAnalyticData.HasValuationTableEntry.mono' {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := fun X hX ↦ (h X hX).mono hB he

private theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    HasBoundedPrimeDigitProfiles ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (g P)) := by
  refine ⟨fun P hP ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level (hgm P hP) ⟨S.toNNReal, fun μ ↦ ?_⟩, fun _ m μ ↦ ?_⟩,
    ?_, fun P hP ↦ ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((singleLevelDigitProfile (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [singleLevelDigitProfile, h, if_true]
      exact hgb P hP μ
    · simp only [singleLevelDigitProfile, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using log_node_abs_le_sq P hP

open Nat in
theorem ShuktaAnalyticData.extract_window_tent_table_entry {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G η l : ℝ} (hreg : w.ShiftScaleData ω S G) (hη : 0 < η)
    (hEtaLeFifth : η ≤ 1 / 5) (hInvEtaLeS : 1 / η ≤ S) (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S) {β : L ≃ₐ[ℚ] L} {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] (hq : w.ShiftData ω S 1 (fun _ : Unit ↦ q)) (hq₁ : w.ShiftData ω S 1 (fun _ : Unit ↦ q₁))
    (hScaleGrowthBound : (q : ℝ) * S ^ 20 ≤ q₁) {f : Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (hBasisEmbeddingOrPos : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.HasValuationTableEntry ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (f P)) β (fun _ ↦ q₁) B e) :
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (normalizedWindowTent η (μ / l)).toNNReal) β
      (fun _ ↦ q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS := hreg.1.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have hScaleComparison : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst :=
    admissible_prime_weight_family (by linarith) log_node_abs_le_sq (fun P _ ↦ hfm P) (fun P _ μ ↦ (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.restrictToDigitInterval hreg hst hσ hq₁ hq (fun _ ↦ hScaleGrowthBound) hScaleComparison hB he
  have hReindexedProfileFormula : (fun (P : Primes) (α : Unit) (i : ℕ) (μ : ℝ) ↦ singleLevelDigitProfile (f P) i μ - θ) =
      fun P (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ f P μ - θ := by
    funext P α
    exact single_level_profile_sub_const (f P) θ
  rw [hReindexedProfileFormula] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_window_tent_nonneg hη _))]
    have := normalized_window_tent_le_half hη (μ / l)
    nlinarith
  have hst' : HasBoundedPrimeDigitProfiles ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ f P μ - θ) :=
    admissible_prime_weight_family (by linarith) log_node_abs_le_sq (fun P _ ↦ (hfm P).sub measurable_const)
      (fun P hP μ ↦ (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have hCoeCEqInvEta : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have hWitnessProperty : (c : ℝ) ≤ S := by rw [hCoeCEqInvEta]; exact hInvEtaLeS
  have hMappedStepMeasurable : (c • fun (P : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ f P μ - θ) =
      fun P (_ : Unit) ↦ singleLevelDigitProfile (c • fun μ ↦ f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact smul_single_level_profile c _
  have hAdmScaledSub : HasBoundedPrimeDigitProfiles ω S 1 (c • fun (P : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ f P μ - θ) := by
    rw [hMappedStepMeasurable]
    refine admissible_prime_weight_family (by linarith) log_node_abs_le_sq (fun P _ ↦ ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [hCoeCEqInvEta]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' hWitnessProperty hAdmScaledSub hq hB' hBasisEmbeddingOrPos (by rw [hCoeCEqInvEta]; exact hce)
  rw [hCoeCEqInvEta] at h2
  refine ShuktaAnalyticData.HasValuationTableEntry.congr_on_prime_support (fun P hP ↦ ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [smul_single_level_profile]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact inv_eta_mul_scaled_tent_toNNReal hη _

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

open Nat in
set_option maxHeartbeats 800000 in
theorem table_entry_unit_window_tent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → (∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex) →
    fixedEntryIndex ^ c ≤ S → 100 * fixedEntryIndex ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c₀) (200 / S) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (unitWindowTent η (μ / l)).toNNReal) β
      (fun _ ↦ q) (l * fixedEntryIndex ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := ShuktaAnalyticData.exists_shifted_bump_valuation_entry L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G fixedEntryIndex l η q q₁ _ _ U hreg data_const_le_T hL hIntegralComparisonOrInputBound hPL hLc hDualCompSum hEmbeddedSizeBound hGrowthUpperEstimate hLFourthLeG hCardDMulLogQ1LeS hη hEtaLeFifth hInvEtaLeL hl hP hFieldAdmissible hHundredPSPow40LeQ
    hq₁ hMeasurableCells hSecondDigitUniform hLimitTruncationCompatibility h
  have hHundredLeS := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hFirstWitness : (1 : ℝ) ≤ fixedEntryIndex := by linarith
  have hsq := Real.sq_sqrt hS0.le
  have h10000LSqLeS : 10000 * fixedEntryIndex ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have hLogBoundLeScale : fixedEntryIndex ≤ S := by nlinarith
  have hLPowC1LeS : fixedEntryIndex ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ hFirstWitness (by omega)) hLc
  have hOneLeLPowC1 : (1 : ℝ) ≤ fixedEntryIndex ^ c₁ := one_le_pow₀ hFirstWitness
  have hScalePowThirtyBound : 2 * S ^ 30 ≤ l := by
    have hAbsorbIntoPowThirty : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := hEmbeddedSizeBound
  have hCoeQ1Eq : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have hScaleGrowthBound : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [hCoeQ1Eq]
    exact mul_le_mul_of_nonneg_left (le_ceil _) (cast_nonneg _)
  have hHundredPSPow60LeQ1 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := hHundredPSPow40LeQ P hP'
    have hNormalizationFactorCondition : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 hNormalizationFactorCondition
      _ ≤ q₁ := hScaleGrowthBound
  obtain ⟨f, hfm, hfb, hf, hShiftedBumpEntry⟩ := hc₁ w ω β S G fixedEntryIndex l η q₁ U hreg data_const_le_T hL hIntegralComparisonOrInputBound hPL hLPowC1LeS hDualCompSum hEmbeddedSizeBound hGrowthUpperEstimate hLFourthLeG hCardDMulLogQ1LeS
    hη hEtaLeFifth hInvEtaLeL hl hP hHundredPSPow60LeQ1 hMeasurableCells hSecondDigitUniform hLimitTruncationCompatibility h
  have hInvEtaLeS := hInvEtaLeL.trans hLogBoundLeScale
  have log_node_abs_le_sq := fun P hP' ↦ (hPL P hP').trans hLogBoundLeScale
  have hShiftDataQ1 : w.ShiftData ω S 1 (fun _ : Unit ↦ q₁) := by
    intro _
    refine ⟨hCardDMulLogQ1LeS, fun P hP' ↦ ?_⟩
    have := hHundredPSPow60LeQ1 P hP'
    have hP0 : (0 : ℝ) ≤ P := cast_nonneg _
    have hNormalizationFactorCondition : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hPositiveLimitOrScale : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll := mul_le_mul_of_nonneg_left hS2 hPositiveLimitOrScale
  have hLogarithmicScaleBound := mul_le_mul_of_nonneg_left hLPowC1LeS hPositiveLimitOrScale
  have hB : l * fixedEntryIndex ^ c₁ ≤ G := by nlinarith
  have hB' : l * fixedEntryIndex ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have hJointUniform : fixedEntryIndex ≤ fixedEntryIndex ^ 2 := by nlinarith
  have h702LLeS : 702 * fixedEntryIndex ≤ S := by linarith [h10000LSqLeS, hJointUniform, sq_nonneg fixedEntryIndex]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hErrSum702 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have hBasisEmbeddingOrPos : 700 / S + 2 / S ≤ 1 := by rw [hErrSum702, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [hErrSum702]
    have h1 : 1 / η * (702 / S) ≤ fixedEntryIndex * (702 / S) := by
      apply mul_le_mul_of_nonneg_right hInvEtaLeL; positivity
    have h2 : fixedEntryIndex * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := ShuktaAnalyticData.extract_window_tent_table_entry (l := l) hreg hη hEtaLeFifth hInvEtaLeS log_node_abs_le_sq hFieldAdmissible hShiftDataQ1 hScaleGrowthBound hfm hfb hf hB hB' he hBasisEmbeddingOrPos
    hce hShiftedBumpEntry
  have hPointwiseRewrite : (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (unitWindowTent η (μ / l)).toNNReal) =
      fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ (normalizedWindowTent η (μ / l)).toNNReal := rfl
  rw [hPointwiseRewrite]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ fixedEntryIndex ^ 2 := by nlinarith
    have hQuantityNonneg : (0 : ℝ) ≤ l * fixedEntryIndex ^ c₁ := by positivity
    have h1 := le_trans hScalePowThirtyBound (le_mul_of_one_le_right hPositiveLimitOrScale hOneLeLPowC1)
    have h2 := mul_le_mul_of_nonneg_left hL2 hQuantityNonneg
    have h3 : l * fixedEntryIndex ^ c₁ + 2 * S ^ 30 ≤ l * fixedEntryIndex ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * fixedEntryIndex ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * fixedEntryIndex ^ (c₁ + 2)) := by gcongr
      _ = l * fixedEntryIndex ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have hArithmeticRewrite : (702 : ℝ) + η ≤ 900 := by linarith only [hEtaLeFifth]
    have hEtaMulSNonneg := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right hArithmeticRewrite hEtaMulSNonneg

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.SmoothedDigitProfiles
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


/-- Monotonicity of the approximation bound predicate w.HasValuationTableEntry in both main and error bounds. -/
private theorem approx_bound_mono {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' :=
  fun X hX ↦ (h X hX).mono hB he

/-- Auxiliary real-power monotonicity: 1 ≤ x, x ≤ y, and m ≤ n imply x ^ m ≤ y ^ n. -/
private theorem real_pow_le_pow_of_le_of_le {x y : ℝ} {m n} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

open Real in
/-- Auxiliary logarithmic bound log (b ^ 6 * ⌈S ^ 20⌉₊) ≤ 250 * L. -/
private theorem log_pow_six_mul_ceil_le {b : ℕ} {S fixedEntryIndex} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ fixedEntryIndex)
    (hlb : log b ≤ 30 * fixedEntryIndex) (hLogarithmicScaleBound : log S ≤ fixedEntryIndex) : log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * fixedEntryIndex := by
  have hScalePowerLowerBound : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have hWitnessSecondCondition : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [log_mul (pow_ne_zero 6 hWitnessSecondCondition) hcpos.ne', log_pow]
  have h2 : log (⌈S ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * log S := by
    calc log (⌈S ^ 20⌉₊ : ℝ) ≤ log (2 * S ^ 20) := log_le_log hcpos hceil
      _ = log 2 + 20 * log S := by
        rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
  have hLowerEstimate : log 2 < 1 := by
    have := log_two_lt_d9; linarith
  push_cast
  linarith

/-- Identifies the real-to-NNReal conversion of the rescaled bump function with the NNReal bump function. -/
private theorem toNNReal_bump_eq_nnreal_bump η l :
    (fun μ ↦ (unitWindowTent η (μ / l)).toNNReal) = fun μ ↦ nnrealTentBump η (μ / l) := by
  funext μ
  simp only [nnrealTentBump, asymmetricTentBump, unitWindowTent]
  rw [max_comm]

open Nat NeZero Fintype in
/-- Establishes the Shukta approximation bound for a single smoothed bump function from the prime hypothesis. -/
theorem approx_bound_single_bump (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 100 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex → fixedEntryIndex ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.HasPrimeSupportInClosedInterval (a ^ c) (Real.exp fixedEntryIndex) → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * fixedEntryIndex →
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) (μ / l)) β
      (fun _ ↦ q) (l * (∫ x, (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) * Real.log q + l * fixedEntryIndex ^ c₁) (fixedEntryIndex ^ c₁ / S) := by
  obtain ⟨hAnchorLimitCompatible, hFlatWindowCtor⟩ := hP
  obtain ⟨cBump, hBumpUpgrade⟩ := table_entry_unit_window_tent L (3 * hAnchorLimitCompatible)
  obtain ⟨cChain, hchain⟩ := table_entry_modulus_bootstrap L (cBump + 3)
  refine ⟨hAnchorLimitCompatible + cBump + cChain + 60, ?_⟩
  intro c hc w ω β S G fixedEntryIndex η l a Y b q _ _ hreg data_const_le_T hL hLogarithmicScaleBound hGrowthUpperEstimate hLc hη hContEps hInvEtaLeScale hEmbeddedSizeBound hla hAPowCLeY haG hW hT hEightPSPow21LeB hlb hFieldAdmissible hbq hlq
  have hS := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hFirstWitness : (1 : ℝ) ≤ fixedEntryIndex := by linarith
  have hResidueScaleCompatibility : hAnchorLimitCompatible ≤ c := by omega
  have hConstantLeThreshold : cBump ≤ c := by omega
  have hLocalBoundCondition : cChain ≤ c := by omega
  have hSixtyLeC : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 := (pow_le_pow_right₀ hFirstWitness (by omega : 2 ≤ c)).trans hLc
  have hScaledLowerEntry : fixedEntryIndex ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc fixedEntryIndex ^ 4 = (fixedEntryIndex ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have hJointUniform : (10000 : ℝ) ≤ fixedEntryIndex ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ fixedEntryIndex * fixedEntryIndex := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = fixedEntryIndex ^ 2 := by ring
  have hFinalStepReduction : 10000 * fixedEntryIndex ≤ fixedEntryIndex ^ 3 := by
    have : fixedEntryIndex ^ 3 = fixedEntryIndex ^ 2 * fixedEntryIndex := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hJointUniform (by linarith)
  have hMillionLLeLPow4 : 1000000 * fixedEntryIndex ≤ fixedEntryIndex ^ 4 := by
    calc 1000000 * fixedEntryIndex = (10000 * fixedEntryIndex) * 100 := by ring
      _ ≤ fixedEntryIndex ^ 3 * fixedEntryIndex := mul_le_mul hFinalStepReduction hL (by norm_num) (by positivity)
      _ = fixedEntryIndex ^ 4 := by ring
  have hSqrtErrorPerTerm : 100 * (250 * fixedEntryIndex) ≤ √S := by linarith
  have hDualCompSum : fixedEntryIndex ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact hScaledLowerEntry.trans h2
  have h250LLeS : 250 * fixedEntryIndex ≤ S := by linarith
  have hDenominatorCondition : (0 : ℝ) ≤ (card w.D : ℝ) := by positivity
  have hd := w.card_basis_index_le_field_constant.trans data_const_le_T
  have h250LSqLeS : fixedEntryIndex * (250 * fixedEntryIndex) ≤ S := by
    have e : fixedEntryIndex ^ 4 = fixedEntryIndex ^ 2 * fixedEntryIndex ^ 2 := by ring
    nlinarith [hJointUniform, hDualCompSum]
  have hBasisSizeLeScale : ∀ x : ℝ, x ≤ 250 * fixedEntryIndex → (card w.D : ℝ) * x ≤ S := fun x hx ↦
    (mul_le_mul_of_nonneg_left hx hDenominatorCondition).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans h250LSqLeS)
  have hLPowBumpLeS := (pow_le_pow_right₀ hFirstWitness hConstantLeThreshold).trans (hLc.trans hq4)
  have hLPowChainLeSRpow := (pow_le_pow_right₀ hFirstWitness hLocalBoundCondition).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have hHundredLeL : (100 : ℝ) ≤ l := by linarith
  have hLogCardSupportLe : (1 : ℝ) ≤ l := by linarith
  have hLowerEstimate : (2 : ℝ) ≤ l := by linarith
  have hScalePow60Bound := (pow_le_pow_right₀ hS1 hSixtyLeC).trans hEmbeddedSizeBound
  have hSPowAnchorLeL := (pow_le_pow_right₀ hS1 hResidueScaleCompatibility).trans hEmbeddedSizeBound
  have hGrowthUpperEstimate : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk ↦ (real_pow_le_pow_of_le_of_le hLogCardSupportLe hla hk).trans haG
  have hLambdaPowerLeY := (real_pow_le_pow_of_le_of_le hLogCardSupportLe hla hResidueScaleCompatibility).trans hAPowCLeY
  have hAdjointRel : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ hAnchorLimitCompatible ≤ (P : ℝ) ∧ Real.log P ≤ fixedEntryIndex ∧
      (P : ℝ) ≤ Real.exp fixedEntryIndex := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have hLSqLePrime := (real_pow_le_pow_of_le_of_le hLogCardSupportLe hla (by omega : 2 ≤ c)).trans h1
    have hPrimeCastPos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have hLinearLeWithOverhead : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right hLowerEstimate (by linarith)
    refine ⟨hLSqLePrime, by linarith [hLinearLeWithOverhead, show l ^ 2 = l * l by ring], (real_pow_le_pow_of_le_of_le hLogCardSupportLe hla hResidueScaleCompatibility).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp fixedEntryIndex) := Real.log_le_log hPrimeCastPos h2
      _ = fixedEntryIndex := Real.log_exp fixedEntryIndex
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast one_le_iff_ne_zero.mpr (ne b)
  have hTargetComparison : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hSPow20Le21 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have hFourPSPow20LeB : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have hPrimeCastPos : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := hEightPSPow21LeB P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left hSPow20Le21 hPrimeCastPos
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ne b)) (pos_iff_ne_zero.mp (ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (ne b)⟩
  have hLogBPow6CeilLe : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * fixedEntryIndex := log_pow_six_mul_ceil_le (ne b) hS1 hFirstWitness hlb hLogarithmicScaleBound
  have hCardDLogQ1LeS : (card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := hBasisSizeLeScale _ hLogBPow6CeilLe
  have hShiftDataQ1 : w.ShiftData ω S 1 (fun _ : Unit ↦ b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨hCardDLogQ1LeS, fun P hP ↦ ?_⟩
    push_cast
    have := hFourPSPow20LeB P hP
    have hBPow6LeMulCeil : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have hShiftDataBPow6 : w.ShiftData ω S 1 (fun _ : Unit ↦ b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP ↦ ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact hBasisSizeLeScale _ (by linarith)
    · push_cast
      rw [pow_one]
      linarith [hFourPSPow20LeB P hP]
  have hScaleLowerBound : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have hSupportedPrimeAtLeastSeven : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.seven_le_supported_prime P hP
    have h1 := hEightPSPow21LeB P hP
    have hSPow21Bound : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have hTerminalRelation : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have hSelectedWitnessCondition : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left hTerminalRelation hSelectedWitnessCondition
      linarith
    linarith
  have hW' : ω.HasPrimeSupportInClosedInterval (l ^ hAnchorLimitCompatible) (Real.exp (250 * fixedEntryIndex)) := fun P hP ↦
    ⟨(hAdjointRel P hP).2.2.1, (hAdjointRel P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.HasTripleDivisorWindow ω Y (S ^ hAnchorLimitCompatible)⁻¹ :=
    ShuktaAnalyticData.HasTripleDivisorWindow.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hResidueScaleCompatibility)) hT
  obtain ⟨U, hMeasurableCells, hSecondDigitUniform, hUI, hFlatWindowEntry⟩ := hFlatWindowCtor w ω β S G (250 * fixedEntryIndex) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' hSqrtErrorPerTerm hSPowAnchorLeL
    (hGrowthUpperEstimate 2 (by norm_num)) (hGrowthUpperEstimate 3 (by norm_num)) (hGrowthUpperEstimate 4 le_rfl) hLambdaPowerLeY hShiftDataQ1 hLogBPow6CeilLe
  have hDigitLogNonneg : ∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex := fun P hP ↦ (hAdjointRel P hP).2.2.2.1
  have h250LLeLCube : 250 * fixedEntryIndex ≤ fixedEntryIndex ^ 3 := by linarith
  have hFlatEntryScaled : w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ b ^ 6 * ⌈S ^ 20⌉₊)
      (l * fixedEntryIndex ^ (3 * hAnchorLimitCompatible)) (200 / S) := by
    refine approx_bound_mono hFlatWindowEntry ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h250LLeLCube hAnchorLimitCompatible
  have hPrimesGe7AndTwoL : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP ↦ ⟨ω.seven_le_supported_prime P hP, (hAdjointRel P hP).2.1⟩
  have ht := hBumpUpgrade w ω β S G fixedEntryIndex l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg data_const_le_T (by linarith) hLogarithmicScaleBound hDigitLogNonneg hLPowBumpLeS
    (by linarith) hScalePow60Bound (hGrowthUpperEstimate 2 (by norm_num)) (hGrowthUpperEstimate 4 le_rfl) hCardDLogQ1LeS hη hContEps hInvEtaLeScale hLowerEstimate hPrimesGe7AndTwoL hShiftDataBPow6 hScaleLowerBound rfl
    hMeasurableCells hSecondDigitUniform hUI hFlatEntryScaled
  rw [toNNReal_bump_eq_nnreal_bump] at ht
  have hEtaStrictlyPos : 0 < η := hη
  have ht' : w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ nnrealTentBump η (μ / l)) β
      (fun _ ↦ b ^ 6) (l * fixedEntryIndex ^ (cBump + 3)) (fixedEntryIndex ^ (cBump + 3) / S) := by
    refine approx_bound_mono ht ?_ ?_
    · have hDepthLeTimeDepth : 0 ≤ l * fixedEntryIndex ^ cBump := by positivity
      calc l * fixedEntryIndex ^ cBump / η = (l * fixedEntryIndex ^ cBump) * (1 / η) := by ring
        _ ≤ (l * fixedEntryIndex ^ cBump) * fixedEntryIndex := mul_le_mul_of_nonneg_left      hInvEtaLeScale hDepthLeTimeDepth
        _ ≤ (l * fixedEntryIndex ^ cBump) * fixedEntryIndex ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ hFirstWitness (by norm_num)) hDepthLeTimeDepth
        _ = l * fixedEntryIndex ^ (cBump + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ fixedEntryIndex ^ (cBump + 3) := by
        have h2 : fixedEntryIndex ^ 3 ≤ fixedEntryIndex ^ (cBump + 3) := pow_le_pow_right₀ hFirstWitness (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * fixedEntryIndex := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ fixedEntryIndex ^ (cBump + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G fixedEntryIndex l b (nnrealTentBump η) hreg data_const_le_T hL hLogarithmicScaleBound hDigitLogNonneg hLPowChainLeSRpow hScalePow60Bound (hGrowthUpperEstimate 2 (by norm_num))
    (fun P hP ↦ (hAdjointRel P hP).1) (measurable_nnreal_tent_bump η) (nnreal_tent_bump_le_one hη)
    (fun x hx ↦ nnreal_tent_bump_le_self hη hContEps x hx) (fun x hx ↦ nnreal_tent_bump_support_subset hη hContEps hLowerEstimate x hx) hEightPSPow21LeB hlb ht' q hFieldAdmissible
    hbq hlq
  refine approx_bound_mono hc ?_ ?_
  · have : l * fixedEntryIndex ^ cChain ≤ l * fixedEntryIndex ^ (hAnchorLimitCompatible + cBump + cChain + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hFirstWitness (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hFirstWitness (by omega)) (by linarith)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.SmoothedDigitProfiles
end
end
end
