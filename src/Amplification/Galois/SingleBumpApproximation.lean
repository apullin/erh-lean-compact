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

theorem ShuktaAnalyticData.HasValuationTableEntry.mono' {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := h.mono hB he

private theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S)
    {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0} {g : Nat.Primes → ℝ → ℝ≥0} (ha : ∀ P, a P () = singleLevelDigitProfile (g P))
    (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) : HasBoundedPrimeDigitProfiles ω S 1 a := by
  obtain rfl : a = fun P _ ↦ singleLevelDigitProfile (g P) := funext fun P ↦ funext fun _ ↦ ha P
  exact ⟨fun P hP ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level (hgm P hP) ⟨⟨S, by linarith⟩, hgb P hP⟩,
    fun _ m μ ↦ by by_cases h : m = 0 <;> simp [singleLevelDigitProfile, h, hgb P hP] <;> linarith⟩, by simp_all, by simp_all⟩

namespace SmoothedDigitProfiles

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
  obtain ⟨k, hF⟩ := hP
  obtain ⟨m, hm⟩ := ShuktaAnalyticData.exists_shifted_bump_valuation_entry L (3 * k)
  obtain ⟨n, hn⟩ := table_entry_modulus_bootstrap L (m + 3)
  refine ⟨k + m + n + 60, ?_⟩
  intro c hc w ω β S G T η l a Y b q _ _ hr hw hT hs hg hTc hη hη5 hηT hl hla hY haG hW hTD hb hbT hq hbq hlq
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (ω.prime_weights_sum_one.trans_ne one_ne_zero)
  have hS := hr.1.1
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hT2 := mul_le_mul_of_nonneg_left hT hT0
  have hT3 := mul_le_mul_of_nonneg_left hT2 hT0
  have hT4 := mul_le_mul_of_nonneg_left hT3 hT0
  have hTS : ∀ i ≤ c, T ^ i ≤ S := fun i hi ↦ (pow_le_pow_right₀ hT1 hi).trans (hTc.trans (Real.rpow_le_self_of_one_le hS1 (by norm_num)))
  have h4 : T ^ 4 ≤ √S := (Real.le_sqrt' (by positivity)).2 (by rw [← pow_mul]; exact hTS 8 (by omega))
  have h7 : 702 * T ≤ S := by linarith [hTS 3 (by omega)]
  have hl60 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans hl
  have hS30 : S ≤ S ^ 30 := le_self_pow₀ hS1 (by norm_num)
  have h2S : 2 * S ^ 30 ≤ l := by linarith [mul_le_mul_of_nonneg_left (hS.trans hS30) (by positivity : (0 : ℝ) ≤ S ^ 30)]
  have hl2 : (2 : ℝ) ≤ l := by linarith
  have hA : ∀ i j, i ≤ j → l ^ i ≤ a ^ j := fun i j h ↦ (pow_le_pow_left₀ (by linarith) hla i).trans (pow_le_pow_right₀ (by linarith) h)
  have hG : ∀ j ≤ 4, l ^ j ≤ G := fun j hj ↦ (hA j 4 hj).trans haG
  have hlP : ∀ j ≤ c, ∀ P ∈ ω.S, l ^ j ≤ P := fun j hj P hP ↦ (hA j c hj).trans (hW P hP).1
  have hPT : ∀ P ∈ ω.S, Real.log P ≤ T := fun P hP ↦ (Real.log_le_iff_le_exp (by exact_mod_cast P.prop.pos)).2 (hW P hP).2
  have hK : ∀ x ≤ 250 * T, (card w.D : ℝ) * x ≤ S := fun x hx ↦ by
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (card w.D)), mul_le_mul_of_nonneg_right (w.card_basis_index_le_field_constant.trans hw) (by linarith : 0 ≤ 250 * T), hTS 4 (by omega)]
  have hb1 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 20 ≤ b := fun P hP ↦ by linarith [hb P hP, mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ P * S ^ 20)]
  have hSb : S ^ 20 ≤ b := by
    linarith [hb1 P₀ hP₀, mul_le_mul_of_nonneg_right (by exact_mod_cast ω.seven_le_supported_prime P₀ hP₀ : (7 : ℝ) ≤ P₀) (by positivity : (0 : ℝ) ≤ S ^ 20)]
  have hB1 : (1 : ℝ) ≤ b := by linarith [one_le_pow₀ hS1 (n := 20)]
  have hQ : ∀ j, j ≠ 0 → j ≤ 7 → w.ShiftData ω S 1 (fun _ : Unit ↦ b ^ j) := fun j h0 h7 _ ↦
    ⟨hK _ (by simp [Real.log_pow]; linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast h7 : (j : ℝ) ≤ 7) (Real.log_nonneg hB1)]), fun P hP ↦ by simp; linarith [hb1 P hP, le_self_pow₀ hB1 h0]⟩
  have hQ7 := hQ 7 (by norm_num) le_rfl
  have hQ6 := hQ 6 (by norm_num) (by norm_num)
  obtain ⟨U, hU, hU1, hUI, hFl⟩ := hF w ω β S G (250 * T) l Y (b ^ 7) hr (by linarith) (by linarith) (by linarith) (by linarith)
    (fun P hP ↦ ⟨hlP k (by omega) P hP, (hW P hP).2.trans (Real.exp_le_exp.2 (by linarith))⟩)
    (hTD.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega)))) (by linarith)
    ((pow_le_pow_right₀ hS1 (by omega)).trans hl) (hG 2 (by norm_num)) (hG 3 (by norm_num)) (hG 4 le_rfl)
    ((hA k c (by omega)).trans hY) hQ7 (by simp [Real.log_pow]; linarith)
  obtain ⟨f, hfm, hfb, hf, hE⟩ := hm w ω β S G T l η (b ^ 7) U hr hw (by linarith) hs hPT (hTS m (by omega)) (by linarith) hl60
    (hG 2 (by norm_num)) (hG 4 le_rfl) (hQ7 ()).1 hη hη5 hηT hl2
    (fun P hP ↦ ⟨ω.seven_le_supported_prime P hP, by linarith [hlP 2 (by omega) P hP, mul_le_mul_of_nonneg_left hl2 (by linarith : (0 : ℝ) ≤ l)]⟩)
    (fun P hP ↦ by push_cast; linarith [mul_le_mul (hb1 P hP) (pow_le_pow_left₀ (by positivity) hSb 2) (by positivity) (by positivity), pow_le_pow_right₀ hB1 (by norm_num : 3 ≤ 7)])
    hU hU1 hUI (hFl.mono (mul_le_mul_of_nonneg_left (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) k) (by linarith)) le_rfl)
  have hPS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP ↦ (hPT P hP).trans (by linarith)
  have hlG : l * S ≤ G := by linarith [mul_le_mul_of_nonneg_left (by linarith : S ≤ l) (by linarith : (0 : ℝ) ≤ l), hG 2 (by norm_num)]
  have h1 := hE.restrictToDigitInterval hr (by exact admissible_prime_weight_family hS1 hPS (fun _ ↦ rfl) (fun P _ ↦ hfm P) fun P _ μ ↦ (hfb P μ).trans (by linarith)) (by simp; linarith) hQ7 hQ6 (fun _ ↦ by push_cast; linarith [mul_le_mul_of_nonneg_left hSb (by positivity : (0 : ℝ) ≤ b ^ 6)])
    (θ := (2 - η / 2).toNNReal) ((Real.coe_toNNReal _ (by linarith)).trans_le (by linarith))
    (by linarith [mul_le_mul_of_nonneg_left (hTS m (by omega)) (by linarith : (0 : ℝ) ≤ l)]) ((div_le_one (by linarith)).2 (by linarith))
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - (2 - η / 2).toNNReal : ℝ≥0) : ℝ) ≤ η / 2 := fun P hP μ ↦ by
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_window_tent_nonneg hη _))]
    linarith [mul_le_mul_of_nonneg_left (normalized_window_tent_le_half hη (μ / l)) hη.le]
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have hc' : (c : ℝ) = 1 / η := Real.coe_toNNReal _ (by positivity)
  have hcS : (c : ℝ) ≤ S := hc'.trans_le (by linarith)
  have hB2 : l * T ^ m + 2 * S ^ 30 ≤ l * T ^ (m + 2) := by
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T ^ 2) (by positivity : (0 : ℝ) ≤ l * T ^ m), le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ l) (one_le_pow₀ hT1 : 1 ≤ T ^ m)]
  have h2 := (h1.mono hB2 le_rfl).smul hr (by exact admissible_prime_weight_family hS1 hPS (fun P ↦ single_level_profile_sub_const (f P) _) (fun P _ ↦ (hfm P).sub measurable_const) fun P hP μ ↦ (hgt P hP μ).trans (by linarith)) hcS
    (by exact admissible_prime_weight_family hS1 hPS (fun P ↦ (congrArg (c • ·) (single_level_profile_sub_const (f P) _)).trans (smul_single_level_profile c _)) (fun P _ ↦ ((hfm P).sub measurable_const).const_smul c) fun P hP μ ↦ (mul_le_mul hcS ((hgt P hP μ).trans (by linarith)) (by positivity) (by linarith)).trans_eq (mul_one S))
    hQ6 ((mul_le_mul_of_nonneg_left (hTS (m + 2) (by omega)) (by linarith)).trans hlG)
    (by rw [← add_div, div_le_one (by linarith)]; linarith) (by rw [hc', ← add_div, mul_div_assoc', div_le_one (by linarith)]; linarith)
  refine (hn w ω β S G T l b (nnrealTentBump η) hr hw hT hs hPT ((pow_le_pow_right₀ hT1 (by omega)).trans hTc) hl60 (hG 2 (by norm_num)) (hlP 2 (by omega))
    (measurable_nnreal_tent_bump η) (nnreal_tent_bump_le_one hη) (nnreal_tent_bump_le_self hη hη5) (nnreal_tent_bump_support_subset hη hη5 hl2) hb hbT
    ((h2.split_at_threshold fun P hP ↦ ?_).mono ((mul_le_mul_of_nonneg_right (hc'.trans_le hηT) (by positivity)).trans_eq (by ring)) ?_) q hq hbq hlq).mono ?_ ?_
  · funext _ i μ
    by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h, hf P hP]
    rw [hc, inv_eta_mul_scaled_tent_toNNReal hη]
    simp [nnrealTentBump, asymmetricTentBump, normalizedWindowTent, max_comm]
  · rw [hc', ← add_div, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_le_pow_right₀ hT1 (by omega : 3 ≤ m + 3)]) (by linarith)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) (by positivity))
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hT1 (by omega)) (by positivity)

end SmoothedDigitProfiles

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
