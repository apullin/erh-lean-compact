module

public import Amplification.Frobenius.ShiftStepBounds
public import Amplification.Frobenius.ReducedMassBound
public import Amplification.Frobenius.IndependentShearUpdates
public import DigitFiltration.Fourier.PiecewiseDecomposition

/-! Aggregates coordinate mass bounds into a residue-splice pairing and controls the reduced pairing error after a nonzero-residue shear. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Finset in
/-- The weighted sum of coordinate masses minus their errors is bounded by the reduced realization's pairing with the residue splice. -/
theorem sum_profile_mass_le_residue_splice (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ)) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (fixedEntryIndex α)) t) := by
  obtain ⟨c₁, h₁⟩ := ReducedCoordinatePairingBounds.profile_mass_le_reduced_pairing hH
  refine ⟨c₁, fun c hc cF w sc g comparisonBase σ p κ _ _ K N _ hN hStageModulusControl fixedEntryIndex hU t _ ↦ ?_⟩
  have key := h₁ c hc cF w sc g comparisonBase σ p κ K N hN hStageModulusControl fixedEntryIndex hU
  calc ∑ α, (t α : ℝ) * (logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α))) :=
        sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, conePairing (t α • kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α))) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) := by
        refine sum_congr rfl fun α _ ↦ ?_
        rw [cone_pairing_smul_left, cone_pairing_comm]
    _ ≤ conePairing (finsetBoxFold univ fun α ↦ t α • kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (fixedEntryIndex α)))
          (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) :=
        Cone.ProjectiveProfileDecomposition.sum_pairing_le_finset_box_pairing _ _ _
    _ = conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (fixedEntryIndex α)) t) := by
        rw [cone_pairing_comm]; rfl

open Real IsLocallyUniform Fintype in
/-- Bounds the reduced pairing against the original sample after a nonzero-residue shear by the explicit distance error times the square root of the scale. -/
theorem reduced_shear_pairing_le_error (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (shearNoiseModulus : ℕ) [NeZero shearNoiseModulus] (X : DigitSampleSpace → modularBasisCoordinates w.D (N α₀))
      (Y : DigitSampleSpace → modularBasisCoordinates w.D shearNoiseModulus), K.IsStrongFrobeniusModulus shearNoiseModulus → shearNoiseModulus * K.Γ ≤ N α₀ →
      IsLocallyUniform (fun o ↦ ((fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      fixedEntryIndex α₀ = w.translateBasisVariable 1 X (fun o ↦ u * w.liftBasisVariable 1 Y o) →
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (kernelPartitionFiltration (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := exists_indep_lift_with_same_residue hH
  obtain ⟨c₃, integerNodeProjectiveConv⟩ := ReducedCoordinatePairingBounds.reduced_pairing_nonpos_of_indep_update hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g comparisonBase σ p κ _ _ K α₀ N _ hN hStageModulusControl fixedEntryIndex shearNoiseModulus _ X Y hShearNoiseModulusAdmissible _ hU u hu _ hSubgradBound ↦ ?_⟩
  obtain ⟨hShearedCoordinateFamilyUniform, hFamilyCompatibility⟩ := ReducedCoordinatePairingBounds.uniform_shear_and_indep_residue K α₀ N hStageModulusControl fixedEntryIndex shearNoiseModulus X Y hShearNoiseModulusAdmissible hU u hu hSubgradBound
  have hXY := snd hU
  have hInputFallbackIndep := joint_uniform_fst hXY
  have hRemainingInputsUniform := joint_uniform_fst hU
  have hOtherCoordinatesIndepTest :=
    (indep_generated_of_disjoint_supports hU).mono (fun _ _ h ↦ h) (fun _ _ h ↦ congrArg Prod.fst h)
  obtain ⟨L₀, hReplacementCoordinateUniform, -, hReplacementIndepTestAndOthers, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g comparisonBase σ p κ K α₀ N hN hStageModulusControl fixedEntryIndex hShearedCoordinateFamilyUniform X hInputFallbackIndep.1 hFamilyCompatibility
  have h0 := integerNodeProjectiveConv c (le_of_max_le_right hc) cF w sc g comparisonBase σ p κ K α₀ N hN hStageModulusControl fixedEntryIndex X hInputFallbackIndep hRemainingInputsUniform hOtherCoordinatesIndepTest L₀ hReplacementCoordinateUniform hReplacementIndepTestAndOthers
  set y := w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)
  set y' := w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (Function.update fixedEntryIndex α₀ L₀))
  set F := kernelPartitionFiltration (w.A.res p.1.P) X
  have hNormPreservation : radialNorm F ≤ √sc.T := by
    have h1 : radialNorm F ^ 2 = log (card (modularBasisCoordinates w.D (N α₀))) := by
      rw [norm_sq_partitionFiltration hInputFallbackIndep.1, hInputFallbackIndep.H]
    have h2 : log (card (modularBasisCoordinates w.D (N α₀))) ≤ sc.T := by
      rw [card_fun, ZMod.card, Nat.cast_pow, log_pow]
      have hs := (hStageModulusControl α₀).2.2.2
      have : comparisonBase ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.outer_scale_ge_hundred]) (by norm_num)
      linarith
    rw [← sqrt_sq (radial_norm_nonneg F), h1]
    exact sqrt_le_sqrt h2
  have hsub :=
    _root_.Shukta.MetricCone.cone_pairing_sub_le_norm_mul_dist F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [cone_pairing_comm F y, cone_pairing_comm F y'] at hsub
  calc conePairing y F ≤ conePairing y' F + radialNorm F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul hNormPreservation hd dist_nonneg         (sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
