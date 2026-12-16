module

public import Amplification.Frobenius.ShiftStepBounds
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ShearPaths
public import Amplification.Galois.TwistedCarryCoupling
import NumberFieldTransfer.Filtrations.LocalShearTransfer
import DigitFiltration.Profiles.FiberFieldExpansion
import DigitFiltration.Lifts.PlaneWindowEstimates
import DigitFiltration.Windows.AnalyticSetup

/-! Proves uniformity under modular shears and bounds the reduced realization's pairing after an independent coordinate update. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open DigitProbabilityLemmas ModularLiftReduction RingHom in
/-- A modular shear by a coefficient with nonzero residue gives a uniform sample family and a residue independent of the unshifted coordinates. -/
theorem uniform_shear_and_indep_residue {c cF : ℕ} {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) α₀ (N : κ → ℕ)
    [∀ α, NeZero (N α)] (hStageModulusControl : ∀ α, K.IsStrongFrobeniusModulus (N α)) (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (shearNoiseModulus : ℕ) [NeZero shearNoiseModulus]
    (X : DigitSampleSpace → modularBasisCoordinates w.D (N α₀)) (Y : DigitSampleSpace → modularBasisCoordinates w.D shearNoiseModulus) (hShearNoiseModulusAdmissible : K.IsStrongFrobeniusModulus shearNoiseModulus)
    (hU : IsLocallyUniform (fun o ↦ ((fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (hSubgradBound : fixedEntryIndex α₀ = w.translateBasisVariable 1 X (fun o ↦ u * w.liftBasisVariable 1 Y o)) :
    IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) ∧
      Indep (reduceModularSample p (fixedEntryIndex α₀)) (fun o ↦ (X o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) := by
  let W := ResiduePreservingResampling.externalCoordinates fixedEntryIndex α₀
  let b := w.binaryFormBasisPolynomial 1
  obtain ⟨hW, hXY, hWXY⟩ := locally_uniform_pair_iff.1 hU
  obtain ⟨hX, hY, hiXY⟩ := locally_uniform_pair_iff.1 hXY
  have hi := hWXY.box_assoc_on_compatible_points hiXY
  refine ⟨?_, ?_⟩
  · have h : IsLocallyUniform (commonRefinement (fixedEntryIndex α₀) W) := by
      rw [hSubgradBound]
      obtain ⟨hu, hi'⟩ := hi.2.shearTransform hX
        (fun z ↦ Equiv.addRight (reduceBasisCoords b (N α₀) (u * liftModularBasisVector b z.2)))
      exact locally_uniform_pair_iff.2 ⟨hu, hW, hi'.mono (determined_by_refl _) (determined_by_pair_left _ _)⟩
    convert locally_uniform_comp_equiv h (Equiv.piSplitAt α₀ (fun α ↦ modularBasisCoordinates w.D (N α))).symm using 1
    exact funext fun o ↦ ((Equiv.piSplitAt α₀ _).symm_apply_apply (fun α ↦ fixedEntryIndex α o)).symm
  · have hd : liftedRationalPrime p ∣ K.Γ ^ 2 := by
      obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
      refine (hk ▸ dvd_pow_self _ ?_).trans (dvd_pow_self _ two_ne_zero)
      intro h
      have hcube := K.cube_scale_le_rounding_parameter
      simp [hk, h] at hcube
      exact hcube.not_gt (one_lt_pow₀
        (by nlinarith [K.outer_scale_ge_hundred, (CoordinateContraction.scale_and_basis_bounds_of_context K).1])
        (by decide))
    have hp := hd.trans hShearNoiseModulusAdmissible.2.1
    obtain ⟨_, -, e, he⟩ := exists_modular_residue_product_equiv b p.1.ι hp
    let ρ := Ideal.Quotient.mk (ker p.1.ι)
    have := Finite.of_surjective _ (modular_lift_quotient_surjective b p.1.ι hp)
    have := ker_isPrime p.1.ι
    have hρ : ρ u ≠ 0 := fun h ↦ hu (by simpa [ρ] using congrArg p.1.ι.kerLift h)
    let m := Equiv.ofBijective (ρ u * ·) (mul_right_injective₀ hρ).bijective_of_finite
    refine (hi.1.symm.shearTransform hY (fun z ↦ e.symm.permCongr
      (Equiv.prodCongrLeft fun _ ↦ m.trans (.addLeft (ρ (liftModularBasisVector b z.2)))))).2.mono
      (fun o o' hh ↦ ?_) (determined_by_of_comp _ Prod.swap)
    simpa [reduceModularSample, hSubgradBound, ShuktaAnalyticData.liftBasisVariable,
      ShuktaAnalyticData.translateBasisVariable, map_modular_lift_translate_of_dvd _ _ (hd.trans (hStageModulusControl α₀).2.1),
      m, he, ρ]
      using congrArg (fun x ↦ p.1.ι.kerLift (e x).1) hh

open Function DigitProbabilityLemmas in
/-- The reduced realization after an independent coordinate update pairs nonpositively with the independent test partition. -/
theorem reduced_pairing_nonpos_of_indep_update (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) {Δ : Type} [Fintype Δ] (X : DigitSampleSpace → Δ), IsLocallyUniform X →
      IsLocallyUniform (fun o ↦ fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o) →
      Indep (fun o ↦ fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o) X →
    ∀ L₀ : DigitSampleSpace → modularBasisCoordinates w.D (N α₀), IsLocallyUniform L₀ → Indep L₀ (fun o ↦ (X o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) →
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α₀ L₀))) (kernelPartitionFiltration (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF w sc g comparisonBase σ p κ _ _ K α₀ N _ hN _ F Δ _ X hX hW hWX L₀ hL hLWX
  let U := update F α₀ L₀
  let T := fun (o : DigitSampleSpace) α ↦ U α o
  let W := ResiduePreservingResampling.externalCoordinates F α₀
  have hU (α : κ) : IsLocallyUniform (U α) ∧ IsDeterminedBy (U α) (commonRefinement L₀ W) := by
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [U] using ⟨hL, determined_by_pair_left L₀ W⟩
    · simp only [U, update_of_ne hα]
      exact ⟨(locally_uniform_pi_iff.1 hW).1 ⟨α, hα⟩, fun _ _ h ↦ congrFun (congrArg Prod.snd h) ⟨α, hα⟩⟩
  have hi : Indep X T :=
    (hLWX.box_assoc_on_compatible_points hWX.symm).2.mono (determined_by_refl _)
      (fun o o' h ↦ funext fun α ↦ (hU α).2 o o' h)
  have hfix : IsFixedOverVariable T (K.U.projectiveFamilyBoxSum N hN U) :=
    AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun α _ ↦
      ((K.U.projectivePairAtModulus α (N α) _ _).fix (U α) (hU α).1).mono (fun _ _ h ↦ congrFun h α)
  have := w.extended_filtered_system_is_dense
  obtain ⟨B, hB, hOff⟩ := hX.exists_lift_of_slice_tuple_mem_up hi
  have hr := (FrobeniusShiftComparison.AuxiliaryBlockOrthogonality.reduced_block_facts p hB
    (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hOff))).2
  rw [hB.top, hB.top, (pairing_joint_full_of_indep hi.symm hfix).2] at hr
  exact hr.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
end
end
