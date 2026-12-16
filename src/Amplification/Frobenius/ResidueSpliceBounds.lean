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

open Real IsLocallyUniform DigitProbabilityLemmas ReducedCoordinatePairingBounds Indep ProjectiveAssemblyLinearity

/-- The weighted sum of coordinate masses minus their errors is bounded by the reduced realization's pairing with the residue splice. -/
theorem sum_profile_mass_le_residue_splice (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α), IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - sc.T ^ (-4 : ℤ)) ≤
        conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (fixedEntryIndex α)) t) := by
  gconvert profile_mass_le_reduced_pairing hH
  intros
  apply le_trans _ (sum_pairing_le_finset_box_pairing ..)
  simp [cone_pairing_smul_right]
  gcongr
  solve_by_elim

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
  gconvert exists_forall_ge_and (exists_indep_lift_with_same_residue hH) (reduced_pairing_nonpos_of_indep_update hH)
  have h0 := this.2
  gconvert this.1
  intro s _ X Y hs _ hU u hu _ hf
  have h := uniform_shear_and_indep_residue _ _ _ ‹_› _ _ _ _ hs hU _ hu hf
  have hX := joint_uniform_fst hU.snd
  obtain ⟨l, hL, -, hI, hd⟩ := this h.1 X hX.1 h.2
  refine (le_add_of_sub_left_le (cone_pairing_sub_le_norm_mul_dist ..)).trans (add_le_of_nonpos_of_le ?_ (mul_le_mul_of_nonneg (by rwa [dist_comm]) (le_sqrt_of_sq_le (by simpa [norm_sq_partitionFiltration hX.1, hX.H, K.projective_scale_parameters_eq] using (hN _).2.2)) dist_nonneg (sqrt_nonneg _)))
  apply h0 <;> solve_by_elim [joint_uniform_fst, mono, indep_generated_of_disjoint_supports, determined_by_refl, determined_by_pair_left]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
