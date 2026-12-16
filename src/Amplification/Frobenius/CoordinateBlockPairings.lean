module

public import Amplification.Frobenius.ShiftStepBounds
public import DigitFiltration.Assembly.FractionalSteps
import DigitFiltration.Shears.CarrylessComparison
public import Amplification.Galois.ShearPaths
public import DigitFiltration.Lifts.PlaneWindowEstimates

/-! Separates residue fiber indices from independent samples and bounds coordinate profile masses using compatible block pairings. -/

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Fintype Setoid Equiv in
/-- A uniform modular sample can be recovered up to equality of fibers from its residue and an independent uniform finite fiber label. -/
theorem exists_indep_residue_fiber_index {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.IsStrongFrobeniusModulus N) {X : DigitSampleSpace → modularBasisCoordinates w.D N} (hX : IsLocallyUniform X) :
    ∃ (m : ℕ) (R : DigitSampleSpace → Fin m), IsLocallyUniform R ∧ Indep (reduceModularSample p X) R ∧
      ker (commonRefinement (reduceModularSample p X) R) = ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ card w.D := by
  classical
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  have hPN := (dvd_pow (dvd_pow_self _ (by rintro rfl; simp_all)) two_ne_zero).trans (hk ▸ hN.2.1)
  let φ := AddMonoidHom.mk' (fun x : modularBasisCoordinates w.D N ↦ ∑ c, ZMod.castHom hPN _ (x c) * p.1.ι (w.binaryFormBasisPolynomial 1 c)) fun x y ↦ by simp [ZMod.cast_add hPN, add_mul, Finset.sum_add_distrib]
  rw [show reduceModularSample p X = fun o ↦ φ (X o) from funext fun o ↦ by simp [reduceModularSample, liftModularBasisVector, φ, ← ZMod.natCast_val]]
  let Φ := AddSubgroup.addGroupEquivQuotientProdAddSubgroup.trans ((QuotientAddGroup.quotientKerEquivRange φ).toEquiv.prodCongr (equivFin _))
  obtain ⟨-, hR, hi⟩ := locally_uniform_pair_iff.1 (locally_uniform_comp_equiv hX Φ)
  refine ⟨_, _, hR, hi.mono (fun _ _ ↦ congrArg Subtype.val) (determined_by_refl _), ?_,
    by exact_mod_cast (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq w.card_modular_basis_coordinates⟩
  ext ω ω'
  simp only [ker_def, commonRefinement, Prod.mk.injEq]
  exact ⟨fun h ↦ Φ.injective (Prod.ext (Subtype.ext h.1) h.2), by simp_all⟩

open ShuktaAnalyticData Function in
/-- The coordinate profile mass minus the approximation error is bounded by the pairing of the realization with the original coordinate partition. -/
theorem profile_mass_le_coordinate_pairing {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) α :
    logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - (sc.T ^ 5)⁻¹ ≤ conePairing (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) (kernelPartitionFiltration w.W (fixedEntryIndex α)) := by
  have := w.extended_filtered_system_is_dense
  obtain ⟨Λ, hΛ, -⟩ := K.good κ N id injective_id hN
  have hU := locally_uniform_pi_iff.1 hL
  have hI := (locally_uniform_pair_iff.1 (locally_uniform_comp_equiv hL (Equiv.piSplitAt α _))).2.2.symm
  have hα := Λ.pairing_mass_error_le α _ (hU.1 α)
  rw [galoisProfileMass, Fintype.sum_eq_single σ fun τ hτ ↦ by simp [extendSingleAutomorphismProfiles, hτ, logTotalValuation], cone_pairing_comm] at hα
  simp only [extendSingleAutomorphismProfiles, if_true, extend_id, logTotalValuation, Finset.sum_range_one] at hα ⊢
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 sc.one_le_digit_depth) fun m _ hm ↦ by simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, hm]] at hα
  simp only [id] at hΛ
  rw [← hΛ _ hL, cone_pairing_comm]
  refine le_trans ?_ (pairing_finset_box_fold ..)
  rw [Fintype.sum_eq_single α fun γ hγ ↦ (cone_pairing_comm _ _).trans (pairing_joint_full_of_indep hI ((Λ.fix γ _ (hU.1 γ)).mono fun _ _ h ↦ congrFun h ⟨γ, hγ⟩)).2]
  linarith [(abs_le.1 hα).1]

/-- The context realization is compatible with a block representing one coordinate and compatible with all other coordinates. -/
theorem context_realization_compatible_block {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) α (B : DigitBlock)
    (hB : B.Is (fixedEntryIndex α)) (hoff : B.IsLocalOffBlock (fun o (β : {β // β ≠ α}) ↦ fixedEntryIndex β o)) :
    ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) := by
  have := w.extended_filtered_system_is_dense
  obtain ⟨hu, -⟩ := locally_uniform_pi_iff.1 hL
  obtain ⟨Λ, hΛ, -⟩ := K.good κ N (·) Function.injective_id hN
  rw [← hΛ _ hL]
  refine (FiniteDigitModels.opposite_compatible_set_is_cone (block_top_and_opposite _ B)).finsetBoxFold fun γ _ ↦ ?_
  by_cases hγ : γ = α
  · subst hγ
    exact block_compatible_of_finite_support _ B (FiniteDigitModels.block_support_of_input_fixed hB (Λ.fix γ _ (hu γ)))
  · exact (embedded_off_residue_pair_compatible _ B (Λ.replication_bound γ _ (hu γ)) (((Λ.fix γ _ (hu γ)).mono fun _ _ h ↦ congrFun h ⟨γ, hγ⟩).complCoordPartition hoff)).1

/-- A block compatible with the whole sample family is compatible with the context realization, which has zero pairing with its dual. -/
theorem context_realization_off_block_pairing {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) (B : DigitBlock)
    (hoff : B.IsLocalOffBlock (fun o α ↦ fixedEntryIndex α o)) :
    ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) ∧ conePairing (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) = 0 := by
  have := w.extended_filtered_system_is_dense
  obtain ⟨hu, -⟩ := locally_uniform_pi_iff.1 hL
  obtain ⟨Λ, hΛ, -⟩ := K.good κ N (·) Function.injective_id hN
  rw [← hΛ _ hL]
  have hB := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  exact relation_finset_box_fold (r := fun z (_ : ℕ) ↦ ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) z ∧ conePairing (B.negateInput w.W) z = 0)
    ⟨(FiniteDigitModels.opposite_compatible_set_is_cone hB).zero, by simp⟩
    (fun _ _ _ _ hx hy ↦ ⟨hB.is_split_along_box hx.1 hy.1, by rw [hB.symm.pairing_box_eq_add_of_flat_locus hx.1.symm hy.1.symm, hx.2, hy.2, add_zero]⟩) (c := 0)
    fun γ _ ↦ (embedded_off_residue_pair_compatible _ B (Λ.replication_bound γ _ (hu γ)) (((Λ.fix γ _ (hu γ)).mono fun _ _ h ↦ congrFun h γ).complCoordPartition hoff)).imp_right And.right

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
end
end
end
