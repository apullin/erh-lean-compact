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

namespace AdmissibleModulusReduction

theorem ring_map_eq_of_basis_congruence {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t} (h : reduceBasisCoords b q s = reduceBasisCoords b q t) : ι s = ι t := by
  have h0 : reduceBasisCoords b q (s - t) = 0 := by
    rw [← reduce_basis_coords_hom_apply, map_sub, reduce_basis_coords_hom_apply, reduce_basis_coords_hom_apply, h, sub_self]
  rw [reduce_basis_coords_eq_zero_iff] at h0
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem residue_prime_dvd_admissible_modulus {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {N} (h : K.IsStrongFrobeniusModulus N) :
    liftedRationalPrime p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.scale_capacity_bound
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.outer_scale_ge_hundred])
  have hβ := (one_le_pow₀ hT).trans h3
  have hBetaMulScaleGeOne : (100 : ℝ) ≤ g.β * comparisonBase := by nlinarith [K.outer_scale_ge_hundred]
  have hScaleLowerBound := pow_le_pow_left₀ (by norm_num) hBetaMulScaleGeOne 3
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  have hIndexPos : k ≠ 0 := by
    rintro rfl
    have := K.cube_scale_le_rounding_parameter
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have hPrimeDvdContextModulus := hk ▸ dvd_pow_self _ hIndexPos
  exact hPrimeDvdContextModulus.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem admissible_modulus_mem_reduction_kernel {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {N} (h : K.IsStrongFrobeniusModulus N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := residue_prime_dvd_admissible_modulus K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (prime_mem_residue_hom_ker p.1.ι)

end AdmissibleModulusReduction

open AdmissibleModulusReduction DigitProbabilityLemmas RingHom in
/-- A modular shear by a coefficient with nonzero residue gives a uniform sample family and a residue independent of the unshifted coordinates. -/
theorem uniform_shear_and_indep_residue {c cF : ℕ} {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) α₀ (N : κ → ℕ)
    [∀ α, NeZero (N α)] (hStageModulusControl : ∀ α, K.IsStrongFrobeniusModulus (N α)) (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (shearNoiseModulus : ℕ) [NeZero shearNoiseModulus]
    (X : DigitSampleSpace → modularBasisCoordinates w.D (N α₀)) (Y : DigitSampleSpace → modularBasisCoordinates w.D shearNoiseModulus) (hShearNoiseModulusAdmissible : K.IsStrongFrobeniusModulus shearNoiseModulus)
    (hU : IsLocallyUniform (fun o ↦ ((fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (hSubgradBound : fixedEntryIndex α₀ = w.translateBasisVariable 1 X (fun o ↦ u * w.liftBasisVariable 1 Y o)) :
    IsLocallyUniform (fun o α ↦ fixedEntryIndex α o) ∧
      Indep (reduceModularSample p (fixedEntryIndex α₀)) (fun o ↦ (X o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) := by
  set W : DigitSampleSpace → ((α : {α // α ≠ α₀}) → modularBasisCoordinates w.D (N α)) := fun o α ↦ fixedEntryIndex α o
  set b := w.binaryFormBasisPolynomial 1
  have hW := (locally_uniform_pair_iff.1 hU).1
  have hBaseFirstTupleUniform : IsLocallyUniform (commonRefinement X (commonRefinement W Y)) := by
    have := locally_uniform_comp_equiv hU
      { toFun := fun t ↦ (t.2.1, t.1, t.2.2), invFun := fun t ↦ (t.2.1, t.1, t.2.2),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact this
  have hNoiseFirstTupleUniform : IsLocallyUniform (commonRefinement Y (commonRefinement X W)) := by
    have := locally_uniform_comp_equiv hU
      { toFun := fun t ↦ (t.2.2, t.2.1, t.1), invFun := fun t ↦ (t.2.2, t.2.1, t.1),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact this
  obtain ⟨hSeqDefectEq, -, hDecompositionIdentity⟩ := locally_uniform_pair_iff.1 hBaseFirstTupleUniform
  obtain ⟨hScaledWindowGeOne, -, hShearedSampleIndependent⟩ := locally_uniform_pair_iff.1 hNoiseFirstTupleUniform
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hFirstShearedInputUniform, hIndependentInputFamilies⟩ := Indep.shearTransform hSeqDefectEq hDecompositionIdentity
      (fun z ↦ Equiv.addRight (reduceBasisCoords b (N α₀) (u * liftModularBasisVector b z.2)))
    have hZeroTermFiniteOrScalePos : fixedEntryIndex α₀ = fun ω ↦ (Equiv.addRight (reduceBasisCoords b (N α₀) (u * liftModularBasisVector b (Y ω)))) (X ω) := by
      rw [hSubgradBound]; rfl
    rw [← hZeroTermFiniteOrScalePos] at hFirstShearedInputUniform hIndependentInputFamilies
    have hEvenBasisPairUniform := Indep.mono hIndependentInputFamilies (determined_by_refl _) (determined_by_pair_left _ _)
    have hP := locally_uniform_pair_iff.2 ⟨hFirstShearedInputUniform, hW, hEvenBasisPairUniform⟩
    have := locally_uniform_comp_equiv hP (Equiv.piSplitAt α₀ (fun α ↦ modularBasisCoordinates w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := ker p.1.ι
    have hPrimeCastMemResidueIdeal : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := prime_mem_residue_hom_ker p.1.ι
    have hSideCondition : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hPrimeCastMemResidueIdeal
      exact p.1.P.2.ne_zero hPrimeCastMemResidueIdeal
    haveI hprime : 𝔭.IsPrime := ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal hSideCondition
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have hKernelCondition : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have hNoiseModulusMemQuotientKernel := hKernelCondition (admissible_modulus_mem_reduction_kernel K hShearNoiseModulusAdmissible)
    have hColumnRadiusCondition : ρ u ≠ 0 := by
      intro h
      exact hu ((mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have hAdditivityLaw : ∀ y y' : modularBasisCoordinates w.D shearNoiseModulus, ρ u * ρ (liftModularBasisVector b (y + y')) = ρ u * ρ (liftModularBasisVector b y) + ρ u * ρ (liftModularBasisVector b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact ring_map_eq_of_basis_congruence b ρ hNoiseModulusMemQuotientKernel (by rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift, reduce_basis_coords_lift])
    let f : modularBasisCoordinates w.D shearNoiseModulus →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y ↦ ρ u * ρ (liftModularBasisVector b y)) hAdditivityLaw
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ hColumnRadiusCondition)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨reduceBasisCoords b shearNoiseModulus t, ?_⟩
      show ρ u * ρ (liftModularBasisVector b (reduceBasisCoords b shearNoiseModulus t)) = r
      rw [← hs]
      show ρ u * ρ (liftModularBasisVector b (reduceBasisCoords b shearNoiseModulus t)) = ρ u * ρ t
      rw [ring_map_eq_of_basis_congruence b ρ hNoiseModulusMemQuotientKernel (reduce_basis_coords_lift b (reduceBasisCoords b shearNoiseModulus t))]
    have hJointUniformResidues : IsLocallyUniform (fun o ↦ f (Y o)) := IsLocallyUniform.comp hScaledWindowGeOne (equal_fiber_sizes_of_surjective_add_hom f hf)
    have hRestrictedFamilyUniform : Indep (fun o ↦ f (Y o)) (commonRefinement X W) :=
      Indep.mono hShearedSampleIndependent (fun ω ω' h ↦ by simp only [h]) (determined_by_refl _)
    obtain ⟨-, hProfileCompatibility⟩ := Indep.shearTransform hJointUniformResidues hRestrictedFamilyUniform (fun z ↦ Equiv.addLeft (ρ (liftModularBasisVector b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* primeFieldAlgClosure p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha ↦ (mem_ker).1 ha)
    have hScalarNeZero := admissible_modulus_mem_reduction_kernel K (hStageModulusControl α₀)
    have hExtensionProperty : ∀ ω, reduceModularSample p (fixedEntryIndex α₀) ω = ῑ ((Equiv.addLeft (ρ (liftModularBasisVector b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : reduceModularSample p (fixedEntryIndex α₀) ω = p.1.ι (liftModularBasisVector b (X ω + reduceBasisCoords b (N α₀) (u * liftModularBasisVector b (Y ω)))) := by
        simp only [reduceModularSample, hSubgradBound]; rfl
      rw [h1, ring_map_eq_of_basis_congruence b p.1.ι hScalarNeZero (s := liftModularBasisVector b (X ω + reduceBasisCoords b (N α₀) (u * liftModularBasisVector b (Y ω))))
        (t := liftModularBasisVector b (X ω) + u * liftModularBasisVector b (Y ω)) (by rw [reduce_basis_coords_lift, reduce_basis_coords_add, reduce_basis_coords_lift])]
      show _ = ῑ (ρ (liftModularBasisVector b (X ω)) + ρ u * ρ (liftModularBasisVector b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono hProfileCompatibility (fun ω ω' h ↦ by rw [hExtensionProperty ω, hExtensionProperty ω', h]) (determined_by_refl _)

theorem replication_stable_finset_box (w : ShuktaAnalyticData L) {σ} s {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsNonpositiveOnFixedPoints (u i)) : IsNonpositiveOnFixedPoints (finsetBoxFold s u) := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, (∀ i ∈ l, IsNonpositiveOnFixedPoints (u i)) → IsNonpositiveOnFixedPoints ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.extended_filtered_system_is_dense
      exact DigitCombination.replication_bound_zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.replication_bound_smul_box w.toNumberFieldLocalShuktaData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))
  exact key _ fun i hi ↦ hu i (Finset.mem_toList.1 hi)

open DigitFiltrations in
theorem convolution_fixed_by_joint_input (w : ShuktaAnalyticData L) {Δ} {Z : DigitSampleSpace → Δ} {σ} s {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsFixedOverVariable Z (u i)) : IsFixedOverVariable Z (finsetBoxFold s u) := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, (∀ i ∈ l, IsFixedOverVariable Z (u i)) →
      IsFixedOverVariable Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact digit_smul_zero g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact DigitFiltrationStabilizerProjection.stabilizer_fixed_box (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))
  exact key _ fun i hi ↦ hu i (Finset.mem_toList.1 hi)

open Function in
/-- The reduced realization after an independent coordinate update pairs nonpositively with the independent test partition. -/
theorem reduced_pairing_nonpos_of_indep_update (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsNonnegSquareIntegrable N), (∀ α, K.IsStrongFrobeniusModulus (N α)) →
    ∀ (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) {Δ : Type} [Fintype Δ] (X : DigitSampleSpace → Δ), IsLocallyUniform X →
      IsLocallyUniform (fun o ↦ fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o) →
      Indep (fun o ↦ fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o) X →
    ∀ L₀ : DigitSampleSpace → modularBasisCoordinates w.D (N α₀), IsLocallyUniform L₀ → Indep L₀ (fun o ↦ (X o, fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α o)) →
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN (update fixedEntryIndex α₀ L₀))) (kernelPartitionFiltration (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g comparisonBase σ p κ _ _ K α₀ N _ hN _ fixedEntryIndex Δ _ X hInputFallbackIndep hRemainingInputsUniform hOtherCoordinatesIndepTest L₀ hReplacementCoordinateUniform hReplacementIndepTestAndOthers ↦ ?_⟩
  classical
  haveI : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toNumberFieldLocalShuktaData.toExt
  set otherCoordinateSamples : DigitSampleSpace → ∀ α : {α // α ≠ α₀}, modularBasisCoordinates w.D (N α) := fun o α ↦ fixedEntryIndex α o with hOtherCoordinateSamplesDef
  set updatedSamples := update fixedEntryIndex α₀ L₀ with hUpdatedFamilyEqReplacement
  set T : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (N α) := fun o α ↦ updatedSamples α o with hT
  have h1 := hReplacementIndepTestAndOthers
  have h2 := (Indep.box_assoc_on_compatible_points h1 hOtherCoordinatesIndepTest.symm).2
  have hCostLeHiTPow : IsDeterminedBy T (commonRefinement L₀ otherCoordinateSamples) := by
    intro o o' h
    simp only [commonRefinement, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, hUpdatedFamilyEqReplacement, update_self, h.1]
    · simp only [hT, hUpdatedFamilyEqReplacement, update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have hXCoordRelation := h2.mono (fun _ _ h ↦ h) hCostLeHiTPow
  obtain ⟨B, hBX, hLiftComplementCompatibility⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hInputFallbackIndep hXCoordRelation
  have hunif : ∀ α, IsLocallyUniform (updatedSamples α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [hUpdatedFamilyEqReplacement] using hReplacementCoordinateUniform
    · rw [hUpdatedFamilyEqReplacement, update_of_ne hα]
      exact ((locally_uniform_pi_iff (E := fun α : {α // α ≠ α₀} ↦ fixedEntryIndex α.1)).mp hRemainingInputsUniform).1 ⟨α, hα⟩
  set y := K.U.projectiveFamilyBoxSum N hN updatedSamples with hy
  have replicationWitness : IsNonpositiveOnFixedPoints y := by
    rw [hy]; unfold ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum
    exact replication_stable_finset_box w _ fun α _ ↦ (K.U.projectivePairAtModulus α (N α) _ _).replication_bound (updatedSamples α) (hunif α)
  have hPointFixedByStabilizer : DigitFiltrations.IsFixedOverVariable T y := by
    rw [hy]; unfold ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum
    exact convolution_fixed_by_joint_input w _ fun α _ ↦
      ((K.U.projectivePairAtModulus α (N α) _ _).fix (updatedSamples α) (hunif α)).mono (fun o o' h ↦ congrFun h α)
  have htop := DigitBlock.Is.top (W := w.W) hBX
  have hPreservedCondition := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  have hBlockTopFiniteSupport := htop ▸ finite_support_image_of_local_expansion hBX.localExpansion
  have hBlockNegateFiniteSupport : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.negateInput w.W) := finite_support_image_negate_input B
  have hk := embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B replicationWitness (IsFixedOverVariable.complCoordPartition (W := w.W) hPointFixedByStabilizer hLiftComplementCompatibility)
  have hr : ValuedFiltration.IsOppositeFiltration (w.toNumberFieldLocalShuktaData.reduceFiltration p (B.top w.W)) (w.toNumberFieldLocalShuktaData.reduceFiltration p (B.negateInput w.W)) := by
    simpa only [one_smul] using reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p B 1
  have hrk := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hBlockTopFiniteSupport hBlockNegateFiniteSupport hPreservedCondition hPreservedCondition hk.1 hr
  have hReductionComparison : w.reduceFiltration p (B.top w.W) = kernelPartitionFiltration (w.A.res p.1.P) X := by
    rw [htop]; exact rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hInputFallbackIndep.1
  rw [← hReductionComparison]
  have := hrk.2.1
  rw [cone_pairing_comm y, hk.2.1] at this
  exact this.le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ReducedCoordinatePairingBounds
end
end
