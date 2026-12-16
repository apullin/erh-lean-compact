module

public import Amplification.Frobenius.StageRealizations
public import Amplification.Galois.TwistedCarryCoupling
public import Amplification.Galois.ShearPaths
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Probability.PartitionComplements
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import Amplification.Galois.StepTruncationTransfer
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import Amplification.Windows.QuarticTiles
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Nodes.DivisorReduction
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import Filtration.Geometry.CatZeroSpaces
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import NumberFieldTransfer.Sampling.RandomizedRadixLifts
public import DigitFiltration.Fourier.ShiftEnergy
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Windows.AnalyticSetup
public import PrimeEstimate.QuarticSmoothing
public import Chebotarev.SplitPrimeClusters
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Sampling.ResidueTowerRecursion

/-! Controls residue-splice perturbations and selects tower stage moduli meeting capacity, support, and norm preservation bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped BigOperators NumberField NNReal

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem lifted_residue_kernel_ne_bot (p : LiftedFiltration L) : p.1.residueKernelIdeal ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

open FrobeniusPairingEstimates in
private theorem residue_degree_pos_and_card p :
    0 < liftedResidueDegree p ∧ Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) =
      liftedRationalPrime p ^ liftedResidueDegree p := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact residue_degree_pos_and_card_eq (RingHom.ker p.1.ι) (prime_mem_residue_hom_ker p.1.ι)

namespace FrobeniusPairingEstimates
namespace PatchedFamilyEstimates

theorem uniform_family_comp_injective {D : Type} [Fintype D] [DecidableEq D] {ν κ} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates D (coordinateModuli γ)) (h : IsLocallyUniform (fun o γ ↦ X γ o)) : IsLocallyUniform (fun o α ↦ X (pos α) o) := by
  let f : (∀ γ, modularBasisCoordinates D (coordinateModuli γ)) →+ (∀ α, modularBasisCoordinates D (coordinateModuli (pos α))) :=
    { toFun := fun x α ↦ x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ ↦ if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ ↦ modularBasisCoordinates D (coordinateModuli γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ ↦ modularBasisCoordinates D (coordinateModuli γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ ↦ modularBasisCoordinates D (coordinateModuli γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact IsLocallyUniform.comp h (equal_fiber_sizes_of_surjective_add_hom f hf)

end PatchedFamilyEstimates

namespace FrobeniusShiftComparison

namespace SpliceComplements

theorem dual_pair_compatible_finset_box_sum {K} [Field K] {W : FilteredSubspaceSystem K} {Ξ oppositeFiltration : W.M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration)
    {ι} s {u : ι → W.M.F} (h : ∀ i ∈ s, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (u i)) :
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (finsetBoxFold s u) := by
  apply ValuedFiltration.IsOppositeFiltration.mem_parallel_set_of_pairing_add_nonneg hOppositeFiltrations
  have h₁ := pairing_finset_box_fold Ξ s u
  have h₂ := pairing_finset_box_fold oppositeFiltration s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing oppositeFiltration (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [cone_pairing_comm Ξ, cone_pairing_comm oppositeFiltration]; exact ValuedFiltration.IsOppositeFiltration.to_param_constraints hOppositeFiltrations (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [cone_pairing_comm (finsetBoxFold s u) Ξ, cone_pairing_comm (finsetBoxFold s u) oppositeFiltration]
  linarith

theorem block_compatible_of_factors_through {B : DigitBlock} {Γ Δ} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : B.IsLocalOffBlock Z)
    (hf : IsDeterminedBy Z' Z) : B.IsLocalOffBlock Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy ↦ hf x y (hI hxy)⟩, fun x y hxy ↦ hf x y (hc hxy)⟩

/-- A partition compatible with the block gives a compatible filtration in the residue system. -/
theorem reduced_partition_compatible_of_block {w : ShuktaAnalyticData L} (p : LiftedFiltration L) {B : DigitBlock} {Γ Δ} {Y : DigitSampleSpace → Δ} (target_block_represents_sample : B.Is Y)
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : B.IsLocalOffBlock Z) :
    ValuedFiltration.IsSplitAlongFiltration (B.top (w.A.res p.1.P)) (B.negateInput (w.A.res p.1.P)) (kernelPartitionFiltration (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toNumberFieldLocalShuktaData.extended_filtered_system_is_dense
  have hP := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  have hu : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.top w.W) := by
    rw [target_block_represents_sample.top]
    exact finite_support_image_of_local_expansion target_block_represents_sample.localExpansion
  have hk := (reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hu (finite_support_image_negate_input B) hP hP
    (embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B (partitionFiltration_replication_bound integerNodeProjectiveConv.1) (IsFixedOverVariable.complCoordPartition (partitionFiltration_fixed_by_stabilizer integerNodeProjectiveConv.1) integerNodeProjectiveConv)).1
    (by simpa only [one_smul] using reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p B 1)).1
  rwa [reduce_block_top_eq w.toNumberFieldLocalShuktaData p B, reduce_block_opposite_eq w.toNumberFieldLocalShuktaData p B, rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p integerNodeProjectiveConv.1] at hk

/-- Both the auxiliary splice and the auxiliary block top are compatible with the source block's top and dual filtrations. -/
theorem splice_and_top_compatible_source {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup} {sourceBlock reverseMap : DigitBlock}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) (hRenamingFixesAuxiliarySamples : ∀ α, renameDigits k (W α) = W α)
    (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (hBlockRealizesInput : reverseMap.Is (fun o α ↦ W α o))
    (hAuxBlockAwayFromAllBase : reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o))
    (hSelectedBlockAwayFromComplement : sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t) ∧
      ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) (reverseMap.top (w.A.res p.1.P)) := by
  have hCompatibilityWitness :=
    block_compatible_of_factors_through hSelectedBlockAwayFromComplement fun o o' h ↦ congrArg Prod.snd h
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) := DigitBlock.opposite_pairs sourceBlock
  refine ⟨?_, ?_⟩
  · unfold spliceConfig
    refine dual_pair_compatible_finset_box_sum hPreservedCondition _ fun α _ ↦ hPreservedCondition.is_split_along_smul ?_ _
    exact reduced_partition_compatible_of_block p hBX (block_compatible_of_factors_through hCompatibilityWitness fun o o' h ↦ by simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, show W α o = W α o' from congrFun h α])
  · rw [hBlockRealizesInput.top]
    exact reduced_partition_compatible_of_block p hBX hCompatibilityWitness

end SpliceComplements

namespace ReducedSpliceBounds

/-- The perturbing action sends the selected reduced splice to the splice of the perturbed reduced samples. -/
theorem smul_selected_splice_eq_perturbed {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) t :
    k • fiberResidueSplice w p X pos t = spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (shiftSelectedModularSamples w X pos W (pos α))) t := by
  unfold fiberResidueSplice spliceConfig
  rw [smul_finset_box_fold]
  congr 1
  funext α
  have hloc : Loc (reduceModularSample p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.base_modular_samples_uniform.1
    exact ⟨I, fun a b h ↦ congrArg (fun z ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, smul_partitionFiltration k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end ReducedSpliceBounds

namespace IndependentResidueSplices

private abbrev residueSample (w : ShuktaAnalyticData L) (p : LiftedFiltration L)
    {N : ℕ} (Y : DigitSampleSpace → modularBasisCoordinates w.D N) o :=
  Ideal.Quotient.mk (RingHom.ker p.1.ι) (w.liftBasisVariable 1 Y o)

private theorem uniform_residue_samples (w : ShuktaAnalyticData L) (p : LiftedFiltration L)
    {κ} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N] [Fintype (𝓞 L ⧸ RingHom.ker p.1.ι)]
    (hP : liftedRationalPrime p ∣ N) {Y : κ → DigitSampleSpace → modularBasisCoordinates w.D N}
    (hY : IsLocallyUniform fun o α ↦ Y α o) : IsLocallyUniform fun o α ↦ residueSample w p (Y α) o := by
  obtain ⟨R, _, e, he⟩ := ModularLiftReduction.exists_modular_residue_product_equiv (w.binaryFormBasisPolynomial 1) p.1.ι hP
  have h := DigitProbabilityLemmas.locally_uniform_comp_equiv hY
    ((Equiv.piCongrRight fun _ : κ ↦ e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ ↦ 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ ↦ R)))
  have H : IsLocallyUniform (commonRefinement (fun o α ↦ (e (Y α o)).1) fun o α ↦ (e (Y α o)).2) := h
  simpa only [he, residueSample, ShuktaAnalyticData.liftBasisVariable] using (locally_uniform_pair_iff.1 H).1

/-- Shifting independent uniform residue noise by functions of the original samples gives mutually independent shifts that are independent of the original samples. -/
theorem indep_residue_shifts_of_uniform_noise (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ} [Fintype κ] [DecidableEq κ] {ν} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hInputSideIndep : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o))))
    (hP : liftedRationalPrime p ∣ ω) (s : (∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) → κ → 𝓞 L) :
    Indep (fun o α ↦ p.1.ι (s (fun γ ↦ X γ o) α) + reduceModularSample p (W α) o) (fun o γ ↦ X γ o) ∧
      IsIndependentDigitFamily (fun α o ↦ p.1.ι (s (fun γ ↦ X γ o) α) + reduceModularSample p (W α) o) := by
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective _ (ModularLiftReduction.modular_lift_quotient_surjective (w.binaryFormBasisPolynomial 1) p.1.ι hP)
  obtain ⟨-, hW, hI⟩ := locally_uniform_pair_iff.1 hInputSideIndep
  have hi : Indep (fun o α ↦ residueSample w p (W α) o) (fun o γ ↦ X γ o) :=
    hI.symm.mono (fun o o' h ↦ funext fun α ↦ by simp only [residueSample, ShuktaAnalyticData.liftBasisVariable, congrFun h α])
      (DigitProbabilityLemmas.determined_by_refl _)
  let e := fun x ↦ Equiv.addLeft fun α ↦ Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α)
  have hs := Indep.shearTransform (uniform_residue_samples w p hP hW) hi e
  have key : (fun o α ↦ p.1.ι (s (fun γ ↦ X γ o) α) + reduceModularSample p (W α) o) =
      fun o α ↦ RingHom.kerLift p.1.ι (e (fun γ ↦ X γ o) (fun α ↦ residueSample w p (W α) o) α) := by
    funext o α
    simp [e, residueSample, reduceModularSample]
  refine ⟨?_, ?_⟩
  · rw [key]
    exact hs.2.mono (fun o o' h ↦ funext fun α ↦ congrArg (fun z ↦ RingHom.kerLift p.1.ι (z α)) h)
      (DigitProbabilityLemmas.determined_by_refl _)
  · convert jointly_indep_comp (locally_uniform_pi_iff.1 hs.1).2 (fun _ ↦ RingHom.kerLift p.1.ι) using 1
    funext α o
    exact congrFun (congrFun key o) α

end IndependentResidueSplices

namespace SpliceAbsorption

/-- Reduction commutes with convolution by the source block top for splices of auxiliary samples or residue sums. -/
theorem reduce_splice_box_source_top {w : ShuktaAnalyticData L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hU : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o)))) (hP : liftedRationalPrime p ∣ ω) {sourceBlock : DigitBlock} (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → DigitSampleSpace → primeFieldAlgClosure p.1.P)
    (hY : Y = (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) ∨ Y = fun α ↦ reduceModularSample p (W α)) :
    w.toNumberFieldLocalShuktaData.reduceFiltration p (spliceConfig w.W Y t ⊞₂ sourceBlock.top w.W) = spliceConfig (w.A.res p.1.P) Y t ⊞₂ sourceBlock.top (w.A.res p.1.P) := by
  obtain ⟨hI, hF⟩ : Indep (fun o α ↦ Y α o) (fun o γ ↦ X γ o) ∧ IsIndependentDigitFamily Y := by
    rcases hY with rfl | rfl
    · simpa only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable] using IndependentResidueSplices.indep_residue_shifts_of_uniform_noise w p hU hP fun x α ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) (x (pos α))
    · simpa only [map_zero, zero_add] using IndependentResidueSplices.indep_residue_shifts_of_uniform_noise w p hU hP fun _ _ ↦ 0
  have hi :=
    hI.mono (DigitProbabilityLemmas.determined_by_refl _) fun o o' h ↦ funext fun α ↦ congrFun h (pos α)
  rw [hBX.top, hBX.top, PerturbationPreparations.reduce_box_indep_partition w p
    (EquivariantRankArrow.splice_config_fixed_by_stabilizer w.toNumberFieldLocalShuktaData Y t hF.1)
    (SpliceCentering.splice_config_mean_eq_zero w.W hF.1 t) hi hBX.localExpansion,
    exists_scaled_lift_of_error_bound (w := w) p hF hF.1 t]

private theorem splice_comp_injective {K} [Field K] (M : FilteredSubspaceSystem K) {κ Γ Δ}
    [Fintype κ] (f : Γ → Δ) (hf : Function.Injective f) (Y : κ → DigitSampleSpace → Γ) (t : κ → ℝ≥0) :
    spliceConfig M (fun α o ↦ f (Y α o)) t = spliceConfig M Y t := by
  unfold spliceConfig
  refine finset_box_fold_congr_on fun α _ ↦ ?_
  congr 1
  exact partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg f h) (fun _ _ h ↦ hf h)

end SpliceAbsorption

namespace ReducedSpliceBounds

/-- In the reduced system, boxing with the source top absorbs the source-coordinate shifts in the splice. -/
theorem reduced_splice_add_box_source_top {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {sourceBlock : DigitBlock} (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    spliceConfig (w.A.res p.1.P) (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) t ⊞₂ sourceBlock.top (w.A.res p.1.P) =
      spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t ⊞₂ sourceBlock.top (w.A.res p.1.P) := by
  rw [← SpliceAbsorption.reduce_splice_box_source_top hG.joint_shift_samples_uniform hG.dvd hBX t _ (Or.inl rfl),
    ← SpliceAbsorption.reduce_splice_box_source_top hG.joint_shift_samples_uniform hG.dvd hBX t _ (Or.inr rfl)]
  congr 1
  classical
  haveI : w.W.IsDense := w.toExt.extended_filtered_system_is_dense
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective _ (ModularLiftReduction.modular_lift_quotient_surjective (w.binaryFormBasisPolynomial 1) p.1.ι hG.dvd)
  let E := fun o α ↦ IndependentResidueSplices.residueSample w p (W α) o
  let Z := fun o α ↦ X (pos α) o
  let f := fun (z : ∀ α, modularBasisCoordinates w.D (coordinateModuli (pos α))) α ↦ Ideal.Quotient.mk (RingHom.ker p.1.ι) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z α))
  obtain ⟨-, hW, hI⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  have hu := IndependentResidueSplices.uniform_residue_samples w p hG.dvd hW
  have hi : Indep E Z :=
    hI.symm.mono (fun o o' h ↦ funext fun α ↦ by
      simp only [E, IndependentResidueSplices.residueSample, ShuktaAnalyticData.liftBasisVariable, congrFun h α])
      (fun o o' h ↦ funext fun α ↦ congrFun h (pos α))
  have key := box_shift_eq_of_le_scaled_partition (splice_regular_and_order_bounds (h := w.toNumberFieldLocalShuktaData) (G := fun _ : κ ↦ 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
    (interpolated_family_le_partition (h := w.toNumberFieldLocalShuktaData) (G := fun _ : κ ↦ 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht) hu hi f
  rw [one_smul] at key
  have hl : (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) =
      fun α o ↦ RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
    funext α o
    simp [E, Z, f, IndependentResidueSplices.residueSample, reduceModularSample, ShuktaAnalyticData.liftBasisVariable, add_comm]
  have hr : (fun α ↦ reduceModularSample p (W α)) = fun α o ↦ RingHom.kerLift p.1.ι (E o α) := by
    funext α o
    simp [E, IndependentResidueSplices.residueSample, reduceModularSample]
  rw [hl, hr, SpliceAbsorption.splice_comp_injective _ _ (RingHom.kerLift_injective _),
    SpliceAbsorption.splice_comp_injective _ _ (RingHom.kerLift_injective _), hBX.top]
  exact key

end ReducedSpliceBounds

namespace SpliceComplements

/-- The auxiliary block top pairs nonnegatively with the selected reduced splice. -/
theorem aux_top_splice_pairing_nonneg {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup} {sourceBlock reverseMap : DigitBlock}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) (hRenamingFixesAuxiliarySamples : ∀ α, renameDigits k (W α) = W α)
    (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (hBlockRealizesInput : reverseMap.Is (fun o α ↦ W α o))
    (hAuxBlockAwayFromAllBase : reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o))
    (hSelectedBlockAwayFromComplement : sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ conePairing (reverseMap.top (w.A.res p.1.P)) (fiberResidueSplice w p X pos t) := by
  have hInputSideIndep := (locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform).2.2
  have hPointwiseTermControl : ∀ α, conePairing (reverseMap.top (w.A.res p.1.P)) (t α • kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α ↦ W α o) (reduceModularSample p (X (pos α))) := by
      refine hInputSideIndep.symm.mono (fun _ _ h ↦ h) ?_
      intro o o' h
      have h1 := congrFun h (pos α)
      simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, h1]
    rw [hBlockRealizesInput.top, cone_pairing_smul_right, (partition_joint_eq_box_of_indep hI).2, mul_zero]
  have hsum := pairing_finset_box_fold (reverseMap.top (w.A.res p.1.P)) Finset.univ
    (fun α ↦ t α • kernelPartitionFiltration (w.A.res p.1.P) (reduceModularSample p (X (pos α))))
  simp only [hPointwiseTermControl, Finset.sum_const_zero] at hsum
  simpa [fiberResidueSplice, spliceConfig] using hsum

end SpliceComplements

namespace ResidueSpliceNormBounds

/-- The squared norm of the selected splice is bounded by the index cardinality times the logarithm of the residue quotient size. -/
theorem selected_splice_norm_sq_le_card_log (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ ν} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
    (hX : IsLocallyUniform (fun o γ ↦ X γ o)) pos (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    radialNorm (fiberResidueSplice w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  have hI := (locally_uniform_pi_iff.mp (PatchedFamilyEstimates.uniform_family_comp_injective
    coordinateModuli pos hpos X hX)).2
  have hC :=
    jointly_indep_comp hI (fun _ x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x))
  have hKP : ∃ a : primeFieldAlgClosure p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure p.1.P))
    exact ⟨a, fun h ↦ ha (by simp [h]), fun h ↦ ha (by simp [h])⟩
  have hsq : radialNorm (fiberResidueSplice w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (reduceModularSample p (X (pos α))) := by
    rw [← cone_pairing_self]
    exact fourier_convolution_restriction (w.A.res p.1.P) hKP hC hC.1 t t
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ (lifted_residue_kernel_ne_bot p)
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (reduceModularSample p (X (pos α))) ≤ q := by
    intro α
    let Y : DigitSampleSpace → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o ↦ Ideal.Quotient.mk _ (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X (pos α) o))
    have hY := (hI.1 α).comp (fun x ↦ Ideal.Quotient.mk (RingHom.ker p.1.ι) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x))
    have hFunctionEquality : IsDeterminedBy (reduceModularSample p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (entropy_le_of_fiber_imp hY hFunctionEquality).trans (entropy_le_log_fintype_card hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have h0 : 0 ≤ H (reduceModularSample p (X (pos α))) := entropy_pair_decomposition _
  have h1 : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  nlinarith [hH α, mul_le_one₀ h1 (NNReal.coe_nonneg _) h1]


theorem log_residue_quotient_card_le_base {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ comparisonBase := by
  have hd : liftedResidueDegree p ≤ Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank]
    exact (residue_norm_prime_pow_and_degree p).2.2
  have hp : (1 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast p.1.P.2.one_lt.le
  refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
  rw [(residue_degree_pos_and_card p).2, Nat.cast_pow]
  exact (pow_le_pow_right₀ hp hd).trans K.prime_pow_basis_card_le_scale

end ResidueSpliceNormBounds

section

/-- Bounds the norms of the auxiliary block and selected splice and shows that both weighted perturbation error terms decay as required. -/
theorem perturbation_norm_and_error_bounds :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (reverseMap : DigitBlock), reverseMap.Is (fun o α ↦ W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      radialNorm (reverseMap.top (w.A.res p.1.P)) ≤ comparisonBase ^ 2 ∧ radialNorm (fiberResidueSplice w p X pos t) ≤ comparisonBase ∧
        100 * sc.e * (3 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * fanoBound (sc.τ / 4) sc.T) * (2 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, fun c hc cF hcF w sc g B σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG reverseMap hR t ht ↦ ?_⟩
  have hB := K.outer_scale_ge_hundred
  have hT := sc.hundred_le_scale
  have hκ := K.card
  have he0 := sc.entropy_drop_pos
  have hx : 400 * B ^ 4 ≤ sc.T := by
    rw [K.T_eq]; nlinarith [pow_le_pow_left₀ (by norm_num) hB 26, pow_pos (by linarith : (0 : ℝ) < B) 4]
  have hErr : sc.e * (400 * B ^ 4) ≤ sc.T ^ (-10 : ℤ) := by
    rw [show sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ by rw [zpow_neg]; norm_cast]
    calc _ ≤ (sc.T ^ 1000)⁻¹ * sc.T :=
          mul_le_mul (K.scale_capacity_bound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hc))) hx (by positivity) (by positivity)
      _ = (sc.T ^ 999)⁻¹ := by rw [pow_succ, mul_inv, inv_mul_cancel_right₀ (by positivity)]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have he1 := sc.error_le_scale_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 :=
    sc.mismatch_le_error_ratio_pow.trans (pow_le_one₀ (div_nonneg he0.le (by linarith)) (by rw [div_le_one (by linarith)]; linarith))
  have hAux : (Fintype.card w.D : ℝ) * Real.log ω ≤ B ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with _ | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · have hs := hG.side α
      have : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
      have hle : (ω : ℝ) ≤ coordinateModuli (pos α) := by
        linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg ω), mul_le_mul_of_nonneg_right hτ1 (Nat.cast_nonneg (coordinateModuli (pos α)))]
      exact .inl ((mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hle) (Nat.cast_nonneg _)).trans (hG.stage_profiles_admissible.2 (pos α)).2.2)
  have hTop : radialNorm (reverseMap.top (w.A.res p.1.P)) ^ 2 ≤ B ^ 2 := by
    rw [hR.top, norm_sq_partitionFiltration hR.localExpansion]
    refine (entropy_le_log_fintype_card hR.localExpansion).trans ?_
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    rcases hAux with h | h
    · nlinarith [mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (by linarith : (0 : ℝ) ≤ B)]
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have hA := (ResidueSpliceNormBounds.selected_splice_norm_sq_le_card_log w p X hG.base_modular_samples_uniform pos hG.inj t ht).trans
    (mul_le_mul hκ (ResidueSpliceNormBounds.log_residue_quotient_card_le_base K) (Real.log_natCast_nonneg _) (by linarith))
  have h1 := radial_norm_nonneg (reverseMap.top (w.A.res p.1.P))
  have h2 := radial_norm_nonneg (fiberResidueSplice w p X pos t)
  have hf : fanoBound (sc.τ / 4) sc.T ≤ 2 * sc.e :=
    (remainder_entropy_le_of_modulus_ratio hT he0 sc.error_le_scale_bound (by linarith [sc.mismatch_tolerance_pos]) (by linarith [sc.mismatch_le_error_ratio_pow, sc.mismatch_tolerance_pos])).trans (div_le_self (by linarith) (by linarith))
  have h0 : 0 ≤ fanoBound (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  have h23 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h34 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨by nlinarith, by nlinarith, (show 100 * sc.e * (3 * B ^ 3 + B ^ 2) ≤ sc.e * (400 * B ^ 4) by nlinarith).trans hErr, ?_⟩
  calc _ ≤ B * (4 * sc.e) * (3 * B ^ 3) :=
        mul_le_mul (mul_le_mul hκ (by linarith) (by linarith) (by linarith)) (by linarith) (by positivity) (by positivity)
    _ ≤ sc.e * (400 * B ^ 4) := by nlinarith
    _ ≤ _ := hErr

end

end FrobeniusShiftComparison

section

namespace ResidueTowerBounds

variable {w : ShuktaAnalyticData L} {c : ℕ} {sc : DigitApproximationScales} {g} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}
  {s : κ → LiftedFiltration L → ℝ}

/-- The tower hypotheses bound the basis size and its controlling parameter and ensure that the integral scale is at least one. -/
theorem capacity_basis_and_scale_bounds (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.fieldConstant ∧ 100 ≤ w.fieldConstant ∧ w.fieldConstant ^ 10 ≤ sc.T :=
  ⟨(one_le_pow₀ (by linarith [sc.hundred_le_scale])).trans h.scale_capacity_bound.1.2.2.2.1, w.card_basis_index_le_field_constant, w.uniform_field_degree_estimates.hundred, h.scale_capacity_bound.2.2.2⟩

theorem basis_card_and_sq_le_scale (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, hd, hC, hT⟩ := capacity_basis_and_scale_bounds h
  have h1 : (1 : ℝ) ≤ w.fieldConstant := by linarith
  refine ⟨hd.trans ((le_self_pow₀ h1 (by norm_num)).trans hT), ?_⟩
  linarith [mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) (hC.trans (le_self_pow₀ h1 (by norm_num : 8 ≠ 0))) (by norm_num) (by positivity)]

theorem tower_card_le_half_scale_pow_four (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, hd, hC, hT⟩ := capacity_basis_and_scale_bounds h
  have h0 : (0 : ℝ) ≤ w.fieldConstant := by linarith
  refine h.frobenius_stage_card_le_pow_four (by nlinarith [pow_le_pow_left₀ (by norm_num) hC 10]) ?_ (GridLiftEstimates.prime_scale_and_order_bounds sc).2.2
  rw [← w.card_basis_index_eq_finrank]
  calc (Fintype.card w.D : ℝ) ≤ w.fieldConstant := hd
    _ = (w.fieldConstant ^ 10) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hT (by norm_num)

open Classical in
private theorem tower_bounds {c₂ cF} {J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)} [∀ α, Nonempty (Θ α)]
    (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps) : letI := U.lv.stageModulusNeZero;
      (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 := by
  letI := U.lv.stageModulusNeZero
  obtain ⟨-, hd⟩ := basis_card_and_sq_le_scale h
  obtain ⟨⟨-, hn₂, -, hSubEntry, -⟩, -⟩ := U.inner
  have hX :=
    DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := fun t γ ↦ U.lv.extendedSamples γ t) (E' := fun t α ↦ V α t) U.lv.extended_samples_uniform_with_side
  have hT := sc.hundred_le_scale
  have hc := tower_card_le_half_scale_pow_four h
  have h4 : (0 : ℝ) < sc.T ^ 4 := by positivity
  refine ⟨by linarith, ?_⟩
  rw [(IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq U.lv.Λ U.lv.extendedSamples hX).2.2.2]
  have hS : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.one_le_log_upperY)
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    nlinarith [mul_le_mul (by linarith : (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T / 100) sc.depth_mul_log_endpoint_le hS (by linarith)]
  calc _ ≤ ∑ _γ : FrobeniusStageIndex κ Ps sc.n, sc.T ^ 2 := Finset.sum_le_sum fun γ _ ↦ by
        have := U.lv.Λ.radial_norm_sq_eq_weighted_rank_sum γ (U.lv.extendedSamples γ) ((locally_uniform_pi_iff.mp hX).1 γ)
        rw [hn₂, hSubEntry] at this
        linarith
    _ ≤ sc.T ^ 6 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) 2]

end ResidueTowerBounds

namespace TowerStageArithmetic

theorem stage_modulus_eq_of_positive_index {κ} {Ps : Finset (LiftedFiltration L)} g T n (q : κ → ℕ) p
    (α : κ) {j} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    frobeniusStageModulus (Ps := Ps) g T n q (frobeniusStageIndex p j α) = roundedStageModulus (liftedRationalPrime p.1) (frobeniusRoundingThreshold g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [frobeniusStageIndex, if_neg h0, frobeniusStageModulus, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

end TowerStageArithmetic

/-- Above an exponent threshold, the auxiliary prime-power modulus times the basis size fits the per-coordinate probability budget. -/
theorem exists_tower_aux_modulus_small :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s h U p hp α ↦ ?_⟩
  obtain ⟨hβ, -, -, -⟩ := ResidueTowerBounds.capacity_basis_and_scale_bounds h
  obtain ⟨hdT, -⟩ := ResidueTowerBounds.basis_card_and_sq_le_scale h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ)
  have hT := sc.hundred_le_scale
  have hβ0 := g.base_scale_pos
  set B : ℝ := g.β * sc.T
  have hTB : sc.T ≤ B := le_mul_of_one_le_left (by linarith) hβ
  have hβB : g.β ≤ B := le_mul_of_one_le_right hβ0.le (by linarith)
  have hx : 1 < frobeniusRoundingThreshold g sc.T := one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨hEvaluationGap, hPG, -⟩ := ceiling_prime_power_bounds (p.1.P).2.two_le hx
  set G := ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) with hG
  have hG1 := hx.le.trans hEvaluationGap
  have hG4 : (G : ℝ) ≤ B ^ 4 := by
    have : ((liftedRationalPrime p : ℕ) : ℝ) * frobeniusRoundingThreshold g sc.T ≤ B * B ^ 3 :=
      mul_le_mul ((h.input_prime_le_outer_scale p hp).trans hTB) le_rfl (by unfold frobeniusRoundingThreshold; positivity) (by linarith)
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(GridLiftEstimates.prime_scale_and_order_bounds sc).1])
  have hGeodesicComparison : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have hCoeff : 4 * d * g.β + 1 ≤ B ^ 3 := by
    nlinarith [mul_le_mul (hdT.trans hTB) hβB hβ0.le (by linarith), (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ B ^ 2), mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ B by linarith) (show 0 ≤ B ^ 2 by positivity)]
  have hcap (i : ℕ) (hi : 4 * i + 3 ≤ c * (n + 1)) :
      4 * d * g.β * (G : ℝ) ^ i + (G : ℝ) ^ i ≤ (q α : ℝ) := by
    calc _ = (4 * d * g.β + 1) * (G : ℝ) ^ i := by ring
      _ ≤ B ^ 3 * (B ^ 4) ^ i :=
        mul_le_mul hCoeff (pow_le_pow_left₀ (by linarith) hG4 i) (by positivity) (by positivity)
      _ = B ^ (4 * i + 3) := by rw [← pow_mul]; ring
      _ ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ (by linarith) hi
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hY).trans (h.side α)
  have finish {k M : ℝ} (hk : 0 ≤ k) (hkM : 4 * d * g.β * k ≤ M) :
      d * k ≤ U.sc₂.τ * M / 4 := by
    calc d * k = g.β⁻¹ * (d * g.β * k) := by field_simp
      _ ≤ U.sc₂.τ * (M / 4) := mul_le_mul hτ (by linarith) (by positivity) ((inv_nonneg.mpr hβ0.le).trans hτ)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · rw [TowerStageArithmetic.stage_modulus_eq_of_positive_index g sc.T sc.n q ⟨p, hp⟩ α sc.one_le_digit_depth (by omega)]
    have hb := (rounded_modulus_scaled_bounds (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) sc.n).2
    simp only [roundingBlockSize, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    have hbnd := hcap (2 * n + 4) (by omega)
    have hpow : (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ hG1 (by omega)
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have hom : ((successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [successorBlockModulus, roundingBlockSize, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    refine finish (by positivity) (le_of_mul_le_mul_right (a := (G : ℝ) ^ n) ?_ (by positivity))
    have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
    linarith only [hbnd, hpow, hsplit, hb, this]
  · rw [U.context_rounding_parameter_eq p hp, ← hG]
    have hbnd := hcap 1 (by omega)
    simp only [pow_one] at hbnd
    exact finish (by linarith) (by linarith)


/-- Above an exponent threshold, the residue-tower index type has cardinality at most the fourth power of the scale. -/
theorem exists_tower_card_le_scale_pow_four :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps,
      (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  exact fun _ _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h U ↦ (ResidueTowerBounds.tower_bounds h U).1⟩

open Classical in
/-- Above an exponent threshold, the residue-tower realization satisfies the norm preservation estimates for the chosen scale parameters. -/
theorem exists_tower_norm_preservation_threshold :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero;
      radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 :=
  fun _ _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h U ↦ (ResidueTowerBounds.tower_bounds h U).2⟩

end

namespace SpliceEntropyBounds

theorem radial_norm_box_finset_le {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ} s
    (u : σ → X) : radialNorm (finsetBoxFold s u) ≤ ∑ k ∈ s, radialNorm (u k) := by
  have h : finsetBoxFold s (fun _ ↦ (0 : X)) = 0 := finset_box_fold_eq_zero fun _ _ ↦ rfl
  simpa only [h, radialNorm] using (dist_finset_box_fold_le_sum s u fun _ ↦ (0 : X))

theorem entropy_le_log_of_range_ncard_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {N} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := integerNodeProjectiveConv.finite_range_of_finite_dependence.fintype
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv
  have hI₁ : DependsOn (fun o ↦ (⟨Z o, o, rfl⟩ : Set.range Z)) (I : Set RichIndex) := fun x y hxy ↦ Subtype.ext (hI hxy)
  refine (entropy_le_of_fiber_imp ⟨I, hI₁⟩ fun ω ω' h ↦ congrArg Subtype.val h).trans ((entropy_le_log_fintype_card ⟨I, hI₁⟩).trans ?_)
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

/-- Bounds the distance between two splices by the weighted Fano error from coordinatewise disagreement and range cardinality. -/
theorem dist_splice_le_weighted_fano {h : NumberFieldLocalShuktaData L} {κ} [Fintype κ] {Γ} (Z Z' : κ → DigitSampleSpace → Γ) (integerNodeProjectiveConv : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ'} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, uniformEventProb (fun o ↦ Z α o ≠ Z' α o) ≤ τ') t :
    dist (spliceConfig h.W Z t) (spliceConfig h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * entropyMismatchRadius τ' (Real.log N)) := by
  unfold spliceConfig
  refine (dist_finset_box_fold_le_sum _ _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [dist_scale_cone_points]
  exact mul_le_mul_of_nonneg_left (dist_partition_le_of_mismatch_prob h.W (integerNodeProjectiveConv α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

/-- Bounds the norm of a splice by the sum of its weights times the square root of the logarithmic range bound. -/
theorem splice_norm_le_weighted_sqrt_log {h : NumberFieldLocalShuktaData L} {κ} [Fintype κ] {Γ} (Z : κ → DigitSampleSpace → Γ) (integerNodeProjectiveConv : ∀ α, Loc (Z α)) {N}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) t :
    radialNorm (spliceConfig h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold spliceConfig
  refine (radial_norm_box_finset_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [radial_norm_smul, ← Real.sqrt_sq (radial_norm_nonneg (kernelPartitionFiltration h.W (Z α))),
    norm_sq_partitionFiltration (W := h.W) (integerNodeProjectiveConv α)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (entropy_le_log_of_range_ncard_le (integerNodeProjectiveConv α) (hN α))) (NNReal.coe_nonneg _)

end SpliceEntropyBounds

namespace DisjointCoordinateFactors

private theorem rename_inv_rename_C (g : DigitRenamingGroup) {T : Type} (Y : DigitSampleSpace → T) : renameDigits g⁻¹ (renameDigits g Y) = Y := by
  rw [← DigitProbabilityLemmas.rename_digits_mul, inv_mul_cancel]; rfl

/-- An acted sample that factors through selected coordinates depends only on the union of their acted supports. -/
theorem depends_on_biunion_of_factors [DecidableEq RichIndex] {ν} {G : ν → Type} {X : ∀ γ, DigitSampleSpace → G γ} (g : DigitRenamingGroup)
    (I : ν → Finset RichIndex) (hI : ∀ γ, DependsOn (renameDigits g (X γ)) (I γ : Set RichIndex)) {Γ} {Z : DigitSampleSpace → Γ}
    (S : Finset ν) (integerNodeProjectiveConv : IsDeterminedBy Z (fun o (γ : S) ↦ X γ o)) :
    DependsOn (renameDigits g Z) ((S.biUnion I : Finset RichIndex) : Set RichIndex) :=
  fun ω ω' h ↦ integerNodeProjectiveConv _ _ (funext fun γ ↦ hI γ.1 fun n hn ↦ h n (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem biunion_disjoint_of_pairwise_disjoint [DecidableEq RichIndex] {ν : Type} {I : ν → Finset RichIndex}
    (hIp : Pairwise fun a b ↦ Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun γ hγ ↦ (Finset.disjoint_biUnion_right _ _ _).2 fun δ hδ ↦
    hIp fun e ↦ Finset.disjoint_left.mp hS hγ (e ▸ hδ)

/-- Factors through a pairwise disjoint family of coordinate sets of a jointly uniform sample are mutually independent. -/
theorem joint_indep_of_disjoint_factors {ν} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, DigitSampleSpace → G γ} (hX : IsLocallyUniform fun o γ ↦ X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, DigitSampleSpace → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β ↦ Disjoint (S α) (S β))
    (integerNodeProjectiveConv : ∀ α, IsDeterminedBy (Z α) (fun o (γ : S α) ↦ X γ o)) : IsIndependentDigitFamily Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (locally_uniform_pi_iff.mp hX).2.exists_disjoint_support_realization
  simpa only [rename_inv_rename_C] using EquivariantDisjointSupport.jointly_indep_group_action
    (DigitProbabilityLemmas.independent_family_of_disjoint_support (I := fun α ↦ (S α).biUnion I)
      (fun α ↦ depends_on_biunion_of_factors g I hI (S α) (integerNodeProjectiveConv α))
      fun a b hab ↦ biunion_disjoint_of_pairwise_disjoint hIp (hS hab)) g⁻¹

/-- Factors through disjoint coordinate sets of a jointly uniform family are independent. -/
theorem indep_of_disjoint_coordinate_factors {ν} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, DigitSampleSpace → G γ} (hX : IsLocallyUniform fun o γ ↦ X γ o) {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (integerNodeProjectiveConv : IsDeterminedBy Z (fun o (γ : S) ↦ X γ o))
    (hZ' : IsDeterminedBy Z' (fun o (γ : S') ↦ X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (locally_uniform_pi_iff.mp hX).2.exists_disjoint_support_realization
  simpa only [rename_inv_rename_C] using (indep_of_disjoint_coordinate_support (depends_on_biunion_of_factors g I hI S integerNodeProjectiveConv) (depends_on_biunion_of_factors g I hI S' hZ')
    (biunion_disjoint_of_pairwise_disjoint hIp hS)).renameDigits g⁻¹

end DisjointCoordinateFactors

namespace ResidueDifferenceIndependence

/-- The difference of two residues is independent of the first sample when the pair is uniform and the second modulus is divisible by the prime. -/
theorem indep_residue_sub_of_uniform_pair (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D q'} (hXY : IsLocallyUniform (commonRefinement X Y)) (hP : liftedRationalPrime p ∣ q') :
    Indep (fun o ↦ reduceModularSample p X o - reduceModularSample p Y o) X := by
  obtain ⟨R, _, e, he⟩ := ModularLiftReduction.exists_modular_residue_product_equiv (w.binaryFormBasisPolynomial 1) p.1.ι hP
  obtain ⟨_, hY, hFamilyCompatibility⟩ := locally_uniform_pair_iff.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective _ (ModularLiftReduction.modular_lift_quotient_surjective (w.binaryFormBasisPolynomial 1) p.1.ι hP)
  obtain ⟨hC, -, -⟩ := locally_uniform_pair_iff.1 (show IsLocallyUniform (commonRefinement (fun o ↦ (e (Y o)).1) fun o ↦ (e (Y o)).2) from
    DigitProbabilityLemmas.locally_uniform_comp_equiv hY e)
  have hCX : Indep (fun o ↦ (e (Y o)).1) X :=
    hFamilyCompatibility.symm.mono (fun ω ω' h ↦ by simp only [h]) (DigitProbabilityLemmas.determined_by_refl X)
  have hS := (Indep.shearTransform hC hCX fun x ↦
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x))).2
  refine hS.mono (fun ω ω' h ↦ ?_) (DigitProbabilityLemmas.determined_by_refl X)
  simp only [Equiv.subLeft_apply, he] at h
  simpa only [map_sub, RingHom.kerLift_mk, reduceModularSample, ShuktaAnalyticData.liftBasisVariable] using congrArg (RingHom.kerLift p.1.ι) h

end ResidueDifferenceIndependence

namespace ResidueSubtractionPairing

open Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.FiniteDigitModels DisjointCoordinateFactors ResidueDifferenceIndependence


theorem reduce_sample_eq_of_value_eq p {w : ShuktaAnalyticData L} {N} (Z : DigitSampleSpace → modularBasisCoordinates w.D N) {o o'} (h : Z o = Z o') :
    reduceModularSample p Z o = reduceModularSample p Z o' := by
  simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, h]

/-- The place pairing of the splice with one residue difference is bounded by the pairing of the splice with that coordinate replaced. -/
theorem subtracted_splice_pairing_le_replaced (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {sc : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ}
    [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform fun o γ ↦ X γ o) {x y} (hxy : x ≠ y) (hPlaceCompat : liftedRationalPrime p ∣ coordinateModuli y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (Function.update (fun α ↦ reduceModularSample p (X (pos α))) α₀
        (fun o ↦ reduceModularSample p (X x) o - reduceModularSample p (X y) o)) s)) ≤
      (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) (localResidueSplicePoint w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toExt
  obtain ⟨hSeqDefectEq, -⟩ := locally_uniform_pi_iff.1 hX
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h ↦ hα (hpos (h.trans hα₀.symm))
  have hpy := fun α h ↦ hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : DigitSampleSpace},
      (fun (δ : S) ↦ X δ o) = (fun (δ : S) ↦ X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h ↦ congrFun h ⟨γ, hγ⟩
  set D : DigitSampleSpace → primeFieldAlgClosure p.1.P := fun o ↦ reduceModularSample p (X x) o - reduceModularSample p (X y) o with hD
  set Z₁ : κ → DigitSampleSpace → primeFieldAlgClosure p.1.P := Function.update (fun α ↦ reduceModularSample p (X (pos α))) α₀ D with hOtherSupportCondition
  set Z₂ : κ → DigitSampleSpace → primeFieldAlgClosure p.1.P := Function.update (fun α ↦ reduceModularSample p (X (pos α))) α₀ (reduceModularSample p (X y)) with hZ2Def
  set Z' : κ → DigitSampleSpace → Option (modularBasisCoordinates w.D (coordinateModuli x)) := fun α o ↦ if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α ↦ if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β ↦ Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h ↦ hαβ (hα.trans h.symm)
      simpa [S, hα, hβ, hpx β hβ] using hpy β
    · by_cases hβ : β = α₀
      · simpa [S, hα, hβ, hpx α hα] using hpy α
      · simp [S, hα, hβ, hpos.ne hαβ]
  have factors (A : DigitSampleSpace → primeFieldAlgClosure p.1.P)
      (hA : ∀ ⦃o o'⦄, X x o = X x o' → X y o = X y o' → A o = A o') (α : κ) :
      IsDeterminedBy (fun o ↦ (Function.update (fun j ↦ reduceModularSample p (X (pos j))) α₀ A α o, Z' α o))
        (fun o (γ : S α) ↦ X γ o) := by
    intro o o' h
    by_cases hα : α = α₀
    · subst α
      have hx' := hsub _ x (by simp [S]) h
      have hy' := hsub _ y (by simp [S]) h
      simp [hZ', hA hx' hy', hx']
    · simp [hZ', hα, reduce_sample_eq_of_value_eq p _ (hsub _ (pos α) (by simp [S, hα]) h)]
  have hP₁ := joint_indep_of_disjoint_factors hX _ S hS (factors D fun {o o'} hx' hy' ↦ by
    simp only [hD, reduce_sample_eq_of_value_eq p (X x) hx', reduce_sample_eq_of_value_eq p (X y) hy'])
  have hP₂ := joint_indep_of_disjoint_factors hX _ S hS (factors (reduceModularSample p (X y)) fun {o o'} _ hy' ↦ reduce_sample_eq_of_value_eq p _ hy')
  have hxy' :=
    indep_of_disjoint_coordinate_factors hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h ↦ hsub _ x (by simp) h)
      (fun o o' h ↦ hsub _ y (by simp) h)
  have hSpecialSpliceFactorsThroughSource : IsDeterminedBy (Z' α₀) (X x) := fun o o' h ↦ by simp only [hZ', if_pos rfl, h]
  have hi (A : DigitSampleSpace → primeFieldAlgClosure p.1.P) (hA : Indep A (Z' α₀)) (α : κ) :
      Indep (Function.update (fun j ↦ reduceModularSample p (X (pos j))) α₀ A α) (Z' α) := by
    by_cases hα : α = α₀
    · subst α; simpa only [Function.update_self] using hA
    · simpa only [Function.update_of_ne hα] using indep_of_disjoint_coordinate_factors hX (S := {pos α}) (S' := ∅) (by simp)
        (fun o o' h ↦ reduce_sample_eq_of_value_eq p _ (hsub _ (pos α) (by simp) h)) (fun o o' _ ↦ by simp only [hZ', if_neg hα])
  obtain ⟨B, hB, hLiftComplementCompatibility⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up (hSeqDefectEq x)
    (indep_of_disjoint_coordinate_factors hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) ↦ X γ o) (by simp)
      (fun o o' h ↦ hsub _ x (by simp) h) (fun o o' h ↦ h))
  have hSingleSpliceEqScaledBlockTop : spliceConfig w.W Z' s = s α₀ • B.top w.W := by
    rw [hB.top]
    unfold spliceConfig
    rw [finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α₀) (fun i _ hi ↦ by simp only [hZ', if_neg hi, partitionFiltration_const, smul_cone_origin])]
    simp only [hZ', ↓reduceIte]
    congr 1
    exact partitionFiltration_eq_of_mutual_factor (fun o o' h ↦ congrArg some h) (fun o o' h ↦ Option.some_injective _ h)
  have he : spliceConfig w.W Z₁ s ⊞₂ s α₀ • B.top w.W = spliceConfig w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← hSingleSpliceEqScaledBlockTop, ← splice_joint_eq_box_of_indep (h := w.toNumberFieldLocalShuktaData) Z₁ Z' hP₁ (hi D ((indep_residue_sub_of_uniform_pair w p
      (locally_uniform_pair_iff.2 ⟨hSeqDefectEq x, hSeqDefectEq y, hxy'⟩) hPlaceCompat).mono (fun _ _ h ↦ h) hSpecialSpliceFactorsThroughSource)) s,
      ← splice_joint_eq_box_of_indep (h := w.toNumberFieldLocalShuktaData) Z₂ Z' hP₂ (hi _ (hxy'.symm.mono (fun o o' h ↦ reduce_sample_eq_of_value_eq p (X y) h) hSpecialSpliceFactorsThroughSource)) s]
    unfold spliceConfig
    refine FiniteDigitModels.finset_box_fold_congr_on fun j _ ↦ ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      apply partitionFiltration_eq_of_mutual_factor <;> intro o o' h <;>
        simp only [hOtherSupportCondition, hZ2Def, hZ', Function.update_self, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢ <;>
        obtain ⟨h1, h2⟩ := h <;> refine ⟨?_, h2⟩
      · simp only [hD, reduce_sample_eq_of_value_eq p (X x) h2, h1]
      · simpa only [hD, reduce_sample_eq_of_value_eq p (X x) h2, sub_right_inj] using h1
    · simp only [hOtherSupportCondition, hZ2Def, Function.update_of_ne hj]
  rw [show localResidueSplicePoint w p X (Function.update pos α₀ y) s = (w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W Z₂ s) by
    unfold localResidueSplicePoint; congr 2; exact Function.comp_update (fun γ ↦ reduceModularSample p (X γ)) pos α₀ y]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · rw [show spliceConfig w.W Z₁ s = spliceConfig w.W Z₂ s from FiniteDigitModels.finset_box_fold_congr_on fun j _ ↦ by
      by_cases hj : j = α₀
      · subst hj; rw [hs0, zero_smul_cone_point, zero_smul_cone_point]
      · simp only [hOtherSupportCondition, hZ2Def, Function.update_of_ne hj]]
  have hOtherSamplesBlockCompatible : ∀ γ, γ ≠ x → B.IsLocalOffBlock (X γ) := fun γ hγ ↦
    ⟨(hSeqDefectEq γ).1, le_trans hLiftComplementCompatibility.2 (ker_le_of_factors_through fun o o' h ↦ hsub _ γ (by simp [hγ]) h)⟩
  have hOtherReducedPartitionsCompatible : ∀ γ, γ ≠ x → B.IsOffDivisor w.W (kernelPartitionFiltration w.W (reduceModularSample p (X γ))) := by
    intro γ hγ
    have hf : IsDeterminedBy (reduceModularSample p (X γ)) (X γ) := fun o o' h ↦ reduce_sample_eq_of_value_eq p _ h
    have hl := (hSeqDefectEq γ).1.local_of_determined_by hf
    exact IsFixedOverVariable.complCoordPartition (partitionFiltration_fixed_by_stabilizer hl) ⟨hl, le_trans (hOtherSamplesBlockCompatible γ hγ).2 (ker_le_of_factors_through hf)⟩
  have hcone : IsBoxCone {u : w.W.M.F | B.IsOffDivisor w.W u} := (DigitBlock.is_closed_cone_away_from_block B).1
  have hkx : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (spliceConfig w.W Z₂ s) := by
    refine DigitBlock.compatible_of_generated_away_block (hcone.finsetBoxFold fun j _ ↦ hcone.smul _ _ ?_)
    by_cases hj : j = α₀
    · subst hj
      simp only [hZ2Def, Function.update_self]
      exact hOtherReducedPartitionsCompatible y (Ne.symm hxy)
    · simp only [hZ2Def, Function.update_of_ne hj]
      exact hOtherReducedPartitionsCompatible (pos j) (hpx j hj)
  have hkp : ∀ γ, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact DigitBlock.compatible_of_block_supported (block_support_of_input_fixed hB (Λ.fix _ _ (hSeqDefectEq _)))
    · exact DigitBlock.compatible_of_generated_away_block (IsFixedOverVariable.complCoordPartition (Λ.fix γ (X γ) (hSeqDefectEq γ)) (hOtherSamplesBlockCompatible γ hγ))
  obtain ⟨hPreservedCondition, hComparisonSpliceCompatibleReduced⟩ := scaled_opposite_block_compatible w.toNumberFieldLocalShuktaData B hs0 hkx
  exact place_pairing_le_of_box_eq p (bounded_splice_of_indep_family Z₁ (jointly_indep_comp hP₁ fun _ ↦ Prod.fst) s)
    (bounded_splice_of_indep_family Z₂ (jointly_indep_comp hP₂ fun _ ↦ Prod.fst) s)
    (by rw [hB.top]; exact (finite_support_image_of_local_expansion (hSeqDefectEq x).1).smul _) ((finite_support_image_negate_input B).smul _)
    hPreservedCondition he hComparisonSpliceCompatibleReduced
    (scaled_opposite_block_compatible w.toNumberFieldLocalShuktaData B hs0 (FrobeniusShiftComparison.SpliceComplements.dual_pair_compatible_finset_box_sum
      (block_top_and_opposite w.toNumberFieldLocalShuktaData B) _ fun γ _ ↦ hkp γ)).2
    (IsNonpositiveOnFixedPoints.slopeMoment (admissible_box_fold (h := w.toNumberFieldLocalShuktaData) (fun γ ↦ Λ.part γ (X γ)) (fun γ ↦ Λ.replication_bound γ (X γ) (hSeqDefectEq γ))
      (Finset.univ : Finset ν).toList))

end ResidueSubtractionPairing

namespace SelectedResidueSplices

/-- A splice of residue samples selected injectively from a uniform family satisfies the local replication condition. -/
theorem selected_residue_splice_is_replicable (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {ν} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ}
    [∀ γ, NeZero (coordinateModuli γ)] (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform fun o γ ↦ X γ o) {κ} [Fintype κ]
    pos (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (spliceConfig w.W (fun α ↦ reduceModularSample p (X (pos α))) s) := by
  classical
  exact bounded_splice_of_indep_family (h := w.toNumberFieldLocalShuktaData) _ (jointly_indep_comp (locally_uniform_pi_iff.mp
    (PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos hpos X hX)).2 fun _ x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x)) s

end SelectedResidueSplices

section

namespace TowerStageArithmetic
theorem weighted_pow_add_le_of_lt_exponents {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

/-- The original modulus budget accommodates the inflated digit capacity and the two specified powers of the context modulus. -/
theorem inflated_capacity_add_pow_le_modulus {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (hRoundingPowerNonzero : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hStrictNondegeneracy : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have hBetaMulScaleGeOne : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hStrictNondegeneracy hBetaMulScaleGeOne cF
  have hAuxModulusPowLeScalePow : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i ↦ by
    rw [pow_mul]; exact pow_le_pow_left₀ hRoundingPowerNonzero hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (hAuxModulusPowLeScalePow k) (pow_nonneg hRoundingPowerNonzero _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := weighted_pow_add_le_of_lt_exponents hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [hAuxModulusPowLeScalePow m]
/-- Bounds the residue prime, comparison scale, and auxiliary tower modulus and gives the fourth-power upper estimate on that modulus. -/
theorem tower_modulus_base_bounds {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc₂ : DigitApproximationScales} {g : IsScaledIntegral} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc₂ (extendScaleGrid g T) T σ p κ) (hβ : 1 ≤ g.β)
    (hContextModulusFormula : K.Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T)) :
    2 ≤ liftedRationalPrime p ∧ 1 < frobeniusRoundingThreshold g T ∧ 100 ≤ T ∧ (ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) := by
  have hT := K.outer_scale_ge_hundred
  have hB : 100 ≤ g.β * T := by nlinarith
  have hp := p.1.P.2.two_le
  have hpow : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < frobeniusRoundingThreshold g T := by unfold frobeniusRoundingThreshold; linarith
  have hΓ :=
    hx.le.trans (ceiling_prime_power_bounds hp hx).1
  exact ⟨hp, hx, hT, hContextModulusFormula ▸ K.rounding_parameter_le_fourth_pow, by exact_mod_cast hΓ⟩

theorem stage_weight_eq_prefix_aggregate {κ} {Ps : Finset (LiftedFiltration L)} g {σ} (hσ : σ ≠ 1) n
    (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) p (α : κ) {j} (h2 : j ≤ 2 * n + 1) τ' :
    frobeniusStageProfile (Ps := Ps) g σ n iA tileEnd S (frobeniusStageIndex p j α, τ') =
      (translatedFamilyGrowth g σ n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p.1)) (S α) j τ').prefixAggregate := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [frobeniusStageIndex, ↓reduceIte, frobeniusStageProfile]
    rw [shear_path_zero_eq_original]
  · simp only [frobeniusStageIndex, if_neg (show j ≠ 0 by omega), frobeniusStageProfile, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

/-- Extends a step box union to the rescaled grid by preserving its weights and assigning zero height beyond the original grid. -/
def rescaleStepBoxUnion g T (A : StepBoxUnion g) : StepBoxUnion (extendScaleGrid g T) where
  φ := A.φ
  f := fun i ↦ if i < g.K then A.f i else 0
  step_weight_le_one := A.step_weight_le_one
  φ_one := fun i h ↦ A.φ_one i (by split_ifs at h <;> omega)

theorem rescaled_step_prefix_aggregate_eq g T A : (rescaleStepBoxUnion g T A).prefixAggregate = A.prefixAggregate := by
  funext m μ
  have hK : (extendScaleGrid g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (extendScaleGrid g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.encodedInput i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.encodedInput i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 (x : ℕ) : ¬ g.K + x < g.K := by omega
  simp only [h0, if_false, Nat.not_lt_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [if_pos (Finset.mem_range.1 hi)]

/-- The step window transfers to the rescaled tower weights when the two stage profiles agree off the selected automorphism. -/
theorem rescaled_step_window_of_stage_profiles {κ : Type} {Ps : Finset (LiftedFiltration L)} {g T σ} (hσ : σ ≠ 1)
    {n iA tileEnd} {S : κ → StepBoxUnion g} {p} {α : κ} {j₁ j₂} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) {τ lo hi} :
    let A := translatedFamilyGrowth g σ n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p.1)) (S α)
    (∀ τ', τ' ≠ τ → A j₂ τ' = A j₁ τ') ∧ IsUnitDepthDropOnWindow (A j₁ τ) (A j₂ τ) lo hi →
    IsProfileDropAtAutomorphism (g := extendScaleGrid g T) (frobeniusStageProfile (Ps := Ps) g σ n iA tileEnd S)
      (frobeniusStageIndex p j₁ α) (frobeniusStageIndex p j₂ α) τ lo hi := by
  rintro A ⟨hoff, hdrop⟩
  refine ⟨fun τ' ↦ rescaleStepBoxUnion g T (A j₁ τ'), fun τ' ↦ rescaleStepBoxUnion g T (A j₂ τ'),
    fun τ' ↦ ?_, fun τ' ↦ ?_, fun τ' h ↦ ?_, fun i ↦ rfl, fun i ↦ ?_⟩
  · rw [stage_weight_eq_prefix_aggregate g hσ n iA tileEnd S p α h₁, rescaled_step_prefix_aggregate_eq]
  · rw [stage_weight_eq_prefix_aggregate g hσ n iA tileEnd S p α h₂, rescaled_step_prefix_aggregate_eq]
  · exact congrArg (rescaleStepBoxUnion g T) (hoff τ' h)
  · obtain ⟨h1, h2, h3, h4⟩ := hdrop i
    by_cases hi : i < g.K
    · simp only [rescaleStepBoxUnion, if_pos hi]
      exact ⟨h1, h2, h3, h4⟩
    · simp only [rescaleStepBoxUnion, if_neg hi]
      exact ⟨h1, le_rfl, by omega, fun h ↦ absurd rfl h⟩

/-- Every listed tower-stage modulus is large enough for the inflated capacity bound with four auxiliary modulus factors. -/
theorem inflated_capacity_le_stage_modulus {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (ceilingPrimePower P x : ℝ) ≤ (β * T) ^ 4) (hIntegrandFormula : 1 ≤ ceilingPrimePower P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (ceilingPrimePower P x : ℝ) ^ 4 ≤ (roundedStageModulus P x n qα j : ℝ) := by
  have hRequiredSideCondition : (0 : ℝ) ≤ ceilingPrimePower P x := Nat.cast_nonneg _
  have hGrowthLowerBound : (0 : ℝ) < ceilingPrimePower P x := by exact_mod_cast hIntegrandFormula
  have hGeodesicComparison : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := inflated_capacity_add_pow_le_modulus (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT hRequiredSideCondition hG (by omega) (by omega) hq
  have hb := (rounded_modulus_scaled_bounds P x n qα j).2
  have hs : (roundingBlockSize P x n : ℝ) = (ceilingPrimePower P x : ℝ) ^ (n + 3) := by rw [roundingBlockSize, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (ceilingPrimePower P x : ℝ) ^ 4 * (ceilingPrimePower P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (ceilingPrimePower P x : ℝ) ^ (4 + j) := by ring
  have e2 : (ceilingPrimePower P x : ℝ) ^ (n + 3) * (ceilingPrimePower P x : ℝ) ^ j = (ceilingPrimePower P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos hGrowthLowerBound j)
  rw [e1]
  linarith

/-- The trimmed modulus exceeds the inflated digit capacity, and the original modulus dominates the power needed for all tower stages. -/
theorem tower_trimmed_modulus_bounds {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (ceilingPrimePower P x : ℝ) ≤ (β * T) ^ 4) (hIntegrandFormula : 1 ≤ ceilingPrimePower P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (roundingBlockSize P x n * ceilingPrimePower P x ^ n) : ℕ) : ℝ) ∧
      roundingBlockSize P x n * ceilingPrimePower P x ^ (2 * n + 1) ≤ qα := by
  have hRequiredSideCondition : (0 : ℝ) ≤ ceilingPrimePower P x := Nat.cast_nonneg _
  have hGrowthLowerBound : (0 : ℝ) < ceilingPrimePower P x := by exact_mod_cast hIntegrandFormula
  have hGeodesicComparison : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((roundingBlockSize P x n * ceilingPrimePower P x ^ n : ℕ) : ℝ) = (ceilingPrimePower P x : ℝ) ^ (2 * n + 3) := by
    rw [roundingBlockSize]; push_cast; ring
  have hDRealPos : 0 < roundingBlockSize P x n * ceilingPrimePower P x ^ n := by
    unfold roundingBlockSize; positivity
  have hlt' : (qα : ℝ) < ((roundingBlockSize P x n * ceilingPrimePower P x ^ n : ℕ) : ℝ) *
      (((qα / (roundingBlockSize P x n * ceilingPrimePower P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ qα hDRealPos
  rw [hD] at hlt'
  have hnum := inflated_capacity_add_pow_le_modulus (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT hRequiredSideCondition hG (by omega) (by omega) hq
  have hNormNonzeroOrSign : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF := by positivity
  have hAuxModulusOddPowerPos : 0 < (ceilingPrimePower P x : ℝ) ^ (2 * n + 3) := pow_pos hGrowthLowerBound _
  refine ⟨lt_of_mul_lt_mul_right (a := (ceilingPrimePower P x : ℝ) ^ (2 * n + 3)) ?_ hAuxModulusOddPowerPos.le, ?_⟩
  · nlinarith
  · have hInflatedCapacityPlusMarginLe := inflated_capacity_add_pow_le_modulus (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT hRequiredSideCondition hG (by omega) (by omega) hq
    have hr : ((roundingBlockSize P x n * ceilingPrimePower P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [roundingBlockSize]; push_cast
      have hFirstDerivedBound : (ceilingPrimePower P x : ℝ) ^ (n + 3) * (ceilingPrimePower P x : ℝ) ^ (2 * n + 1) =
          (ceilingPrimePower P x : ℝ) ^ (3 * n + 4) := by ring
      rw [hFirstDerivedBound]; simp only [pow_zero, mul_one] at hInflatedCapacityPlusMarginLe; linarith
    exact_mod_cast hr

end TowerStageArithmetic

/-- For sufficiently large exponents, each indicated tower-stage modulus satisfies the local admissibility condition. -/
theorem exists_admissible_tower_stage_moduli : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).IsStrongFrobeniusModulus (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  refine fun c₂ cF ↦ ⟨30 * cF + 60, fun c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC U p hp α j ↦ ?_⟩
  have hj := j.isLt
  have hOneLeScale := (ResidueTowerBounds.capacity_basis_and_scale_bounds hC).1
  obtain ⟨-, -, hT, hPointwiseApproximationBound, hIntegrandFormula⟩ := TowerStageArithmetic.tower_modulus_base_bounds (U.ctx p hp) hOneLeScale (U.context_rounding_parameter_eq p hp)
  have hN : frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      roundedStageModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨hSideCondition, -, log_node_abs_le_sq⟩ := (U.stage_profiles_admissible p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, hCardNatPos, hYStrict, hTargetNonzero, -⟩ := (U.ctx p hp).projective_scale_parameters_eq
  obtain ⟨⟨-, hn2, -, hSecondLowerBound, hTermwiseComparison⟩, -⟩ := U.inner
  refine ⟨hSideCondition, ?_, ?_, log_node_abs_le_sq⟩
  · rw [U.context_rounding_parameter_eq p hp, hN]
    unfold roundedStageModulus roundingBlockSize
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [hCardNatPos, hYStrict, hTargetNonzero, hn2, hSecondLowerBound, hTermwiseComparison, U.context_rounding_parameter_eq p hp, hN, Real.rpow_natCast]
    exact TowerStageArithmetic.inflated_capacity_le_stage_modulus (by linarith [sc.seven_le_upperY]) hOneLeScale hT hPointwiseApproximationBound hIntegrandFormula sc.one_le_digit_depth hc (by omega) (hC.side α)

/-- For sufficiently large exponents, successive tower moduli satisfy the required separation bound at each selected place. -/
theorem exists_tower_successive_modulus_gap : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ j α) := by
  refine fun _ _ ↦ ⟨0, fun c _ w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj ↦ ?_⟩
  rw [U.context_rounding_parameter_eq p hp, TowerStageArithmetic.stage_modulus_eq_of_positive_index (j := j + 1) g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simpa [frobeniusStageIndex, frobeniusStageModulus] using (rounded_modulus_scaled_bounds (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) 1).1
  · rw [TowerStageArithmetic.stage_modulus_eq_of_positive_index g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)]
    exact rounded_modulus_succ_mul_le _ _ _ _ _

/-- For sufficiently large exponents, the initial and terminal tower moduli satisfy the endpoint comparison estimates. -/
theorem exists_tower_endpoint_modulus_bounds : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := roundingBlockSize (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
        let ω := successorBlockModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n
        let middleStageModulusReal := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ sc.n α)
        let Nf := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (frobeniusStageIndex ⟨p, hp⟩ (2 * sc.n + 1) α)
        liftedRationalPrime p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ middleStageModulusReal ∧ s₀ ∣ Nf ∧ (U.ctx p hp).IsFrobeniusModulus middleStageModulusReal ∧ (U.ctx p hp).IsFrobeniusModulus Nf ∧
          (U.ctx p hp).IsFrobeniusModulus (middleStageModulusReal / s₀) ∧ middleStageModulusReal / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ middleStageModulusReal := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  let P := liftedRationalPrime p
  let x := frobeniusRoundingThreshold g sc.T
  let n := sc.n
  let r := ceilingPrimePower P x
  let B := roundingBlockSize P x n
  let stage := roundedStageModulus P x n (q α)
  let quotient := fun j ↦ q α / (B * r ^ j)
  have hstage (j : ℕ) : stage j = B * quotient j := rfl
  have hn := sc.one_le_digit_depth
  have hβ :=
    (ResidueTowerBounds.capacity_basis_and_scale_bounds hC).1
  obtain ⟨hp2, hx, hT, hr4, hr⟩ :=
    TowerStageArithmetic.tower_modulus_base_bounds (U.ctx p hp) hβ (U.context_rounding_parameter_eq p hp)
  have hB : 0 < B := pow_pos hr _
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_upperY]
  have eqStage {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ 2 * n + 1) :
      frobeniusStageModulus (Ps := Ps) g sc.T n q (frobeniusStageIndex ⟨p, hp⟩ j α) = stage j :=
    TowerStageArithmetic.stage_modulus_eq_of_positive_index g sc.T n q ⟨p, hp⟩ α hj hjn
  have hm := eqStage hn (by omega)
  have hf := eqStage (j := 2 * n + 1) (by omega) le_rfl
  have hSp := (U.stage_profiles_admissible p hp).2 (frobeniusStageIndex ⟨p, hp⟩ n α)
  have hFp := (U.stage_profiles_admissible p hp).2 (frobeniusStageIndex ⟨p, hp⟩ (2 * n + 1) α)
  rw [hm] at hSp
  rw [hf] at hFp
  rw [hm, hf, U.context_rounding_parameter_eq p hp]
  have hLocal : stage n / B = quotient n := by rw [hstage, Nat.mul_div_cancel_left _ hB]
  obtain ⟨hcap, hden⟩ := TowerStageArithmetic.tower_trimmed_modulus_bounds hY hβ hT hr4 hr hn hc (hC.side α)
  obtain ⟨-, hcard, hYeq, hTeq, -⟩ := (U.ctx p hp).projective_scale_parameters_eq
  obtain ⟨⟨-, hn2, -, hbase, hdepth⟩, -⟩ := U.inner
  obtain ⟨hd, hs, hrd⟩ := rounded_moduli_divisibility P x n (q α) n
  refine ⟨(ceiling_prime_power_bounds hp2 hx).2.2.trans hrd, hs, hd,
    (rounded_moduli_divisibility P x n (q α) (2 * n + 1)).1, hSp, hFp, ?_, ?_, ?_⟩
  · rw [hLocal]
    have ha : (0 : ℝ) ≤ sc.Y ^ n * (g.β * sc.T ^ 30) ^ cF := by positivity
    have ha0 := ha.trans_lt hcap
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [hcard, hYeq, hTeq, hn2, hbase, hdepth, Real.rpow_natCast]
      exact hcap.le
    · have hle : (quotient n : ℝ) ≤ (stage n : ℝ) := by
        exact_mod_cast (show quotient n ≤ stage n by rw [hstage]; exact Nat.le_mul_of_pos_left _ hB)
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)).trans hSp.2.2
  · change stage n / B * r ≤ 2 * stage (2 * n + 1)
    rw [hLocal]
    let j := 2 * n + 1
    have hq : 0 < quotient j := Nat.div_pos hden (Nat.mul_pos hB (pow_pos hr _))
    have hab : quotient n / r ^ (n + 1) = quotient j := by
      unfold quotient j
      rw [Nat.div_div_eq_div_mul]
      congr 1
      ring
    have hlt := Nat.lt_mul_div_succ (quotient n) (pow_pos hr (n + 1))
    rw [hab] at hlt
    calc quotient n * r ≤ r ^ (n + 1) * (quotient j + 1) * r := Nat.mul_le_mul_right _ hlt.le
      _ = r ^ (n + 2) * (quotient j + 1) := by ring
      _ ≤ r ^ (n + 3) * (2 * quotient j) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hr (by omega)) (by omega)
      _ = 2 * stage j := by rw [hstage]; change _ = 2 * (r ^ (n + 3) * quotient j); ring
  · refine (rounded_modulus_succ_mul_le P x n (q α) (2 * n)).trans ?_
    change stage (2 * n) ≤ stage n
    rw [hstage, hstage]
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))) (Nat.mul_pos hB (pow_pos hr _)))

/-- For a nontrivial automorphism and sufficiently large exponents, the tower profiles satisfy the step-window conditions along the first stages. -/
theorem exists_tower_step_window_threshold : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ j α) (frobeniusStageIndex ⟨p, hp⟩ (j + 1) α) σ g.β (scaledGridLevel g (shearSplitIndex g (iA α) (liftedRationalPrime p)))) ∧
        IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ sc.n α) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1) α) 1 (scaledGridLevel g (iA α)) (scaledGridLevel g (tileEnd α)) ∧
        ∀ r < sc.n, IsProfileDropAtAutomorphism (g := extendScaleGrid g sc.T) (frobeniusStageProfile g σ sc.n iA tileEnd S)
          (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 1 + r) α) (frobeniusStageIndex ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (scaledGridLevel g (shearSplitIndex g (iA α) (liftedRationalPrime p))) (scaledGridLevel g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  refine ⟨fun j hj ↦ ?_, ?_, fun r hr ↦ ?_⟩
  · exact TowerStageArithmetic.rescaled_step_window_of_stage_profiles hσ (by omega) (by omega) (shear_path_low_step_drop g hσ sc.n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p)) (S α) hj)
  · exact TowerStageArithmetic.rescaled_step_window_of_stage_profiles hσ (by omega) (by omega) (shear_path_anchor_step_drop g hσ sc.n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p)) (S α) (hC.depth α))
  · exact TowerStageArithmetic.rescaled_step_window_of_stage_profiles hσ (by omega) (by omega) (shear_path_high_step_drop g hσ sc.n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p)) (S α) (hC.below α) hr)
end

namespace ResidueDegreeFacts

theorem one_le_residue_degree (p : LiftedFiltration L) : 1 ≤ liftedResidueDegree p := (residue_degree_pos_and_card p).1

end ResidueDegreeFacts

section

open PolynomialFiltrations


namespace FrobeniusNormBounds

theorem binary_box_profile_eq_zero_or_one g iA Q m μ :
    residueWindowProfile g iA Q m μ = 0 ∨ residueWindowProfile g iA Q m μ = 1 := by
  unfold residueWindowProfile IsScaledIntegral.intervalBlockDigitProfile
  split_ifs with hm
  · by_cases h : iA + 1 ≤ residueWindowEnd g iA Q
    · let I := Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((residueWindowEnd g iA Q : ℝ) * g.η))
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (residueWindowEnd g iA Q),
          (g.encodedInput i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          I.indicator (fun _ ↦ (1 : ℝ)) μ := by
        simpa only [NNReal.coe_sum, NNReal.coe_indicator, Pi.one_apply, NNReal.coe_one] using
          TiledWindowSupport.sum_grid_cell_indicator_eq_Ioc g h μ
      rcases Set.indicator_eq_zero_or_self I (fun _ ↦ (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end FrobeniusNormBounds

end

namespace CoordinatePatching

/-- Uses the replacement modulus on the selected finite set and the original modulus on its complement. -/
def patchModuli {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) α :=
  if α ∈ S then N' α else N α

instance patchModuli.patched_modulus_ne_zero {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (patchModuli S N N' α) :=
  ⟨by unfold patchModuli; split_ifs <;> exact NeZero.ne _⟩

/-- Patches the modular samples on a finite set of indices, with the dependent types determined by the patched moduli. -/
def patchModularSamples (w : ShuktaAnalyticData L) {κ : Type} [DecidableEq κ] S {N N' : κ → ℕ}
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) :
    ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (patchModuli S N N' α) :=
  fun α ↦ if h : α ∈ S then cast (by simp [patchModuli, h]) (Y' α) else cast (by simp [patchModuli, h]) (Y α)

/-- Subtracts the lifted auxiliary sample from the selected modular sample and reduces back to its original modulus. -/
def subtractAuxiliarySample (w : ShuktaAnalyticData L) {κ ν : Type} {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) α :=
  w.translateBasisVariable 1 (X (pos α)) fun o ↦ -w.liftBasisVariable 1 (W α) o

end CoordinatePatching

namespace FrobeniusComparisonData.ComparisonPlacedProfiles

variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

/-- Injectively placing the context's binary profiles yields admissible weights whenever every coordinate modulus is admissible. -/
theorem admissible_injectively_placed_profiles (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {ν} (coordinateModuli : ν → ℕ) (hQ : ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ))
    pos (hpos : Function.Injective pos) :
    K.AreFrobeniusProfilesAdmissible coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ fun α ↦ residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) := by
  classical
  have hP : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hQHeightPos : (1 : ℝ) ≤ inverseFrobeniusExponent p := one_le_pow₀ hP
  have hVanishing : IsBoundedDecreasingDigitProfile sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsLogGridStepProfile (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
      ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ zero_le_one⟩
  refine ⟨fun i ↦ ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles]
  split_ifs with h
  · by_cases hx : ∃ α, pos α = x
    · obtain ⟨α, rfl⟩ := hx
      rw [hpos.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := residue_window_profile_bounds g (K.iA α) hQHeightPos
      exact ⟨⟨hm, hb, hd, fun m hm' ↦ hz m (le_trans sc.one_le_digit_depth hm')⟩,
        FrobeniusPrimeConstruction.interval_profile_on_grid_of_end_le g (K.residue_window_end_le_grid α), hle⟩
    · rw [Function.extend_apply' _ _ _ hx]
      exact hVanishing
  · exact hVanishing

end FrobeniusComparisonData.ComparisonPlacedProfiles

namespace FrobeniusComparisonData.PlacedProfileSwap

open scoped Classical in
/-- Updating an injective placement to a fresh target is equivalent to swapping the source and target weight indices at the selected automorphism. -/
theorem placed_profile_update_eq_comp_swap {κ ν} (pos : κ → ν) (hpos : Function.Injective pos) α₀ x y
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) componentProfiles :
    ShuktaAnalyticData.extendSingleAutomorphismProfiles (Function.update pos α₀ y) σ componentProfiles = ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ componentProfiles ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hplace : Function.update pos α₀ y = Equiv.swap x y ∘ pos := by
    funext i
    by_cases hi : i = α₀
    · subst i
      simp [hx]
    · have hxi : pos i ≠ x := fun h ↦ hi (hpos (h.trans hx.symm))
      have hyi := fun h ↦ hy ⟨i, h⟩
      rw [Function.update_of_ne hi, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxi hyi]
  funext ⟨γ, τ⟩
  by_cases hτ : τ = σ
  · subst τ
    have hpair : Equiv.swap (x, σ) (y, σ) (γ, σ) = (Equiv.swap x y γ, σ) := by
      simp only [Equiv.swap_apply_def, Prod.mk.injEq, and_true]
      split_ifs <;> rfl
    simp only [Function.comp_apply, hpair, ShuktaAnalyticData.extendSingleAutomorphismProfiles, ite_true, hplace]
    rw [hpos.extend_comp (Equiv.swap x y).injective,
      show (0 : ν → ℕ → ℝ → ℝ≥0) ∘ ⇑(Equiv.swap x y) = 0 by funext i m μ; simp]
    simpa only [Equiv.swap_apply_self] using
      (Equiv.swap x y).injective.extend_apply (Function.extend pos componentProfiles 0) 0 (Equiv.swap x y γ)
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hτ (congrArg Prod.snd h))
      (fun h ↦ hτ (congrArg Prod.snd h))]
    simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, if_neg hτ]

end FrobeniusComparisonData.PlacedProfileSwap

namespace ResiduePreservingResampling

/-- Constructs two auxiliary moduli with the divisibility, capacity, ratio, and logarithmic bounds needed to resample the selected coordinate. -/
theorem exists_resampling_moduli_with_bounds {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (hc : 1 ≤ c₂) {N}
    (hN : K.IsStrongFrobeniusModulus N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.IsFrobeniusModulus N₁ ∧ K.IsFrobeniusModulus ρ ∧ K.IsFrobeniusModulus (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.fieldConstant * ((w.fieldConstant * (liftedRationalPrime p : ℕ)) * (w.fieldConstant * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.fieldConstant * (liftedRationalPrime p : ℕ)) ≤ sc.T ^ 2 := by
  obtain ⟨⟨⟨-, hτ⟩, -, -, hTβ, hlo, -, -, -, -⟩, -⟩ := K.scale_capacity_bound
  obtain ⟨-, hn, hYe, hTe, -⟩ := K.projective_scale_parameters_eq
  obtain ⟨hN0, hdvd, hAN, hlogN⟩ := hN
  rw [hYe, hn, hTe] at hAN
  have hT := K.T_eq
  have hC := K.outer_scale_ge_hundred
  have hT1 := sc.hundred_le_scale
  have hβ0 := g.base_scale_pos
  have hfc0 := w.uniform_field_degree_estimates.hundred
  have hβT : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hTβ
  have hβT1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hCT : comparisonBase ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hβC : 100 * 100 ≤ g.β * comparisonBase := mul_le_mul (hT1.trans hβT) hC (by norm_num) hβ0.le
  obtain ⟨P0, hP0⟩ := sc.primeSupport_nonempty
  have hlogβ := (Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_left hCT hβ0.le).trans ((le_self_pow₀ hβT1 (by omega)).trans
    (hlo.trans ((sc.has_bounded_filtration_support P0 hP0).1.trans (sc.has_bounded_filtration_support P0 hP0).2))))).trans sc.log_upperY_le_scaleT
  have h43 : 4 * comparisonBase ^ 3 ≤ g.β := by
    linarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ comparisonBase by linarith) (show 4 ≤ 30 by norm_num), mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ comparisonBase ^ 3 by positivity)]
  let R := K.Γ
  let r := (R : ℝ)
  have hτr : 4 * comparisonBase ^ 6 ≤ sc.τ * r := by
    linarith [mul_le_mul_of_nonneg_left K.cube_scale_le_rounding_parameter sc.mismatch_tolerance_pos.le, mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hβ0).1 hτ) (by positivity : (0 : ℝ) ≤ g.β ^ 2 * comparisonBase ^ 3),
      mul_le_mul_of_nonneg_right h43 (by positivity : (0 : ℝ) ≤ comparisonBase ^ 3), mul_le_mul_of_nonneg_right (show 1 ≤ g.β by linarith) (by positivity : (0 : ℝ) ≤ g.β * comparisonBase ^ 3)]
  have hp : (liftedRationalPrime p : ℝ) ≤ comparisonBase := (le_self_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le) w.card_basis_index_pos.ne').trans K.prime_pow_basis_card_le_scale
  have hfc : w.fieldConstant ≤ comparisonBase := by linarith [K.prime_gt_field_complexity]
  have hd : (Fintype.card w.D : ℝ) ≤ comparisonBase := w.card_basis_index_le_field_constant.trans hfc
  generalize hA : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at hAN
  have hA1 : 1 ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY) (Real.one_le_rpow hβT1 (Nat.cast_nonneg _))
  have hr2 : 2 ≤ r := le_trans (by linarith) ((le_self_pow₀ (by linarith) (by norm_num)).trans K.cube_scale_le_rounding_parameter)
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := Nat.cast_pos.mp hr0
  have hN4 : r ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans hAN
  have hM (M : ℕ) (h0 : 0 < M) (hAM : A ≤ M) (hMN : M ≤ N) : K.IsFrobeniusModulus M :=
    ⟨h0.ne', by rwa [hYe, hn, hTe, hA], hlogN.trans' (by gcongr <;> exact_mod_cast hMN)⟩
  have rb (e : ℕ) : r ^ e * (N / R ^ e : ℕ) ≤ N ∧ N < r ^ e * ((N / R ^ e : ℕ) + 1) := by
    dsimp only [r]
    exact ⟨by exact_mod_cast Nat.mul_div_le N (R ^ e), by exact_mod_cast Nat.lt_mul_div_succ N (pow_pos hR0 e)⟩
  let q3 := N / R ^ 3
  let q4 := N / R ^ 4
  obtain ⟨h3lo, h3hi⟩ := rb 3
  obtain ⟨h4lo, h4hi⟩ := rb 4
  have hq4 : 0 < q4 := Nat.div_pos (by exact_mod_cast (show (R : ℝ) ^ 4 ≤ N from hN4)) (pow_pos hR0 _)
  have hq41 : (1 : ℝ) ≤ q4 := by exact_mod_cast hq4
  have hr34 := pow_le_pow_right₀ hr1 (show 3 ≤ 4 by norm_num)
  have hr24 := pow_le_pow_right₀ hr1 (show 2 ≤ 4 by norm_num)
  have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (R : ℝ) ^ 2 * (q3 + 1) ≤ N := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right hr2 hN0']) hr0
  have hAρ : A ≤ r ^ 2 * q4 := by linarith [lt_of_mul_lt_mul_left (by linarith : r ^ 4 * A < r ^ 4 * (q4 + 1)) (by positivity), mul_le_mul_of_nonneg_right (hr2.trans (le_self_pow₀ hr1 (show 2 ≠ 0 by norm_num))) (show (0 : ℝ) ≤ q4 by positivity)]
  have hq43' : (R : ℝ) ^ 2 * q4 * R ≤ (R : ℝ) ^ 2 * (q3 + 1) := by
    linarith [mul_le_mul_of_nonneg_left (lt_of_mul_lt_mul_left (by linarith : r ^ 3 * (r * q4) < r ^ 3 * (q3 + 1)) (by positivity)).le (sq_nonneg r)]
  have hs0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd) (pow_pos hR0 2)
  refine ⟨R ^ 2 * (q3 + 1), R ^ 2 * q4, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, by exact_mod_cast (show (1 : ℝ) < R by linarith), hs0,
    Nat.div_pos (Nat.le_mul_of_pos_right _ q3.succ_pos) (pow_pos hR0 2), by exact_mod_cast hN1,
    hM _ (by positivity) (by push_cast; linarith [le_mul_of_one_le_right (show (0 : ℝ) ≤ r ^ 2 * q4 by positivity) hr1]) (by exact_mod_cast hN1),
    hM _ (by positivity) (by push_cast; exact hAρ) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR0 (by norm_num))).trans (Nat.mul_div_le N _)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hM _ hs0 ?_ (Nat.div_le_self _ _)
    rw [Nat.cast_div hdvd (by exact_mod_cast (pow_pos hR0 2).ne'), le_div_iff₀ (by exact_mod_cast pow_pos hR0 2)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hr24 (show 0 ≤ A by linarith)]
  · have h : ((N / R ^ 2 : ℕ) : ℝ) * R ^ 2 = N := by exact_mod_cast Nat.div_mul_cancel hdvd
    exact_mod_cast (show ((N / R ^ 2 : ℕ) : ℝ) * R ≤ 2 * ((R : ℝ) ^ 2 * (q3 + 1)) from le_of_mul_le_mul_left (by linarith) hr0)
  · exact (by exact_mod_cast hq43' : R ^ 2 * q4 * R ≤ _).trans (Nat.le_mul_of_pos_left _ two_pos)
  · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN0)]
    push_cast
    have h8 : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * r := by
      nlinarith only [hτr, hd, hC, pow_le_pow_right₀ (show (1 : ℝ) ≤ comparisonBase by linarith) (show 2 ≤ 6 by norm_num)]
    refine le_of_mul_le_mul_left ?_ hr0
    linarith [mul_le_mul_of_nonneg_left (show r ^ 3 * (q3 + 1) ≤ 2 * N by linarith) (Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)), mul_le_mul_of_nonneg_right h8 hN0']
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    have hP : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.fieldConstant ^ 3 * (liftedRationalPrime p : ℕ) ≤ comparisonBase ^ 6 :=
      calc _ ≤ comparisonBase * comparisonBase * comparisonBase ^ 3 * comparisonBase := by gcongr
        _ = comparisonBase ^ 6 := by ring
    refine le_of_mul_le_mul_left ?_ hr0
    linarith [mul_le_mul_of_nonneg_left hq43' (show (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * Fintype.card w.D * w.fieldConstant ^ 3 * (liftedRationalPrime p : ℕ) by positivity),
      mul_le_mul_of_nonneg_right hP (show (0 : ℝ) ≤ r ^ 2 * (q3 + 1) by positivity), mul_le_mul_of_nonneg_right hτr (show (0 : ℝ) ≤ r ^ 2 * (q3 + 1) by positivity)]
  · rw [show ∀ m : ℕ, NumberField.house (((m : 𝓞 L) : L)) = m from fun m ↦ by simpa using NumberField.house_intCast (K := L) (m : ℤ)]
    push_cast
    refine (Real.log_le_log (by positivity) (show 1 + r ^ 2 ≤ (g.β * comparisonBase) ^ 12 by
      linarith [pow_le_pow_left₀ hr0.le K.rounding_parameter_le_fourth_pow 3, mul_le_mul_of_nonneg_right hr2 (sq_nonneg r), one_le_pow₀ (n := 2) hr1])).trans ?_
    rw [Real.log_pow]
    push_cast
    nlinarith only [hlogβ, hT1]
  · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [mul_le_mul hfc hp (by positivity) (by linarith), mul_le_mul hCT hCT (by linarith) (by linarith)])

end ResiduePreservingResampling

namespace ResidueParameterLog

variable {w : ShuktaAnalyticData L} {c c₂ cF : ℕ} {sc : DigitApproximationScales} {g} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
  {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}

open Classical in
/-- The residue parameter is at least one, and the logarithm of the residue quotient size splits into its logarithm plus the logarithm of the prime. -/
theorem log_residue_card_eq_log_parameter_add p :
    1 ≤ inverseFrobeniusExponent p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (inverseFrobeniusExponent p) + Real.log (liftedRationalPrime p : ℝ) := by
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card p
  have hp : (1 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast p.1.P.2.one_lt.le
  have hp0 : (0 : ℝ) < liftedRationalPrime p := by linarith
  refine ⟨one_le_pow₀ hp, ?_⟩
  rw [hcard, inverseFrobeniusExponent, ← Real.log_mul (pow_pos hp0 _).ne' hp0.ne',
    ← pow_succ, Nat.sub_add_cancel hf]
  push_cast
  rfl

end ResidueParameterLog

namespace FrobeniusShiftStep.FrobeniusScaling

/-- The nonnegative prime power scaling the iterated Frobenius pullback. -/
def frobeniusFactorNNReal (p : LiftedFiltration L) := (((p.1.P : ℕ) ^ (liftedResidueDegree p - 1) : ℕ) : ℝ≥0)

theorem coe_frobenius_factor_nnreal (p : LiftedFiltration L) : (frobeniusFactorNNReal p : ℝ) = inverseFrobeniusExponent p := by
  simp [frobeniusFactorNNReal, inverseFrobeniusExponent, liftedRationalPrime]

theorem one_le_frobenius_factor (p : LiftedFiltration L) : 1 ≤ inverseFrobeniusExponent p := (ResidueParameterLog.log_residue_card_eq_log_parameter_add p).1

theorem smul_box_eq_zero_of_box_eq_zero {L' : Type} [NormalizedCompleteValuedLattice L'] {x x' : ValuedFiltration L'} (h : ValuedFiltration.IsOppositeFiltration x x') (t : ℝ≥0) :
    ValuedFiltration.IsOppositeFiltration (t • x) (t • x') := by
  unfold ValuedFiltration.IsOppositeFiltration at *
  rw [← smul_box_distrib, h, smul_cone_origin]

theorem is_split_along_smul {L' : Type} [NormalizedCompleteValuedLattice L'] {x x' z : ValuedFiltration L'} (h : ValuedFiltration.IsSplitAlongFiltration x x' z) (t : ℝ≥0) :
    ValuedFiltration.IsSplitAlongFiltration (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold ValuedFiltration.IsSplitElement at *
  rw [cone_pairing_smul_right, cone_pairing_smul_right, ← mul_add, h', mul_zero]

end FrobeniusShiftStep.FrobeniusScaling

namespace LevelSystemEstimates

open Classical in
/-- Establishes a pairing estimate for level systems once the scale exponent is sufficiently large. -/
theorem exists_level_system_pairing_estimate (hH : HasStepDigitPatternLifts L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero;
      (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 :=
  fun _ _ ↦ ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h U ↦ ResidueTowerBounds.tower_bounds h U⟩

end LevelSystemEstimates

namespace PatchedFamilyEstimates

open CoordinatePatching

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem pos_of_dvd_nonzero_modulus {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_dvd_of_pos hs (NeZero.pos M)

private theorem recombined_coordinate_val {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : modularBasisCoordinates D N)
    (r : modularBasisCoordinates D (N₁ / s)) (j : D) : (randomizedRadixResidue s x r j).val = (x j).val % s + s * (r j).val := by
  have h1 := Nat.mul_le_mul_left s (r j).val_lt
  rw [Nat.mul_div_cancel' hs₁, Nat.mul_succ] at h1
  have h2 := Nat.mod_lt (x j).val (pos_of_dvd_nonzero_modulus hs₁)
  exact ZMod.val_natCast_of_lt (by omega)

/-- Recombining residue and quotient coordinates gives a bijection when both moduli share the specified divisor. -/
private theorem bijective_residue_recombination {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : modularBasisCoordinates D N × modularBasisCoordinates D (N₁ / s) ↦ (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2) := by
  have hs0 := pos_of_dvd_nonzero_modulus hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := fun j ↦ by
      simpa only [radix_residue_val_mod_eq hs hs₁] using congrArg (fun y ↦ (y j).val % s) h1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y ↦ (y j).val) h1
      simp only [recombined_coordinate_val hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hOrderOrSquareRelation := funext hr
    subst hOrderOrSquareRelation
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [randomizedRadixQuotient, sub_left_inj] at e2
      have hb : ∀ y : modularBasisCoordinates D N, (y j).val / s < N / s := fun y ↦
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have hDualPairEq := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at hDualPairEq
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, hDualPairEq]
    exact Prod.ext (funext hx) rfl
  · simp only [modularBasisCoordinates, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, ← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]

/-- Recombines the residue and quotient at each coordinate. -/
private def recombinationEquiv {ι : Type} (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :=
  (Equiv.arrowProdEquivProdArrow ι _ _).symm.trans
    ((Equiv.piCongrRight fun i ↦ Equiv.ofBijective _ (bijective_residue_recombination (D := D) (hs i).1 (hs i).2)).trans
      (Equiv.arrowProdEquivProdArrow ι _ _))

end PatchedFamilyEstimates

namespace PatchedFamilyEstimates

open CoordinatePatching


theorem cast_modular_sample_apply {D : Type} [Fintype D] {a b} hab (h : (DigitSampleSpace → modularBasisCoordinates D a) = (DigitSampleSpace → modularBasisCoordinates D b))
    f o : cast h f o = cast (congrArg (modularBasisCoordinates D) hab) (f o) := by
  subst hab; rfl

/-- The equivalence splitting mixed modular coordinates into the selected indices and their complement. -/
def mixedCoordinatesEquiv {D κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, modularBasisCoordinates D (patchModuli S N N' α)) ≃ ((a : {α // α ∈ S}) → modularBasisCoordinates D (N' a)) × ((a : {α // α ∉ S}) → modularBasisCoordinates D (N a)) where
  toFun f := (fun a ↦ cast (by simp [patchModuli, a.2]) (f a), fun a ↦ cast (by simp [patchModuli, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [patchModuli, h]) (p.1 ⟨α, h⟩) else cast (by simp [patchModuli, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext a <;> simp [a.2, cast_cast]

/-- The mixed coordinate family is obtained by applying the inverse splitting equivalence to the restricted families. -/
theorem mixed_coordinates_eq_split_symm (w : ShuktaAnalyticData L) {κ : Type} [DecidableEq κ] S {N N' : κ → ℕ}
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)) :
    (fun o α ↦ patchModularSamples w S Y Y' α o) =
      fun o ↦ (mixedCoordinatesEquiv S N N').symm ((fun (a : {α // α ∈ S}) ↦ Y' a o), fun (a : {α // α ∉ S}) ↦ Y a o) := by
  funext o α
  by_cases h : α ∈ S <;> simp only [patchModularSamples, h, ↓reduceDIte, mixedCoordinatesEquiv, Equiv.coe_fn_symm_mk] <;>
    exact cast_modular_sample_apply (by simp [patchModuli, h]) _ _ _

end PatchedFamilyEstimates

namespace CoordinatePatching

open Shukta.DigitFiltrations.DigitProbabilityLemmas


/-- Constructs uniform replacement samples and quotient coordinates with uniform mixed families and an explicit probability bound for failed lift identities. -/
theorem exists_uniform_shift_coupling (w : ShuktaAnalyticData L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos rankProfile : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective rankProfile) (hdisj : ∀ α β, pos α ≠ rankProfile β) (s : ℕ)
    (hs : ∀ α, s ∣ coordinateModuli (pos α) ∧ s ∣ coordinateModuli (rankProfile α)) [∀ α, NeZero (coordinateModuli (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) (hInputSideIndep : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o)))) (hShiftDivisorDvdOmega : s ∣ ω) :
    ∃ (X₀ : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli (rankProfile α))) (Z : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli (pos α) / s)),
      IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), fun α ↦ X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        IsLocallyUniform (fun o ↦ ((fun α ↦ patchModularSamples w S X₀ (subtractAuxiliarySample w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, IsLocallyUniform (fun o α ↦ patchModularSamples w S X₀ (subtractAuxiliarySample w X pos W) α o)) ∧
      ∀ α, uniformEventProb (fun o ↦ w.liftBasisVariable 1 (subtractAuxiliarySample w X pos W α) o ≠ w.liftBasisVariable 1 (X₀ α) o + (s : 𝓞 L) * w.liftBasisVariable 1 (Z α) o) ≤
        Fintype.card w.D * (coordinateModuli (rankProfile α) : ℝ) / coordinateModuli (pos α) := by
  classical
  have : ∀ α, NeZero (coordinateModuli (rankProfile α) / s) := fun α ↦
    ⟨(Nat.div_ne_zero_iff_of_dvd (hs α).2).2 ⟨NeZero.ne _, ne_zero_of_dvd_ne_zero (NeZero.ne _) (hs α).2⟩⟩
  obtain ⟨hSeqDefectEq, hAuxiliaryLiftBound, hXFamilyIndepW⟩ := (locally_uniform_pair_iff (E := fun o γ ↦ X γ o) (E' := fun o α ↦ W α o)).mp hInputSideIndep
  obtain ⟨auxiliarySlotCount, hEventualFamilyBound, hRepresentativeProperty⟩ := exists_uniform_indep_of_local (∀ α, modularBasisCoordinates w.D (coordinateModuli (rankProfile α) / s))
    (Z := commonRefinement (fun o γ ↦ X γ o) (fun o α ↦ W α o)) hInputSideIndep.1
  have hTR : IsLocallyUniform (commonRefinement (fun o α ↦ subtractAuxiliarySample w X pos W α o) auxiliarySlotCount) :=
    (Indep.shearTransform (locally_uniform_pair_iff.mpr ⟨PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos hpos X hSeqDefectEq,
    hEventualFamilyBound, (hRepresentativeProperty.mono (determined_by_refl _) fun o o' h ↦ funext fun α ↦ congrFun (congrArg Prod.fst h) (pos α)).symm⟩)
      ((Indep.box_assoc_on_compatible_points hRepresentativeProperty hXFamilyIndepW).1.mono
      (fun _ _ h ↦ congrArg (fun p ↦ (fun α ↦ p.2 (pos α), p.1)) h) (determined_by_refl _)) (fun v ↦ Equiv.prodCongr
      (Equiv.addRight (fun α ↦ reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli (pos α)) (-(liftModularBasisVector (w.binaryFormBasisPolynomial 1) (v α))))) (Equiv.refl _))).1
  obtain ⟨hTimePowLeVolume, -, hShiftedFamilyIndepQuotient⟩ := locally_uniform_pair_iff.mp hTR
  let Y' := subtractAuxiliarySample w X pos W
  let Y := fun α o ↦ randomizedRadixResidue s (Y' α o) (auxiliarySlotCount o α)
  let Z := fun α o ↦ randomizedRadixQuotient s (Y' α o) (auxiliarySlotCount o α)
  have hUniformRestrictedShiftPair (S : Finset κ) : IsLocallyUniform (commonRefinement
      (commonRefinement (fun o (a : S) ↦ Y' a o) (fun o (a : {α // α ∉ S}) ↦ Y a o))
      (fun o (a : {α // α ∉ S}) ↦ Z a o)) :=
    locally_uniform_comp_equiv (locally_uniform_fst_of_pair (locally_uniform_comp_equiv hTR
      (((Equiv.piEquivPiSubtypeProd (· ∈ S) _).prodCongr (Equiv.piEquivPiSubtypeProd (· ∉ S) _)).trans (Equiv.prodAssoc _ _ _).symm)))
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (PatchedFamilyEstimates.recombinationEquiv (D := w.D) s
        (fun a : {α // α ∉ S} ↦ coordinateModuli (pos a)) (fun a ↦ coordinateModuli (rankProfile a)) fun a ↦ hs a)).trans (Equiv.prodAssoc _ _ _).symm))
  have hpatch (S : Finset κ) := PatchedFamilyEstimates.mixed_coordinates_eq_split_symm w S Y Y'
  let patchEquiv (S : Finset κ) := (PatchedFamilyEstimates.mixedCoordinatesEquiv (D := w.D) S
    (fun α ↦ coordinateModuli (rankProfile α)) (fun α ↦ coordinateModuli (pos α))).symm
  refine ⟨Y, Z, ?_, ?_, ?_, ?_⟩
  · refine locally_uniform_pair_iff.mpr ⟨hSeqDefectEq, locally_uniform_fst_of_pair (locally_uniform_comp_equiv hTR
      (PatchedFamilyEstimates.recombinationEquiv s (fun α ↦ coordinateModuli (pos α)) (fun α ↦ coordinateModuli (rankProfile α)) hs)),
      ((Indep.shearTransform (locally_uniform_pair_iff.mpr ⟨hAuxiliaryLiftBound, hEventualFamilyBound,
      (hRepresentativeProperty.mono (determined_by_refl _) (determined_by_pair_right _ _)).symm⟩) ((Indep.box_assoc_on_compatible_points (hRepresentativeProperty.mono (determined_by_refl _) fun _ _ h ↦ congrArg Prod.swap h)
        hXFamilyIndepW.symm).1.mono (fun _ _ h ↦ congrArg Prod.swap h) (determined_by_refl _)) (fun x ↦ Equiv.prodCongr
      (Equiv.subLeft (fun α j ↦ ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2.mono ?_ (determined_by_refl _)).symm⟩
    intro o o' h
    simp only [commonRefinement, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
      Prod.mk.injEq, funext_iff, Pi.sub_apply] at h
    funext α j
    have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := fun h y ↦ by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have e1 : ∀ o, (subtractAuxiliarySample w X pos W α o j).val % s =
        (ZMod.castHom hShiftDivisorDvdOmega (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := fun o ↦ by
      rw [show subtractAuxiliarySample w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (coordinateModuli (pos α))) by
        simp [subtractAuxiliarySample, translateModularCoords, reduceBasisCoords, basis_repr_lift_modular_vector, sub_eq_add_neg], key (hs α).1]
      congr 1
      simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [Y, Y', randomizedRadixResidue]
    rw [e1 o, e1 o', h.1 α j, h.2 α j]
  · intro S α₀ hα₀
    change IsLocallyUniform (commonRefinement (fun o α ↦ patchModularSamples w S Y Y' α o) _)
    rw [hpatch S]
    exact locally_uniform_comp_equiv ((hUniformRestrictedShiftPair S).comp (equal_fiber_sizes_of_surjective_add_hom
      ((AddMonoidHom.id _).prodMap (Pi.evalAddMonoidHom (fun a : {α // α ∉ S} ↦ modularBasisCoordinates w.D (coordinateModuli (pos a) / s)) ⟨α₀, hα₀⟩))
      (Function.surjective_id.prodMap (Function.surjective_eval _)))) ((patchEquiv S).prodCongr (Equiv.refl _))
  · intro S
    rw [hpatch S]
    exact locally_uniform_comp_equiv (locally_uniform_fst_of_pair (hUniformRestrictedShiftPair S)) (patchEquiv S)
  · exact fun α ↦ radix_split_lift_error_prob_le (w.binaryFormBasisPolynomial 1) (hs α).1 (hs α).2 ((locally_uniform_pi_iff.mp hTimePowLeVolume).1 α)
      ((locally_uniform_pi_iff (E := fun α o ↦ auxiliarySlotCount o α)).mp hEventualFamilyBound |>.1 α)
      (hShiftedFamilyIndepQuotient.mono (fun o o' h ↦ congrFun h α) (fun o o' h ↦ congrFun h α))

/-- Transfers an independent additive shift across a reduced cone pairing by subtracting it from the selected coordinates. -/
theorem pairing_shift_eq_pairing_sub_shift {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.IsFrobeniusModulus (coordinateModuli (pos α))) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω)
    (hInputSideIndep : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o)))) :
    conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) fun α ↦ X (pos α)))
             (w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W))) =
      conePairing (w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) (subtractAuxiliarySample w X pos W)))
        (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  classical
  obtain ⟨hNextXBudgetLe, hCompatibilityWitness, hFamilyCompatibility⟩ := locally_uniform_pair_iff.mp hInputSideIndep
  have hSeqDefectEq := (locally_uniform_pi_iff.mp hNextXBudgetLe).1
  let coordinateShift : (κ → modularBasisCoordinates w.D ω) → ∀ γ, modularBasisCoordinates w.D (coordinateModuli γ) := fun u γ ↦
    if h : ∃ α, pos α = γ then reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli γ) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (u h.choose)) else 0
  obtain ⟨g, hg, hActionFixesAuxiliary⟩ := exists_rename_by_dependent_equiv hNextXBudgetLe hFamilyCompatibility fun u ↦ Equiv.addRight (coordinateShift u)
  have hSymAction : ∀ γ, renameDigits g (X γ) = shiftSelectedModularSamples w X pos W γ := fun γ ↦ funext fun o ↦ by
    rw [show renameDigits g (X γ) o = X γ o + coordinateShift (fun α ↦ W α o) γ from congrFun (congrFun hg o) γ]
    simp only [shiftSelectedModularSamples, coordinateShift]
    split_ifs
    exacts [rfl, add_zero _]
  have hStageRealizationRelation : ∀ α, renameDigits g (subtractAuxiliarySample w X pos W α) = X (pos α) := fun α ↦ funext fun o ↦ by
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show translateModularCoords (w.binaryFormBasisPolynomial 1) (X (pos α) (g.1.symm o)) (-liftModularBasisVector (w.binaryFormBasisPolynomial 1) (W α (g.1.symm o))) = X (pos α) o
    rw [show X (pos α) (g.1.symm o) = X (pos α) o + coordinateShift (fun α ↦ W α o) (pos α) from congrFun (congrFun hg o) (pos α),
      show W α (g.1.symm o) = W α o from congrFun (congrFun hActionFixesAuxiliary o) α]
    simp only [translateModularCoords, coordinateShift, dif_pos hex, hinj hex.choose_spec]
    rw [add_assoc, ← reduce_basis_coords_add, add_neg_cancel, reduce_basis_coords_zero, add_zero]
  have hUf : ∀ α, IsLocallyUniform (subtractAuxiliarySample w X pos W α) := fun α ↦ by
    rw [← DisjointCoordinateFactors.rename_inv_rename_C g (subtractAuxiliarySample w X pos W α), hStageRealizationRelation α]
    exact (hSeqDefectEq (pos α)).renameDigits g⁻¹
  have hu : g • K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) (subtractAuxiliarySample w X pos W) =
      K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos) fun α ↦ X (pos α) := by
    simp only [ShuktaAnalyticData.ApproximateProjectivePairFamily.projectiveFamilyBoxSum, smul_finset_box_fold]
    congr 1
    funext α
    rw [ShuktaAnalyticData.DigitPatternLiftFamily.eqv _ g _ (hUf α), hStageRealizationRelation α]
  have statusFlagWeight : g • Λ.toRealCoordinates X = Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W) := by
    simp only [ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, smul_finset_box_fold]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (hSeqDefectEq γ), hSymAction γ]
  rw [← hu, ← statusFlagWeight, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq, NumberFieldLocalShuktaData.reduceFiltration_dist_eq, FilteredSubspaceSystem.filtration_action_preserves_inner]

end CoordinatePatching

end FrobeniusPairingEstimates

namespace PrimeFiberBoxSums

open ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

open Classical in
/-- Derives the prime fiber comparison for a selected prime from the level system and its uniform coordinates. -/
theorem prime_fiber_comparison_of_level_data {w : ShuktaAnalyticData L} {c c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {σ : L ≃ₐ[ℚ] L} {κ}
    [Fintype κ] [DecidableEq κ] {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)} {s}
    (hyp : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps)
    p hp :
    letI := U.lv.stageModulusNeZero
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
          ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) fun α ↦ (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.stageModulusNeZero
  obtain ⟨hA, hV, hVW⟩ := locally_uniform_pair_iff.mp U.lv.extended_samples_uniform_with_side
  have hu := (locally_uniform_pi_iff.mp hA).1
  have key := w.local_pairing_side_information_bound p hA.1 hV hVW.symm (Λ := U.lv.Λ.toRealCoordinates U.lv.extendedSamples)
    (admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _ (fun γ ↦ U.lv.Λ.replication_bound γ _ (hu γ)) _)
    (FrobeniusPairingEstimates.AdmissibleBoxSums.partition_fixed_finset_box_sum w _ fun γ _ ↦ (U.lv.Λ.fix γ _ (hu γ)).mono fun o o' h ↦ congrFun h γ)
    (E := fun α o ↦ p.1.ι (w.liftBasisVariable 1 (X α) o)) (fun α o o' h ↦ by
      have h1 := congrFun h (Sum.inl α)
      simp only [U.lv.extended_samples_inl_eq] at h1
      simp only [ShuktaAnalyticData.liftBasisVariable, h1])
    (jointly_indep_comp (locally_uniform_pi_iff.mp hyp.unitIntervalMeasure).2 fun α x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x.1)) fun α ↦ (s α p).toNNReal
  simp only [Real.coe_toNNReal _ (hyp.weights _ p).1] at key
  rw [show residueSampleSplice w p (fun α ↦ U.lv.extendedSamples (frobeniusStageIndex ⟨p, hp⟩ 0 α)) (fun α ↦ (s α p).toNNReal) = spliceConfig w.W (fun α o ↦ p.1.ι (w.liftBasisVariable 1 (X α) o)) (fun α ↦ (s α p).toNNReal) from
    congrArg (spliceConfig w.W · _) (funext fun α ↦ funext fun o ↦ congrArg (fun Y : DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inl α)) ↦ p.1.ι (w.liftBasisVariable 1 Y o)) (U.lv.extended_samples_inl_eq α))]
  unfold frobeniusLocalPairing
  rw [← U.lv.realization_eq_original_box_correction]
  exact key

end PrimeFiberBoxSums

namespace LiftedPrimeFibers

variable {L : Type} [Field L] [NumberField L]

/-- At a prime avoiding the discriminant, the number of residue homomorphisms equals the field degree. -/
theorem card_residue_homs_eq_finrank_of_coprime_discr P (hP : IsDiscriminantCoprimePrime L P) :
    Nat.card (𝓞 L →+* primeFieldAlgClosure P) = Module.finrank ℚ L := by
  exact @card_residue_homs_eq_finrank L _ _ P ⟨P.2⟩ hP

theorem finite_lifts_of_finset (S : Finset Nat.Primes) : {p : LiftedFiltration L | p.1.P ∈ S}.Finite := by
  haveI : ∀ P : {P : Nat.Primes // P ∈ S ∧ IsDiscriminantCoprimePrime L P}, Finite (𝓞 L →+* primeFieldAlgClosure P.1) :=
    fun P ↦ Nat.finite_of_card_ne_zero (by rw [card_residue_homs_eq_finrank_of_coprime_discr P.1 P.2.2]; exact Module.finrank_pos.ne')
  haveI : Finite {P : Nat.Primes // P ∈ S ∧ IsDiscriminantCoprimePrime L P} :=
    ((S.finite_toSet).subset fun P hP ↦ hP.1).to_subtype
  refine (Set.finite_range (fun x : (Σ P : {P : Nat.Primes // P ∈ S ∧ IsDiscriminantCoprimePrime L P}, (𝓞 L →+* primeFieldAlgClosure P.1)) ↦
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : LiftedFiltration L))).subset ?_
  rintro ⟨⟨P, ι⟩, hg⟩ hP
  exact ⟨⟨⟨P, hP, hg⟩, ι⟩, rfl⟩

/-- The cardinality of a filtered prime fiber equals the number of residue homomorphisms satisfying its membership predicate. -/
theorem card_lift_fiber_eq_card_homs (T : Finset (LiftedFiltration L)) P (hP : IsDiscriminantCoprimePrime L P)
    (R : (𝓞 L →+* primeFieldAlgClosure P) → Prop) (hT : ∀ ι, (⟨⟨P, ι⟩, hP⟩ : LiftedFiltration L) ∈ T ↔ R ι) :
    (T.filter (fun p ↦ p.1.P = P)).card = Nat.card {ι // R ι} := by
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_eq_of_bijective
    (fun ι ↦ (⟨⟨⟨P, ι.1⟩, hP⟩, Finset.mem_filter.2 ⟨(hT ι.1).2 ι.2, rfl⟩⟩ :
      (T.filter (fun p ↦ p.1.P = P) : Set (LiftedFiltration L))))
    ⟨fun a b h ↦ Subtype.ext (eq_of_heq (Pair.mk.inj (congrArg (fun p : LiftedFiltration L ↦ p.1) (Subtype.ext_iff.1 h))).2), ?_⟩
  rintro ⟨⟨⟨P', ι⟩, hg⟩, hm⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
  change P' = P at h2
  subst h2
  exact ⟨⟨ι, (hT ι).1 h1⟩, rfl⟩

theorem card_lift_fiber_eq_zero_of_bad_prime (T : Finset (LiftedFiltration L)) P (hP : ¬ IsDiscriminantCoprimePrime L P) :
    (T.filter (fun p ↦ p.1.P = P)).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp ↦ hP (hp ▸ p.2))

end LiftedPrimeFibers

section

open LiftedPrimeFibers


open Classical in
/-- The lifted filtrations above the given primes whose residue maps intertwine the chosen automorphism with Frobenius. -/
def frobeniusLifts (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) :=
  if h : {p : LiftedFiltration L | p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)}.Finite then h.toFinset else ∅

open Classical in
/-- The finite set of lifted filtrations lying above a specified finite set of rational primes. -/
def liftsOverPrimes (S : Finset Nat.Primes) :=
  if h : {p : LiftedFiltration L | p.1.P ∈ S}.Finite then h.toFinset else ∅

theorem mem_frobenius_lifts (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) p :
    p ∈ frobeniusLifts σ S ↔ p.1.P ∈ S ∧ ∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ) := by
  unfold frobeniusLifts
  rw [dif_pos ((finite_lifts_of_finset S).subset fun q hq ↦ hq.1), Set.Finite.mem_toFinset]
  rfl

theorem mem_lifts_over_primes (S : Finset Nat.Primes) (p : LiftedFiltration L) : p ∈ liftsOverPrimes S ↔ p.1.P ∈ S := by
  unfold liftsOverPrimes
  rw [dif_pos (finite_lifts_of_finset S), Set.Finite.mem_toFinset]
  rfl

open Classical in
private theorem sum_lift_weights (T : Finset (LiftedFiltration L)) (S : Finset Nat.Primes)
    (hT : ∀ p ∈ T, p.1.P ∈ S) (f : Nat.Primes → ℝ) :
    ∑ p ∈ T, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, ((T.filter fun p ↦ p.1.P = P).card : ℝ) * (Real.log (P : ℕ) / Module.finrank ℚ L * f P) := by
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ Real.log (P : ℕ) / Module.finrank ℚ L * f P)
    (fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, nsmul_eq_mul]

/-- Reindexes a logarithmic sum over Frobenius compatible lifts using arithmetic Frobenius shares. -/
theorem sum_log_weights_frobenius_lifts (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusLifts σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, arithmeticFrobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [sum_lift_weights _ S (fun p hp ↦ ((mem_frobenius_lifts σ S p).1 hp).1)]
  refine Finset.sum_congr rfl fun P hS ↦ ?_
  by_cases hP : IsDiscriminantCoprimePrime L P
  · rw [card_lift_fiber_eq_card_homs _ P hP (fun ι ↦ ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι ↦ by rw [mem_frobenius_lifts]; exact and_iff_right hS), @frob_share_eq_card_homs_div_finrank L _ _ _ P ⟨P.2⟩ hP σ]
    field_simp
  · rw [card_lift_fiber_eq_zero_of_bad_prime _ P hP, show arithmeticFrobeniusShare L σ P = 0 by
      unfold arithmeticFrobeniusShare; rw [if_neg]; rintro ⟨_, h⟩; exact hP h]
    simp

variable {w : ShuktaAnalyticData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {componentModulus : κ → ℕ} [∀ α, NeZero (componentModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace ReplicatedDigitPairingData
variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus)

def N₀ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M α := D.N₀ * D.u α

def Ω α := w.m0 * D.M α

def P₂ : Finset (LiftedFiltration L) := liftsOverPrimes D.Qs

open Classical in
/-- The component weight on the main prime fibers, extended by the auxiliary weight and zero outside both supports. -/
def extendedLocalWeight (α : κ) p := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
/-- The prime weight cap extended by the auxiliary weight on the auxiliary prime fibers and zero elsewhere. -/
def extendedWeightCap (p : LiftedFiltration L) := if p ∈ D.Ps then D.primeWeightCap p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
/-- The ideal defining the quotient probe at a main or auxiliary prime. -/
def probeIdeal p :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev RemainingCoordinates α := (w.D → ZMod (D.v₁ * D.v' α)) × modularBasisCoordinates w.D w.m0

/-- The integral lift of the middle digit block of a replicated coordinate sample. -/
def liftedMiddleDigits (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) i :=
  w.liftBasisVariable 1 fun o ↦ middleDigits w.m0 (D.M i.1) (X i o)

/-- The outer digit blocks associated with a replicated sample index. -/
def replicatedOuterDigits (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) (i : κ × Fin D.N) (o : DigitSampleSpace) : D.RemainingCoordinates i.1 :=
  outerDigits w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

/-- The residue of the lifted middle digits at a chosen prime paired with the outer digits. -/
def primeResidueProbe (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) (p : LiftedFiltration L) (i : κ × Fin D.N) (o : DigitSampleSpace) :=
  (p.1.ι (D.liftedMiddleDigits X i o), D.replicatedOuterDigits X i o)

/-- The middle digit residue modulo the auxiliary prime product paired with the outer digits. -/
def auxResidueProbe (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) (i : κ × Fin D.N) (o : DigitSampleSpace) : modularBasisCoordinates w.D D.N₀ × D.RemainingCoordinates i.1 :=
  (reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀ (D.liftedMiddleDigits X i o), D.replicatedOuterDigits X i o)

/-- The partition filtration generated jointly by the auxiliary residue probes. -/
def auxResidueFiltration (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) := kernelPartitionFiltration w.W fun o i ↦ D.auxResidueProbe X i o

open Classical in
/-- The local filtration formed from weighted prime residue probes or the scaled auxiliary residue partition. -/
def localProbeFiltration (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) p :=
  if p ∈ D.Ps then spliceConfig w.W (D.primeResidueProbe X p) (fun i ↦ (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.auxResidueFiltration X

open Classical in
def ν (X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus) := localFamilyOfFinset (D.Ps ∪ D.P₂) (D.localProbeFiltration X)

end ReplicatedDigitPairingData

private theorem rpow_one_div_le_of_le_pow {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

namespace ReplicatedDigitPairingData
variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus)

theorem disjoint_main_aux_lifts : Disjoint D.Ps D.P₂ :=
  Finset.disjoint_left.2 fun p hp hp2 ↦ (D.frobenius_prime_conditions p hp).2.2.2.2 ((mem_lifts_over_primes D.Qs p).1 hp2)

/-- The total local weight of the auxiliary prime fibers equals the logarithm of their rational prime product. -/
theorem sum_aux_weights_eq_log_prime_product : ∑ p ∈ D.P₂, w.normalizedPrimeLogWeight p = Real.log D.N₀ := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have h := sum_lift_weights (liftsOverPrimes (L := L) D.Qs) D.Qs (fun p hp ↦ (mem_lifts_over_primes D.Qs p).1 hp) fun _ ↦ 1
  simp only [mul_one] at h
  simp only [Ext.normalizedPrimeLogWeight, w.card_basis_index_eq_finrank]
  rw [P₂, h, N₀, Nat.cast_prod, Real.log_prod (fun Q _ ↦ by exact_mod_cast Q.2.ne_zero)]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [card_lift_fiber_eq_card_homs _ Q (D.aux_prime_conditions Q hQ).1 (fun _ ↦ True) (fun ι ↦ by rw [mem_lifts_over_primes]; exact iff_true_intro hQ),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial), card_residue_homs_eq_finrank_of_coprime_discr Q (D.aux_prime_conditions Q hQ).1]
  field_simp

open Classical in
/-- Constructs local divisors of the probe ideals with controlled houses, inverse houses and ideal norms. -/
theorem exists_small_divisors_of_probe_ideals (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : LiftedFiltration L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.probeIdeal p ≠ ⊥ ∧ D.probeIdeal p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.probeIdeal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have h1 : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.hundred_le_scale]
  have hT' := D.inner'.2.2.2.2.1
  have h20 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ h1 (by norm_num)
  have hd := w.card_basis_index_pos
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.card_basis_index_eq_finrank, NumberField.RingOfIntegers.rank]
  have hm0 := w.uniform_field_degree_estimates.clearing_integer_pos
  have hC := w.uniform_field_degree_estimates.hundred
  have hN0 : 0 < D.N₀ := Finset.prod_pos fun Q _ ↦ Q.2.pos
  have hCapacity (p : LiftedFiltration L) {r : ℝ} (hr : 0 ≤ r)
      (hN : (Ideal.absNorm (D.probeIdeal p) : ℝ) ≤ r ^ Fintype.card w.D)
      (hle : r ≤ (w.m0 : ℝ) * D.N₀ * D.sc.T) (α : κ) :
      D.sc'.T ^ c₁ * (Ideal.absNorm (D.probeIdeal p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    have hu : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.u α := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ h1 hc).trans ((le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity))).trans (D.tower_factor_lower_bound α))
    rw [hT', ← pow_mul, Ω, M]
    push_cast
    linarith [mul_le_mul_of_nonneg_left ((rpow_one_div_le_of_le_pow hd (by positivity) hr hN).trans hle) (by positivity : (0 : ℝ) ≤ D.sc.T ^ (20 * c₁)),
      mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ w.m0 * D.N₀)]
  choose πs hπ 𝔪 hS hB hφ using fun p : LiftedFiltration L ↦ w.uniform_field_degree_estimates.short p.1.residueKernelIdeal (lifted_residue_kernel_ne_bot p)
  refine ⟨fun p ↦ if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), fun p hp ↦ ?_⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  by_cases hPs : p ∈ D.Ps
  · have hn : D.probeIdeal p = p.1.residueKernelIdeal * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [probeIdeal, if_pos hPs]; rfl
    obtain ⟨-, hCP, hPT, -, -⟩ := D.frobenius_prime_conditions p hPs
    obtain ⟨hNP, -, hf⟩ := FrobeniusPairingEstimates.residue_norm_prime_pow_and_degree p
    simp only [if_pos hPs]
    have hPT' := le_trans (le_self_pow₀ hP1 hd.ne') hPT
    have hBW : (Ideal.absNorm p.1.residueKernelIdeal : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [hNP]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.card_basis_index_eq_finrank]; exact hf)
    have hne : D.probeIdeal p ≠ ⊥ := by
      rw [hn, Ne, Ideal.mul_eq_bot, not_or, Ideal.span_singleton_eq_bot]; exact ⟨lifted_residue_kernel_ne_bot p, Nat.cast_ne_zero.2 hm0.ne'⟩
    have hle : D.probeIdeal p ≤ Ideal.span {πs p} := by
      rw [hn, hS p]; exact Ideal.mul_mono_right (hB p)
    refine ⟨RingHom.mem_ker.1 (hπ p), fun h0 ↦ hne (le_bot_iff.1 (hle.trans (Ideal.span_singleton_eq_bot.2 h0).le)), ?_, ?_, hne, hle,
      hCapacity p (r := ((p.1.P : ℕ) : ℝ) * w.m0) (by positivity) ?_ ?_⟩
    · rw [hT']
      refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ (hφ p φ).1.trans ?_
      calc _ ≤ w.fieldConstant * ((p.1.P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (rpow_one_div_le_of_le_pow hd (by positivity) (by linarith) hBW) (by linarith)
        _ ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) hPT' (by linarith) (by linarith)
        _ ≤ D.sc.T ^ 20 := by nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 20 by norm_num)]
    · rw [hT']
      refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ ?_
      have h1' : 1 ≤ w.fieldConstant * ‖φ (πs p : L)‖ :=
        (Real.one_le_rpow (by rw [hNP]; push_cast; exact one_le_pow₀ hP1) (by positivity)).trans (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by nlinarith [norm_nonneg (φ (πs p : L))]
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      linarith [mul_le_mul_of_nonneg_right (show w.fieldConstant ≤ D.sc.T ^ 20 by linarith) hpos.le]
    · rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hBW (by positivity)
    · linarith [mul_le_mul_of_nonneg_right hPT' (Nat.cast_nonneg (α := ℝ) w.m0), mul_le_mul_of_nonneg_left (by exact_mod_cast hN0 : (1 : ℝ) ≤ D.N₀) (by positivity : (0 : ℝ) ≤ w.m0 * D.sc.T)]
  · have hQ : p.1.P ∈ D.Qs := (mem_lifts_over_primes D.Qs p).1 ((Finset.mem_union.1 hp).resolve_left hPs)
    obtain ⟨-, -, hQT, -⟩ := D.aux_prime_conditions _ hQ
    have hn : D.probeIdeal p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [probeIdeal, if_neg hPs]
    simp only [if_neg hPs]
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    refine ⟨RingHom.mem_ker.1 (prime_mem_residue_hom_ker p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_,
      by rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero hm0.ne' hN0.ne'),
      by rw [hn, Ideal.span_singleton_le_span_singleton]; exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes ↦ (Q : ℕ)) hQ) _),
      hCapacity p (r := ((w.m0 * D.N₀ : ℕ) : ℝ)) (by positivity) (by rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow])
        (by push_cast; exact le_mul_of_one_le_right (by positivity) h1)⟩ <;>
      rw [hT'] <;> refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ ?_ <;> simp only [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    · linarith
    · exact (inv_le_one_of_one_le₀ hP1).trans (by linarith)

end ReplicatedDigitPairingData

namespace PrefixProbeFiltrations

private theorem partition_eq_of_equal_map_kernels {K} [Field K] (W : FilteredSubspaceSystem K)
    {A Γ Γ' Δ : Type} (Y : DigitSampleSpace → A) {f} {g : A → Δ}
    (h : Setoid.ker f = Setoid.ker g) {φ : Γ → Γ'} (hφ : Function.Injective φ) :
    kernelPartitionFiltration W (fun o ↦ φ (f (Y o))) = kernelPartitionFiltration W (fun o ↦ g (Y o)) :=
  partitionFiltration_eq_of_mutual_factor
    (fun _ _ he ↦ congrArg φ ((Setoid.ext_iff.mp h _ _).mpr he))
    (fun _ _ he ↦ (Setoid.ext_iff.mp h _ _).mp (hφ he))

variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus}

theorem component_modulus_eq_base_mul_M_mul_v α : componentModulus α = w.m0 * D.M α * D.v₁ := by
  rw [D.component_modulus_factorization α]
  simp only [ReplicatedDigitPairingData.M, ReplicatedDigitPairingData.N₀]
  ring

end PrefixProbeFiltrations

namespace OuterDigitEntropy

open Shukta.DigitFiltrations.DigitProbabilityLemmas

variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus}

theorem middle_tail_moduli_ne_zero α : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have ha := NeZero.ne (componentModulus α)
  have hb := NeZero.ne commonModulus
  rw [PrefixProbeFiltrations.component_modulus_eq_base_mul_M_mul_v D α] at ha
  rw [D.full_modulus_eq_component_mul_tail α] at hb
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2, (mul_ne_zero_iff.mp hb).2⟩

theorem inner_radix_ne_zero : D.v₁ ≠ 0 := fun h ↦ by
  have h1 := D.scale_pow_le_inner_factor
  rw [h, Nat.cast_zero] at h1
  linarith [pow_pos (by linarith [D.sc.hundred_le_scale] : (0 : ℝ) < D.sc.T) c]

end OuterDigitEntropy

namespace ReplicatedDigitPairingData
variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus}

theorem prime_probe_factors_through_sample (p : LiftedFiltration L) (i : κ × Fin D.N) : IsDeterminedBy (D.primeResidueProbe X p i) (X i) := by
  intro o o' h
  simp only [primeResidueProbe, liftedMiddleDigits, replicatedOuterDigits, ShuktaAnalyticData.liftBasisVariable, h]

theorem aux_probe_factors_through_sample (i : κ × Fin D.N) : IsDeterminedBy (D.auxResidueProbe X i) (X i) := by
  intro o o' h
  simp only [auxResidueProbe, liftedMiddleDigits, replicatedOuterDigits, ShuktaAnalyticData.liftBasisVariable, h]

theorem prime_probe_family_factors (p : LiftedFiltration L) : IsDeterminedBy (fun o i ↦ D.primeResidueProbe X p i o) (fun o i ↦ X i o) :=
  fun o o' h ↦ funext fun i ↦ D.prime_probe_factors_through_sample p i o o' (congrFun h i)

theorem aux_probe_family_factors : IsDeterminedBy (fun o i ↦ D.auxResidueProbe X i o) (fun o i ↦ X i o) :=
  fun o o' h ↦ funext fun i ↦ D.aux_probe_factors_through_sample i o o' (congrFun h i)

theorem loc_prime_probe (hX : IsLocallyUniform fun o i ↦ X i o) p i : Loc (D.primeResidueProbe X p i) :=
  ((locally_uniform_pi_iff.mp hX).1 i).1.local_of_determined_by (D.prime_probe_factors_through_sample p i)

/-- The prime residue probes of a jointly uniform replicated family are independent. -/
theorem indep_prime_probe_family (hX : IsLocallyUniform fun o i ↦ X i o) p : IsIndependentDigitFamily (D.primeResidueProbe X p) :=
  IsIndependentDigitFamily.of_coordwise_factors (locally_uniform_pi_iff.mp hX).2 (D.prime_probe_factors_through_sample p)

theorem loc_aux_probe_family (hX : IsLocallyUniform fun o i ↦ X i o) : Loc fun o i ↦ D.auxResidueProbe X i o :=
  Loc.indexedSubspaceProduct fun i ↦ ((locally_uniform_pi_iff.mp hX).1 i).1.local_of_determined_by (D.aux_probe_factors_through_sample i)

open Classical in
theorem local_probe_replication_bound (hX : IsLocallyUniform fun o i ↦ X i o) p : IsNonpositiveOnFixedPoints (D.localProbeFiltration X p) := by
  unfold localProbeFiltration
  split_ifs
  · exact EquivariantRankArrow.replicationBound_spliceConfig w.toNumberFieldLocalShuktaData _ _ (D.indep_prime_probe_family hX p) (D.loc_prime_probe hX p)
  · exact (partitionFiltration_replication_bound (D.loc_aux_probe_family hX)).smul _

open Classical in
/-- The local probe filtration is fixed by the stabilizer of the full replicated sample. -/
theorem local_probe_fixed_by_stabilizer (hX : IsLocallyUniform fun o i ↦ X i o) p : IsFixedOverVariable (fun o i ↦ X i o) (D.localProbeFiltration X p) := by
  unfold localProbeFiltration
  split_ifs
  · exact (EquivariantRankArrow.splice_config_fixed_by_stabilizer w.toNumberFieldLocalShuktaData _ _ (D.loc_prime_probe hX p)).mono (D.prime_probe_family_factors p)
  · exact HasIteratedValuationContraction.stabilizer_fixed_smul ((partitionFiltration_fixed_by_stabilizer (D.loc_aux_probe_family hX)).mono D.aux_probe_family_factors) _

open Classical in
/-- The local probe filtration satisfies the compatibility condition for the number field local Shukta data. -/
theorem local_probe_filtration_compatible (hX : IsLocallyUniform fun o i ↦ X i o) p : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (D.localProbeFiltration X p) := by
  unfold localProbeFiltration
  split_ifs
  · exact EquivariantRankArrow.isFiniteSupportImage_spliceConfig w.toNumberFieldLocalShuktaData _ _ (D.indep_prime_probe_family hX p) (D.loc_prime_probe hX p)
  · exact (finite_support_image_of_local_expansion (D.loc_aux_probe_family hX)).smul _

/-- The auxiliary residue filtration has zero mean, satisfies the replication bound and is fixed by the sample stabilizer. -/
theorem aux_filtration_mean_and_symmetries (hX : IsLocallyUniform fun o i ↦ X i o) :
    (D.auxResidueFiltration X).slopeMoment = 0 ∧ IsNonpositiveOnFixedPoints (D.auxResidueFiltration X) ∧ IsFixedOverVariable (fun o i ↦ X i o) (D.auxResidueFiltration X) :=
  ⟨(partitionFiltration_replication_bound (D.loc_aux_probe_family hX)).slopeMoment, partitionFiltration_replication_bound (D.loc_aux_probe_family hX), (partitionFiltration_fixed_by_stabilizer (D.loc_aux_probe_family hX)).mono D.aux_probe_family_factors⟩


theorem one_le_pairing_beta : 1 ≤ D.g.β := (one_le_pow₀ D.one_le_box_radius).trans D.box_radius_pow_le_beta

theorem two_le_pairing_scale_T : (2 : ℝ) ≤ D.sc.T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.base_prime_le_T

theorem beta_mul_scale_T_pos : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.one_le_pairing_beta]) (by linarith [D.two_le_pairing_scale_T])

theorem log_card_full_coordinates_le_z : Real.log (Fintype.card (modularBasisCoordinates w.D commonModulus)) ≤ D.z := by
  simpa only [modularBasisCoordinates, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] using D.dim_mul_log_full_modulus_le_z

theorem entropy_cap_nonneg : 0 ≤ D.z := (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)).trans D.log_card_full_coordinates_le_z

open Classical in
/-- Bounds the local point family size by a weighted sum of capped weights times the square root of total entropy. -/
theorem local_family_size_le_sum_sqrt_entropy (hX : IsLocallyUniform fun o i ↦ X i o) :
    w.weightedLocalPointDistance (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * (min (D.extendedWeightCap p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  local_family_size_le_weighted_sum (D.localProbeFiltration X) _ fun p hp ↦ by
    rw [filtration_mean_zero_of_smul (D.local_probe_replication_bound hX p).slopeMoment]
    set m := min (D.extendedWeightCap p) (D.g.β * D.sc.T) with hm
    have hz := D.entropy_cap_nonneg
    have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    suffices h : 0 ≤ m ∧ radialNorm (D.localProbeFiltration X p) ^ 2 ≤ m ^ 2 * (Fintype.card κ * D.N * D.z) by
      refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h.1 (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h.2
    by_cases hP : p ∈ D.Ps
    · have hm0 : 0 ≤ m := le_min (by simp only [extendedWeightCap, if_pos hP]; exact D.prime_cap_nonneg p) D.beta_mul_scale_T_pos.le
      refine ⟨hm0, ?_⟩
      simp only [localProbeFiltration, if_pos hP]
      rw [EquivariantRankArrow.pairing_bound_on_measurable_piece w.toNumberFieldLocalShuktaData _ _ (D.indep_prime_probe_family hX p) (D.loc_prime_probe hX p)]
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (?_ : _ ≤ m) 2)
        ((entropy_le_of_fiber_imp ((locally_uniform_pi_iff.mp hX).1 i).1 (D.prime_probe_factors_through_sample p i)).trans (?_ : _ ≤ D.z))
        (entropy_pair_decomposition _) (sq_nonneg _)).trans_eq ?_
      · rw [Real.coe_toNNReal']
        exact max_le (le_min (by simpa only [extendedWeightCap, if_pos hP] using D.weight_le_prime_cap _ _)
          ((D.weight_eq_zero_or_in_range i.1 p).elim (fun h ↦ h ▸ D.beta_mul_scale_T_pos.le) (·.2))) hm0
      · rw [((locally_uniform_pi_iff.mp hX).1 i).H]; exact D.log_card_full_coordinates_le_z
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    · have hQ := (Finset.mem_union.1 hp).resolve_left hP
      have ha₂ := (div_nonneg (by linarith [D.one_le_pairing_beta]) (by linarith [D.two_le_pairing_scale_T])).trans D.replicated_log_size_le
      have hma : m = D.a₂ := by
        simp only [hm, extendedWeightCap, if_neg hP, if_pos hQ]; exact min_eq_left D.replication_count_upper_bound
      refine ⟨hma ▸ ha₂, ?_⟩
      simp only [localProbeFiltration, if_neg hP]
      rw [radial_norm_smul, mul_pow, auxResidueFiltration, norm_sq_partitionFiltration (D.loc_aux_probe_family hX), Real.coe_toNNReal _ ha₂, hma]
      refine mul_le_mul_of_nonneg_left ((entropy_le_of_fiber_imp hX.1 D.aux_probe_family_factors).trans ?_) (sq_nonneg _)
      rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow, ← hcard]
      exact mul_le_mul_of_nonneg_left D.log_card_full_coordinates_le_z (Nat.cast_nonneg _)

open PrefixProbeFiltrations OuterDigitEntropy

private theorem nz_B : NeZero w.m0 ∧ NeZero D.v₁ ∧ (∀ α, NeZero (D.M α)) ∧ ∀ α, NeZero (D.v' α) :=
  ⟨⟨w.uniform_field_degree_estimates.clearing_integer_pos.ne'⟩, ⟨inner_radix_ne_zero D⟩, fun α ↦ ⟨(middle_tail_moduli_ne_zero D α).1⟩,
    fun α ↦ ⟨(middle_tail_moduli_ne_zero D α).2⟩⟩

private theorem aux_probe_indep (hX : IsLocallyUniform fun o i ↦ X i o) :
    IsIndependentDigitFamily (D.auxResidueProbe X) :=
  IsIndependentDigitFamily.of_coordwise_factors (locally_uniform_pi_iff.mp hX).2 (D.aux_probe_factors_through_sample)

open Classical in
private theorem prime_probe_splice {p : LiftedFiltration L} (hp : p ∈ D.Ps) :
    D.localProbeFiltration X p = spliceConfig w.W (D.primeResidueProbe X p) (fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal) := by
  simp only [localProbeFiltration, extendedLocalWeight, if_pos hp]

open Classical in
private theorem aux_probe_splice (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L}
    (hp : p ∉ D.Ps) (hq : p ∈ D.P₂) :
    D.localProbeFiltration X p = spliceConfig w.W (D.auxResidueProbe X) (fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal) := by
  have hi := D.aux_probe_indep hX
  rw [localProbeFiltration, if_neg hp, auxResidueFiltration,
    ← spliceConfig_one_eq_partitionFiltration w.W hi hi.1, ← spliceConfig_smul]
  congr 1
  funext i
  simp [extendedLocalWeight, hp, hq]

open Classical in
private theorem splice_eq_local_probe (hX : IsLocallyUniform fun o i ↦ X i o)
    {p : LiftedFiltration L} (hp : p ∈ D.Ps ∪ D.P₂) {Γ : κ × Fin D.N → Type}
    {Y : ∀ i, DigitSampleSpace → Γ i}
    (h₁ : p ∈ D.Ps → ∀ i, kernelPartitionFiltration w.W (Y i) = kernelPartitionFiltration w.W (D.primeResidueProbe X p i))
    (h₂ : p ∉ D.Ps → ∀ i, kernelPartitionFiltration w.W (Y i) = kernelPartitionFiltration w.W (D.auxResidueProbe X i)) :
    spliceConfig w.W Y (fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal) = D.localProbeFiltration X p := by
  by_cases h : p ∈ D.Ps
  · rw [D.prime_probe_splice h]
    exact finset_box_fold_congr_on fun i _ ↦ congrArg ((D.extendedLocalWeight i.1 p).toNNReal • ·) (h₁ h i)
  · rw [D.aux_probe_splice hX h ((Finset.mem_union.mp hp).resolve_left h)]
    exact finset_box_fold_congr_on fun i _ ↦ congrArg ((D.extendedLocalWeight i.1 p).toNNReal • ·) (h₂ h i)

private theorem clearing_integer_residue_ne_zero {p} (hp : p ∈ D.Ps) :
    p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
  rw [map_natCast, ne_eq, CharP.cast_eq_zero_iff (primeFieldAlgClosure p.1.P) (p.1.P : ℕ)]
  exact fun h ↦ (not_le_of_gt (by exact_mod_cast w.uniform_field_degree_estimates.clearing_integer_le_constant.trans_lt (D.frobenius_prime_conditions p hp).2.1))
    (Nat.le_of_dvd w.uniform_field_degree_estimates.clearing_integer_pos h)

open Classical in
/-- Identifies the local probe filtration with the weighted box sum of prefix quotient partitions. -/
theorem box_sum_prefix_quotients_eq_local_probe (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L} (hp : p ∈ D.Ps ∪ D.P₂) :
    finsetBoxFold Finset.univ (fun i : κ × Fin D.N ↦ (D.extendedLocalWeight i.1 p).toNNReal • kernelPartitionFiltration w.W (fun o ↦
      (Ideal.Quotient.mk (D.probeIdeal p) (w.liftBasisVariable 1 (fun o ↦ lowerFrameTruncation (componentModulus i.1) (X i o)) o),
        optionalClassCode (D.Ω i.1) (lowerFrameTruncation (componentModulus i.1) (X i o)), tailDigits (componentModulus i.1) (D.v' i.1) (X i o)))) = D.localProbeFiltration X p := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  change spliceConfig w.W _ _ = _
  refine D.splice_eq_local_probe hX hp (fun h i ↦ ?_) (fun h i ↦ ?_)
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_prefix_probe_of_residue_map (component_modulus_eq_base_mul_M_mul_v D i.1)
        (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) p.1.ι
        (D.clearing_integer_residue_ne_zero h) (by simp only [probeIdeal, if_pos h])) Function.injective_id
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_prefix_probe_of_principal (component_modulus_eq_base_mul_M_mul_v D i.1)
        (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) ⟨D.u i.1, rfl⟩
        (by simp only [probeIdeal, if_neg h])) Function.injective_id

open Classical in
/-- Identifies the local probe filtration with the weighted box sum of twisted full quotient partitions. -/
theorem box_sum_full_quotients_eq_local_probe (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L} (hp : p ∈ D.Ps ∪ D.P₂) :
    finsetBoxFold Finset.univ (fun i : κ × Fin D.N ↦ (D.extendedLocalWeight i.1 p).toNNReal • kernelPartitionFiltration w.W (fun o ↦
      (Ideal.Quotient.mk (D.probeIdeal p) (w.liftBasisVariable D.σ (X i) o), optionalClassCode (D.Ω i.1) (X i o), ()))) = D.localProbeFiltration X p := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  let σ := (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv
  have hσ : ∀ j, w.binaryFormBasisPolynomial D.σ j = σ (w.binaryFormBasisPolynomial 1 j) := fun j ↦ by
    simp only [σ, Ext.binaryFormBasisPolynomial, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
      MulSemiringAction.toAlgEquiv_apply, one_smul]
    rfl
  have hφ : Function.Injective (fun z : ((𝓞 L ⧸ D.probeIdeal p) × (w.D → ℕ)) ↦ (z.1, z.2, ())) :=
    fun z z' h ↦ by simpa [Prod.ext_iff] using h
  change spliceConfig w.W _ _ = _
  refine D.splice_eq_local_probe hX hp (fun h i ↦ ?_) (fun h i ↦ ?_)
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_full_probe_of_frobenius (component_modulus_eq_base_mul_M_mul_v D i.1)
        (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) _ σ hσ p.1.ι
        (D.clearing_integer_residue_ne_zero h) (D.frobenius_prime_conditions p h).1
        (by simp only [probeIdeal, if_pos h])) hφ
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_full_probe_of_principal (component_modulus_eq_base_mul_M_mul_v D i.1)
        (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) _ σ hσ
        (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [probeIdeal, if_neg h])) hφ

open Classical in
/-- The weighted logarithmic cardinalities of the outer digit spaces are controlled by two digit box sums. -/
theorem outer_log_card_sum_le_digit_box_sums (hX : IsLocallyUniform fun o i ↦ X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * ∑ i : κ × Fin D.N, D.extendedLocalWeight i.1 p * Real.log (Nat.card (D.RemainingCoordinates i.1)) ≤
      digitBoxSum (D.ν X) (kernelPartitionFiltration w.W fun o i ↦ tailDigits (componentModulus i.1) (D.v' i.1) (X i o)) +
        digitBoxSum (D.ν X) (kernelPartitionFiltration w.W fun o i ↦ truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (X i o)) := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  have hM := D.full_modulus_eq_component_mul_tail
  have hU := (locally_uniform_pi_iff.mp hX).1
  have hK α (x y : modularBasisCoordinates w.D commonModulus) (hxy : outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) x = outerDigits w.m0 (D.M α) (D.v₁ * D.v' α) y) :=
    Prod.ext_iff.mp ((Setoid.ext_iff.mp (ker_outer_digits_eq_ker_split_outer (D := w.D) (component_modulus_eq_base_mul_M_mul_v D α) (hM α)) x y).mp hxy)
  have hb y : digitBoxSum (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * (w.toPlaceEmbedding p).b y ((w.toPlaceEmbedding p).centeredFiltrationLift (D.localProbeFiltration X p)) := by
    unfold digitBoxSum
    rw [ν, local_family_of_finset_supp]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [local_family_of_finset_apply_of_mem _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _))
  obtain ⟨Γ, Z, hZ, hR, hE⟩ : ∃ (Γ : κ × Fin D.N → Type) (Z : ∀ i, DigitSampleSpace → Γ i), IsIndependentDigitFamily Z ∧
      (∀ i, IsDeterminedBy (D.replicatedOuterDigits X i) (Z i)) ∧ D.localProbeFiltration X p = spliceConfig w.W Z fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal := by
    by_cases hPs : p ∈ D.Ps
    · exact ⟨_, _, D.indep_prime_probe_family hX p, fun _ _ _ h ↦ congrArg Prod.snd h, D.prime_probe_splice hPs⟩
    · exact ⟨_, _, D.aux_probe_indep hX, fun _ _ _ h ↦ congrArg Prod.snd h, D.aux_probe_splice hX hPs ((Finset.mem_union.mp hp).resolve_left hPs)⟩
  rw [hE]
  refine le_trans ?_ (add_le_add (EquivariantRankArrow.entropy_sum_le_place_pairing w.toNumberFieldLocalShuktaData Z _ hZ hZ.1
      (fun i ↦ DigitProbabilityLemmas.locally_uniform_snd_of_pair (uniform_prefix_tail_digits (component_modulus_eq_base_mul_M_mul_v D i.1) (hM i.1) (hU i)))
      (fun i o o' h ↦ (hK i.1 _ _ (hR i o o' h)).2) p)
    (EquivariantRankArrow.entropy_sum_le_place_pairing w.toNumberFieldLocalShuktaData Z _ hZ hZ.1
      (fun i ↦ DigitProbabilityLemmas.locally_uniform_snd_of_pair (uniform_middle_truncated_outer_digits (component_modulus_eq_base_mul_M_mul_v D i.1) (hM i.1) (hU i)))
      (fun i o o' h ↦ (hK i.1 _ _ (hR i o o' h)).1) p))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add, ← Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ← Nat.cast_mul]
  refine mul_le_mul (Real.le_coe_toNNReal _) (le_of_eq ?_) (by positivity) (by positivity)
  congr 2
  rw [Nat.card_eq_fintype_card]
  simp only [RemainingCoordinates, modularBasisCoordinates, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  ring

end ReplicatedDigitPairingData

end

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
