module

public import ERH.Amplification.FrobeniusStageRealizations
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import ERH.Amplification.SplitPrimeSampling
public import ERH.NumberFieldTransfer.ResidueTowerKernels

@[expose] public section
noncomputable section
open MeasureTheory Shukta Shukta.DigitFiltrations MetricCone
open scoped BigOperators NumberField NNReal

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem lifted_residue_kernel_ne_bot (p : LiftedFiltration L) : p.1.residueKernelIdeal ≠ ⊥ := by
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.residueKernelIdeal := prime_mem_residue_hom_ker p.1.ι
  intro h
  simpa [h, Ideal.mem_bot, p.1.P.2.ne_zero] using hm

private abbrev residueQuotientFintype (p : LiftedFiltration L) :
    Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) :=
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ (lifted_residue_kernel_ne_bot p)
  Fintype.ofFinite _

open FrobeniusPairingEstimates RingHom in
private theorem residue_degree_pos_and_card p :
    0 < liftedResidueDegree p ∧ Nat.card (𝓞 L ⧸ ker p.1.ι) =
      liftedRationalPrime p ^ liftedResidueDegree p := by
  obtain ⟨hn, hp, _⟩ := residue_norm_prime_pow_and_degree p
  exact ⟨hp, by rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn⟩

namespace FrobeniusPairingEstimates
namespace PatchedFamilyEstimates

theorem uniform_family_comp_injective {D : Type} [Fintype D] [DecidableEq D] {ν κ} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates D (coordinateModuli γ)) (h : IsLocallyUniform (fun o γ ↦ X γ o)) : IsLocallyUniform (fun o α ↦ X (pos α) o) := by
  classical
  have h' := (DigitProbabilityLemmas.locally_uniform_comp_equiv h
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) _)).joint_uniform_fst
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv h' ((Equiv.ofInjective pos hpos).piCongrLeft _).symm

end PatchedFamilyEstimates

namespace FrobeniusShiftComparison

variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω}

variable (K coordinateModuli a Λ X pos ω W) in
/-- Collects the profile, norm, uniformity, selection, divisibility, and modulus bounds for shifting selected modular samples. -/
structure IsFrobeniusShiftInput : Prop where
  realization_error_le_inv_pow_five : realizationError ≤ (sc.T ^ 5)⁻¹
  stage_profiles_admissible : K.AreFrobeniusProfilesAdmissible coordinateModuli a
  card : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4
  base_modular_samples_uniform : IsLocallyUniform (fun o γ ↦ X γ o)
  realization_norm_sq_le_outer_pow : radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6
  inj : Function.Injective pos
  joint_shift_samples_uniform : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o)))
  dvd : liftedRationalPrime p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * coordinateModuli (pos α) / 4

variable (X pos W) in
/-- A digit renaming realizing the selected modular shifts and fixing the auxiliary samples, with blocks for the selected and auxiliary samples. -/
structure ModularShiftWitness where
  k : DigitRenamingGroup
  src : DigitBlock
  aux : DigitBlock
  hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ
  hkW : renameDigits k (fun o α ↦ W α o) = fun o α ↦ W α o
  hsrc : src.Is (fun o α ↦ X (pos α) o)
  haux : aux.Is (fun o α ↦ W α o)
  hauxX : aux.IsLocalOffBlock (fun o γ ↦ X γ o)
  hsrcW : src.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o))

/-- A finite coordinate renaming realizes the selected modular shifts, fixes the auxiliary samples, and supplies disjointness witnesses for the associated blocks. -/
theorem exists_renaming_of_modular_shift (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) :
    Nonempty (ModularShiftWitness X pos W) := by
  classical
  obtain ⟨hX, hW, hi⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  let A γ := modularBasisCoordinates w.D (coordinateModuli γ)
  let Side := κ → modularBasisCoordinates w.D ω
  let F := w.binaryFormBasisPolynomial 1
  let e (z : Side) := Equiv.addRight fun γ ↦
      if h : ∃ α, pos α = γ then reduceBasisCoords F (coordinateModuli γ) (liftModularBasisVector F (z h.choose))
      else 0
  obtain ⟨k, hk, hkW⟩ := exists_rename_by_dependent_equiv hX hi e
  let sp := ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) A).prodCongr (Equiv.refl Side)).trans
    ((Equiv.prodAssoc ..).trans (((Equiv.ofInjective pos hG.inj).piCongrLeft _).symm.prodCongr (.refl _)))
  obtain ⟨hX, _, hXi⟩ := locally_uniform_pair_iff.1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hG.joint_shift_samples_uniform sp)
  obtain ⟨B, hB, hBi⟩ := hX.exists_lift_of_slice_tuple_mem_up hXi
  obtain ⟨C, hC, hCi⟩ := hW.exists_lift_of_slice_tuple_mem_up hi.symm
  refine ⟨⟨k, B, C, ?_, hkW, hB, hC, hCi, hBi⟩⟩
  intro γ
  funext o
  refine (congrFun (congrFun hk o) γ).trans ?_
  simp only [e, Equiv.coe_addRight, Pi.add_apply, shiftSelectedModularSamples]
  split_ifs <;> first | rfl | exact add_zero _

namespace SpliceComplements

open ValuedFiltration in
theorem block_compatible_of_factors_through {B : DigitBlock} {Γ Δ} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : B.IsLocalOffBlock Z)
    (hf : IsDeterminedBy Z' Z) : B.IsLocalOffBlock Z' :=
  ⟨h.1.local_of_determined_by hf, fun _ _ hxy ↦ hf _ _ (h.2 hxy)⟩

open ValuedFiltration DigitBlock in
/-- Both the auxiliary splice and the auxiliary block top are compatible with the source block's top and dual filtrations. -/
theorem splice_and_top_compatible_source (R : ModularShiftWitness X pos W) (t : κ → ℝ≥0) :
    IsSplitAlongFiltration (R.src.top (w.A.res p.1.P)) (R.src.negateInput (w.A.res p.1.P)) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t) ∧
      IsSplitAlongFiltration (R.src.top (w.A.res p.1.P)) (R.src.negateInput (w.A.res p.1.P)) (R.aux.top (w.A.res p.1.P)) := by
  haveI := w.extended_filtered_system_is_dense
  have hReduce {Γ : Type} {Z : DigitSampleSpace → Γ} (h : R.src.IsLocalOffBlock Z) :
      IsSplitAlongFiltration (R.src.top (w.A.res p.1.P)) (R.src.negateInput (w.A.res p.1.P))
        (kernelPartitionFiltration (w.A.res p.1.P) Z) := by
    rw [← rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p h.1]
    exact (AuxiliaryBlockOrthogonality.reduced_block_facts p R.hsrc
      (compatible_of_generated_away_block ((partitionFiltration_fixed_by_stabilizer h.1).complCoordPartition h))).1
  have hW := block_compatible_of_factors_through R.hsrcW
    (fun _ _ h ↦ congrArg Prod.snd h)
  refine ⟨(FiniteDigitModels.opposite_compatible_set_is_cone (opposite_pairs R.src)).finsetBoxFold ?_, ?_⟩
  · intro α _
    exact (opposite_pairs R.src).is_split_along_smul
      (hReduce (block_compatible_of_factors_through hW
        fun o o' h ↦ by simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, show W α o = W α o' from congrFun h α])) _
  · rw [R.haux.top]
    exact hReduce hW

end SpliceComplements

namespace ReducedSpliceBounds

/-- The perturbing action sends the selected reduced splice to the splice of the perturbed reduced samples. -/
theorem smul_selected_splice_eq_perturbed (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) (R : ModularShiftWitness X pos W) t :
    R.k • fiberResidueSplice w p X pos t = spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (shiftSelectedModularSamples w X pos W (pos α))) t := by
  unfold fiberResidueSplice spliceConfig
  rw [smul_finset_box_fold]
  congr 1
  funext α
  have hloc : Loc (reduceModularSample p (X (pos α))) :=
    hG.base_modular_samples_uniform.1.comp (fun x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (x (pos α))))
  rw [smul_comm, smul_partitionFiltration R.k hloc]
  simp only [← R.hk (pos α)]
  rfl

end ReducedSpliceBounds

namespace IndependentResidueSplices

private abbrev residueSample (w : ShuktaAnalyticData L) (p : LiftedFiltration L)
    {N : ℕ} (z : modularBasisCoordinates w.D N) :=
  Ideal.Quotient.mk (RingHom.ker p.1.ι) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) z)

open RingHom in
private theorem uniform_residue_sample (w : ShuktaAnalyticData L) (p : LiftedFiltration L)
    {N : ℕ} [NeZero N] [Fintype (𝓞 L ⧸ RingHom.ker p.1.ι)] (hP : liftedRationalPrime p ∣ N)
    {Y : DigitSampleSpace → modularBasisCoordinates w.D N} (hY : IsLocallyUniform Y) :
    IsLocallyUniform (fun o ↦ residueSample w p (Y o)) := by
  obtain ⟨R, _, e, he⟩ := ModularLiftReduction.exists_modular_residue_product_equiv (w.binaryFormBasisPolynomial 1) p.1.ι hP
  have h : IsLocallyUniform (commonRefinement (fun o ↦ (e (Y o)).1) fun o ↦ (e (Y o)).2) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hY e
  simpa only [he, residueSample] using (locally_uniform_pair_iff.1 h).1

end IndependentResidueSplices

namespace SpliceAbsorption

end SpliceAbsorption

namespace ReducedSpliceBounds

open RingHom IndependentResidueSplices in
/-- In the reduced system, boxing with the source top absorbs the source-coordinate shifts in the splice. -/
theorem reduced_splice_add_box_source_top (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) (R : ModularShiftWitness X pos W) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    spliceConfig (w.A.res p.1.P) (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) t ⊞₂ R.src.top (w.A.res p.1.P) =
      spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t ⊞₂ R.src.top (w.A.res p.1.P) := by
  classical
  haveI : w.W.IsDense := w.toExt.extended_filtered_system_is_dense
  letI := residueQuotientFintype p
  let Q {m} := residueSample w p (N := m)
  let E o α := Q (W α o)
  let Z o α := X (pos α) o
  let f (z : ∀ α, modularBasisCoordinates w.D (coordinateModuli (pos α))) α := Q (z α)
  obtain ⟨-, hW, hI⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  obtain ⟨huW, hiW⟩ := locally_uniform_pi_iff.1 hW
  have hu := locally_uniform_pi_iff.2
    ⟨fun α ↦ uniform_residue_sample w p hG.dvd (huW α),
      jointly_indep_comp hiW fun _ ↦ Q⟩
  have hi :=
    hI.symm.mono (fun _ _ h ↦ congrArg (fun v α ↦ Q (v α)) h)
      (fun _ _ h ↦ congrArg (fun v α ↦ v (pos α)) h)
  let F (s : _ → κ → 𝓞 L ⧸ ker p.1.ι) α o := kerLift p.1.ι ((E o + s (Z o)) α)
  have reduce s :
      w.toNumberFieldLocalShuktaData.reduceFiltration p (spliceConfig w.W (F s) t ⊞₂ R.src.top w.W) =
        spliceConfig (w.A.res p.1.P) (F s) t ⊞₂ R.src.top (w.A.res p.1.P) := by
    have h := hi.shearTransform hu fun z ↦ Equiv.addRight (s z)
    have hI :=
      h.2.mono (fun _ _ e ↦ congrArg (fun y α ↦ kerLift p.1.ι (y α)) e) (fun _ _ e ↦ e)
    have hF : IsIndependentDigitFamily (F s) :=
      jointly_indep_comp (locally_uniform_pi_iff.1 h.1).2 fun _ ↦ kerLift p.1.ι
    rw [R.hsrc.top, R.hsrc.top, PerturbationPreparations.reduce_box_indep_partition w p
      (EquivariantRankArrow.splice_config_fixed_by_stabilizer w.toNumberFieldLocalShuktaData (F s) t hF.1)
      (SpliceCentering.splice_config_mean_eq_zero w.W hF.1 t) hI R.hsrc.localExpansion,
      exists_scaled_lift_of_error_bound (w := w) p hF hF.1 t]
  have hl : (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) = F f := by
    funext α o
    simp only [F, f, E, Z, Pi.add_apply, map_add]
    exact add_comm ..
  have hr : (fun α ↦ reduceModularSample p (W α)) = F (fun _ ↦ 0) := by
    funext α o
    simp only [F, E, Pi.add_apply, Pi.zero_apply, add_zero]
    rfl
  rw [hl, hr, ← reduce f, ← reduce (fun _ ↦ 0)]
  congr 1
  have hk s : spliceConfig w.W (F s) t = spliceConfig w.W (fun α o ↦ (E o + s (Z o)) α) t :=
    finset_box_fold_congr_on fun α _ ↦ congrArg (t α • ·)
      (partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg (kerLift p.1.ι) h)
        (fun _ _ h ↦ kerLift_injective _ h))
  simp only [hk, R.hsrc.top]
  let D := w.toNumberFieldLocalShuktaData
  let G := fun _ : κ ↦ 𝓞 L ⧸ ker p.1.ι
  simpa only [one_smul, add_zero] using box_shift_eq_of_le_scaled_partition
    (splice_regular_and_order_bounds (h := D) (G := G) t).eqv
    (interpolated_family_le_partition (h := D) (G := G) (s₀ := 1) ht) hu hi f

end ReducedSpliceBounds

namespace SpliceComplements

/-- The auxiliary block top pairs nonnegatively with the selected reduced splice. -/
theorem aux_top_splice_pairing_nonneg (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) (R : ModularShiftWitness X pos W) (t : κ → ℝ≥0) :
    0 ≤ conePairing (R.aux.top (w.A.res p.1.P)) (fiberResidueSplice w p X pos t) := by
  unfold fiberResidueSplice spliceConfig
  refine (Finset.sum_nonneg fun α _ ↦ ?_).trans (pairing_finset_box_fold _ _ _)
  have hI : Indep (fun o α ↦ W α o) (reduceModularSample p (X (pos α))) :=
    (locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform).2.2.symm.mono
      (fun _ _ h ↦ h) (fun _ _ h ↦ by
        simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, congrFun h (pos α)])
  rw [R.haux.top, cone_pairing_smul_right, (partition_joint_eq_box_of_indep hI).2, mul_zero]

end SpliceComplements


section

/-- The auxiliary sample space has logarithmic size at most the square of the comparison base. -/
theorem aux_log_card_le (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) :
    Real.log (Fintype.card (κ → modularBasisCoordinates w.D ω)) ≤ comparisonBase ^ 2 := by
  have hT := sc.hundred_le_scale
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
  have hτ := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le (by positivity)) ((div_le_one (by linarith)).2 (by linarith [sc.errorParam_le_one_div_hundred])))
  have hlog (α : κ) : (Fintype.card w.D : ℝ) * Real.log ω ≤ comparisonBase := by
    have hQ : (ω : ℝ) ≤ coordinateModuli (pos α) := (le_mul_of_one_le_left (by positivity) hd).trans
      ((hG.side α).trans (by grw [hτ]; linarith [Nat.cast_nonneg (α := ℝ) (coordinateModuli (pos α))]))
    grw [Real.log_le_log (Nat.cast_pos.2 (NeZero.pos ω)) hQ]
    exact (hG.stage_profiles_admissible.2 (pos α)).2.2
  classical
  calc
    _ = ∑ _ : κ, (Fintype.card w.D : ℝ) * Real.log ω := by
      simp only [Fintype.card_fun, w.card_modular_basis_coordinates, Nat.cast_pow, Real.log_pow,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum fun α _ ↦ hlog α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right K.card (by linarith [K.outer_scale_ge_hundred])

open Nat in
/-- Bounds the norms of the auxiliary block and selected splice and shows that both weighted perturbation error terms decay as required. -/
theorem perturbation_norm_and_error_bounds (hc : 11 ≤ c) (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) (R : ModularShiftWitness X pos W) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
      radialNorm (R.aux.top (w.A.res p.1.P)) ≤ comparisonBase ^ 2 ∧ radialNorm (fiberResidueSplice w p X pos t) ≤ comparisonBase ∧
        100 * sc.e * (3 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * fanoBound (sc.τ / 4) sc.T) * (2 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  have hB := K.outer_scale_ge_hundred
  have hT := sc.hundred_le_scale
  have hT0 : 0 < sc.T := by linarith
  have hKappa := K.card
  have he0 := sc.entropy_drop_pos
  have hx : 400 * comparisonBase ^ 4 ≤ sc.T := by
    rw [K.T_eq]; nlinarith [pow_le_pow_left₀ (by norm_num) hB 26, pow_pos (by linarith : (0 : ℝ) < comparisonBase) 4]
  have hErr : sc.e * (400 * comparisonBase ^ 4) ≤ sc.T ^ (-10 : ℤ) := by
    rw [zpow_neg]
    calc _ ≤ (sc.T ^ 11)⁻¹ * sc.T :=
          mul_le_mul (K.scale_capacity_bound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hc))) hx (by positivity) (by positivity)
      _ = _ := by rw [pow_succ, mul_inv, inv_mul_cancel_right₀ (by positivity)]; rfl
  have he1 := sc.error_le_scale_bound.trans ((div_le_one hT0).2 (by linarith))
  have hTop : radialNorm (R.aux.top (w.A.res p.1.P)) ^ 2 ≤ comparisonBase ^ 2 := by
    rw [R.haux.top, norm_sq_partitionFiltration R.haux.localExpansion]
    exact (entropy_le_log_fintype_card R.haux.localExpansion).trans (aux_log_card_le hG)
  have hlog : Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ comparisonBase := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    rw [(residue_degree_pos_and_card p).2, Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast p.1.P.2.one_lt.le)
      (w.card_basis_index_eq_finrank ▸ (residue_norm_prime_pow_and_degree p).2.2)).trans K.prime_pow_basis_card_le_scale
  have hA : radialNorm (fiberResidueSplice w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
    classical
    have hI := (locally_uniform_pi_iff.mp (PatchedFamilyEstimates.uniform_family_comp_injective
      coordinateModuli pos hG.inj X hG.base_modular_samples_uniform)).2
    have hC :=
      jointly_indep_comp hI (fun _ x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x))
    have hKP : ∃ a : primeFieldAlgClosure p.1.P, a ≠ 0 ∧ a ≠ 1 := by
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure p.1.P))
      exact ⟨a, by simpa using ha⟩
    letI := residueQuotientFintype p
    rw [fiberResidueSplice, ← cone_pairing_self]
    erw [fourier_convolution_restriction _ hKP hC hC.1]
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have h1 : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
    have hY := (hI.1 α).comp (IndependentResidueSplices.residueSample w p)
    exact (mul_le_of_le_one_left (entropy_pair_decomposition _) (mul_le_one₀ h1 (NNReal.coe_nonneg _) h1)).trans
      ((entropy_le_of_fiber_imp hY (fun _ _ e ↦
        (RingHom.sub_mem_ker_iff p.1.ι).mp (Ideal.Quotient.eq.mp e))).trans (entropy_le_log_fintype_card hY))

  replace hA := hA.trans (mul_le_mul hKappa hlog (Real.log_natCast_nonneg _) (by linarith))
  have h1 := radial_norm_nonneg (R.aux.top (w.A.res p.1.P))
  have h2 := radial_norm_nonneg (fiberResidueSplice w p X pos t)
  have hf : fanoBound (sc.τ / 4) sc.T ≤ 2 * sc.e :=
    have hTau := sc.mismatch_tolerance_pos
    (remainder_entropy_le_of_modulus_ratio hT he0 sc.error_le_scale_bound (by positivity)
      (by linarith [sc.mismatch_le_error_ratio_pow])).trans (div_le_self (by positivity) (by linarith))
  have h0 : 0 ≤ fanoBound (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  have h23 : comparisonBase ^ 2 ≤ comparisonBase ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h34 : comparisonBase ^ 3 ≤ comparisonBase ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨by nlinarith, by nlinarith, (show 100 * sc.e * (3 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ sc.e * (400 * comparisonBase ^ 4) by nlinarith).trans hErr, ?_⟩
  calc _ ≤ comparisonBase * (2 * (2 * sc.e)) * (3 * comparisonBase ^ 3) := by gcongr <;> linarith
    _ ≤ sc.e * (400 * comparisonBase ^ 4) := by nlinarith
    _ ≤ _ := hErr

end

end FrobeniusShiftComparison

namespace TowerStageArithmetic

theorem stage_modulus_eq_of_positive_index {κ} {Ps : Finset (LiftedFiltration L)} g T n (q : κ → ℕ) p
    (α : κ) {j} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    frobeniusStageModulus (Ps := Ps) g T n q (frobeniusStageIndex p j α) = roundedStageModulus (liftedRationalPrime p.1) (frobeniusRoundingThreshold g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [frobeniusStageIndex, if_neg h0, frobeniusStageModulus, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

/-- Bounds the residue prime, comparison scale, and auxiliary tower modulus and gives the fourth-power upper estimate on that modulus. -/
theorem tower_modulus_base_bounds {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc₂ : DigitApproximationScales} {g : IsScaledIntegral} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc₂ (extendScaleGrid g T) T σ p κ) (hβ : 1 ≤ g.β)
    (hContextModulusFormula : K.Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T)) :
    2 ≤ liftedRationalPrime p ∧ 1 < frobeniusRoundingThreshold g T ∧ 100 ≤ T ∧ (ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) := by
  have hT := K.outer_scale_ge_hundred
  have hx : 1 < frobeniusRoundingThreshold g T := by
    unfold frobeniusRoundingThreshold
    exact one_lt_pow₀ (by nlinarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ T)]) (by norm_num)
  have hp := p.1.P.2.two_le
  exact ⟨hp, hx, hT, hContextModulusFormula ▸ K.rounding_parameter_le_fourth_pow,
    by exact_mod_cast hx.le.trans (ceiling_prime_power_bounds hp hx).1⟩


end TowerStageArithmetic

namespace SpliceEntropyBounds

open Set Set in
/-- Bounds the distance between two splices by the weighted Fano error from coordinatewise disagreement and range cardinality. -/
theorem dist_splice_le_weighted_fano {h : NumberFieldLocalShuktaData L} {κ} [Fintype κ] {Γ} (Z Z' : κ → DigitSampleSpace → Γ) (integerNodeProjectiveConv : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N} (hN : ∀ α, (range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (range (Z' α)).ncard ≤ N) {τ'} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, uniformEventProb (fun o ↦ Z α o ≠ Z' α o) ≤ τ') t :
    dist (spliceConfig h.W Z t) (spliceConfig h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * entropyMismatchRadius τ' (Real.log N)) := by
  unfold spliceConfig
  refine (dist_finset_box_fold_le_sum _ _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [dist_scale_cone_points]
  exact mul_le_mul_of_nonneg_left (dist_partition_le_of_mismatch_prob h.W (integerNodeProjectiveConv α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

open Real Set in
/-- Bounds the norm of a splice by the sum of its weights times the square root of the logarithmic range bound. -/
theorem splice_norm_le_weighted_sqrt_log {h : NumberFieldLocalShuktaData L} {κ} [Fintype κ] {Γ} (Z : κ → DigitSampleSpace → Γ) (integerNodeProjectiveConv : ∀ α, Loc (Z α)) {N}
    (hN1 : 1 ≤ N) (hN : ∀ α, (range (Z α)).ncard ≤ N) t :
    radialNorm (spliceConfig h.W Z t) ≤ ∑ α, (t α : ℝ) * sqrt (log N) := by
  unfold spliceConfig
  have hb := dist_finset_box_fold_le_sum Finset.univ
    (fun α ↦ t α • kernelPartitionFiltration h.W (Z α)) (fun _ ↦ 0)
  rw [finset_box_fold_eq_zero (s := Finset.univ) (u := fun _ : κ ↦ (0 : h.W.M.F)) (fun _ _ ↦ rfl)] at hb
  change radialNorm _ ≤ ∑ α, radialNorm _ at hb
  refine hb.trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [radial_norm_smul, ← sqrt_sq (radial_norm_nonneg (kernelPartitionFiltration h.W (Z α))),
    norm_sq_partitionFiltration (W := h.W) (integerNodeProjectiveConv α)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (NNReal.coe_nonneg _)
  letI := (integerNodeProjectiveConv α).finite_range_of_finite_dependence.fintype
  let Y o : range (Z α) := ⟨Z α o, mem_range_self o⟩
  have hY : Loc Y := (integerNodeProjectiveConv α).local_of_determined_by fun _ _ h ↦ Subtype.ext h
  refine ((entropy_le_of_fiber_imp hY fun _ _ h ↦ congrArg Subtype.val h).trans (entropy_le_log_fintype_card hY)).trans ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact TensorValuations.FiltrationTensorCounts.log_nat_cast_mono (hN α)

end SpliceEntropyBounds

namespace DisjointCoordinateFactors

open Finset in
private theorem sigma_mem_injective {κ ν : Type} {S : κ → Finset ν}
    (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    Function.Injective (fun p : Σ α, S α ↦ (p.2 : ν)) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  change x.1 = y.1 at h
  have e : a = b := by
    by_contra hab
    exact disjoint_left.1 (hS hab) x.2 (h ▸ y.2)
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext h)

end DisjointCoordinateFactors

namespace ResidueDifferenceIndependence

open RingHom FrobeniusShiftComparison in
/-- The difference of two residues is independent of the first sample when the pair is uniform and the second modulus is divisible by the prime. -/
theorem indep_residue_sub_of_uniform_pair (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D q'} (hXY : IsLocallyUniform (commonRefinement X Y)) (hP : liftedRationalPrime p ∣ q') :
    Indep (fun o ↦ reduceModularSample p X o - reduceModularSample p Y o) X := by
  letI := residueQuotientFintype p
  obtain ⟨_, hu, hi⟩ := locally_uniform_pair_iff.1 hXY
  let Q {n} := IndependentResidueSplices.residueSample w p (N := n)
  have hs := ((hi.symm.mono (fun _ _ h ↦ congrArg Q h) (fun _ _ e ↦ e)).shearTransform
    (IndependentResidueSplices.uniform_residue_sample w p hP hu)
    fun x ↦ Equiv.subLeft (Q x)).2
  refine hs.mono (fun _ _ h ↦ ?_) (fun _ _ e ↦ e)
  simpa only [Equiv.subLeft_apply, Q, map_sub, IndependentResidueSplices.residueSample, kerLift_mk,
    reduceModularSample,
    ShuktaAnalyticData.liftBasisVariable] using congrArg (kerLift p.1.ι) h

end ResidueDifferenceIndependence

namespace ResidueSubtractionPairing

open Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.FiniteDigitModels DisjointCoordinateFactors ResidueDifferenceIndependence


theorem reduce_sample_eq_of_value_eq p {w : ShuktaAnalyticData L} {N} (Z : DigitSampleSpace → modularBasisCoordinates w.D N) {o o'} (h : Z o = Z o') :
    reduceModularSample p Z o = reduceModularSample p Z o' := by
  simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, h]

open Function in
/-- The place pairing of the splice with one residue difference is bounded by the pairing of the splice with that coordinate replaced. -/
theorem subtracted_splice_pairing_le_replaced (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {sc : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ}
    [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform fun o γ ↦ X γ o) {x y} (hxy : x ≠ y) (hPlaceCompat : liftedRationalPrime p ∣ coordinateModuli y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (update (fun α ↦ reduceModularSample p (X (pos α))) α₀
        (fun o ↦ reduceModularSample p (X x) o - reduceModularSample p (X y) o)) s)) ≤
      (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) (localResidueSplicePoint w p X (update pos α₀ y) s) := by
  classical
  subst x
  haveI := w.toExt.extended_filtered_system_is_dense
  have hu := (locally_uniform_pi_iff.1 hX).1
  let x := pos α₀
  let A (γ : ν) := reduceModularSample p (X γ)
  let U := update (A ∘ pos) α₀
  let F := fun o ↦ A x o - A y o
  let R := fun α o ↦ if α = α₀ then X x o else 0
  let S : κ → Finset ν := fun α ↦ if α = α₀ then {x, y} else {pos α}
  have hx α (ha : α ≠ α₀) : pos α ≠ x := hpos.ne ha
  have hy' α : pos α ≠ y := fun h ↦ hy ⟨α, h⟩
  have hS : Pairwise fun α β ↦ Disjoint (S α) (S β) := by
    intro α β hab
    by_cases hAlpha : α = α₀ <;> by_cases hBeta : β = α₀
      <;> simp_all [S, hpos.ne hab]
  have hA (γ : ν) : IsDeterminedBy (A γ) (X γ) := fun _ _ ↦ reduce_sample_eq_of_value_eq p (X γ)
  have hi := (locally_uniform_comp_equiv hX
    (Equiv.piSplitAt x (fun γ ↦ modularBasisCoordinates w.D (coordinateModuli γ)))).indep_generated_of_disjoint_supports
  have hxy' := UniformCoordinatePairs.uniform_pair_of_distinct_coordinates X hX hxy
  have hSX : IsIndependentDigitFamily (fun α o (γ : S α) ↦ X γ o) :=
    (locally_uniform_pi_iff.1 (locally_uniform_comp_equiv
      (PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli _ (sigma_mem_injective hS) X hX)
      (Equiv.piCurry (β := fun α ↦ ↥(S α)) fun _ γ ↦ modularBasisCoordinates w.D (coordinateModuli γ)))).2
  have hpair (V : DigitSampleSpace → primeFieldAlgClosure p.1.P)
      (hf : IsDeterminedBy V (commonRefinement (X x) (X y))) (hi : Indep V (X x)) :=
    have hJ : IsIndependentDigitFamily (fun α ↦ commonRefinement (U V α) (R α)) := by
      refine IsIndependentDigitFamily.of_coordwise_factors hSX ?_
      intro α o o' h
      by_cases hAlpha : α = α₀
      · subst α
        have h1 := congrFun h ⟨x, by simp [S]⟩
        have h2 := congrFun h ⟨y, by simp [S]⟩
        simp [commonRefinement, U, R, h1, hf o o' (Prod.ext h1 h2)]
      · have h1 := hA _ o o' (congrFun h ⟨pos α, by simp [S, hAlpha]⟩)
        simp [commonRefinement, U, R, hAlpha, h1]
    And.intro hJ (splice_joint_eq_box_of_indep (h := w.toNumberFieldLocalShuktaData) _ _ hJ (fun α ↦ by
      by_cases hAlpha : α = α₀
      · subst α; simpa [U, R] using hi
      · simp only [U, update_of_ne hAlpha, comp_apply, R, if_neg hAlpha]
        exact (DigitProbability.indep_const_of_local ((hu (pos α)).1.local_of_determined_by (hA _))).mono
          (determined_by_refl _) (fun _ _ _ ↦ rfl)) s)
  obtain ⟨hJF, hEF⟩ := hpair F
    (fun o o' h ↦ congrArg₂ (· - ·) (hA x o o' (congrArg Prod.fst h)) (hA y o o' (congrArg Prod.snd h)))
    (indep_residue_sub_of_uniform_pair w p hxy' hPlaceCompat)
  have ⟨hJY, hEY⟩ := hpair (A y) (fun o o' h ↦ hA y o o' (congrArg Prod.snd h))
    (hxy'.indep_generated_of_disjoint_supports.symm.mono (hA y) (determined_by_refl _))
  obtain ⟨B, hB, hBc⟩ := (hu x).exists_lift_of_slice_tuple_mem_up hi
  have hRs : spliceConfig w.W R s = s α₀ • B.top w.W := by
    rw [hB.top]
    unfold spliceConfig
    rw [finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α₀) (fun i _ hi ↦ by simp [R, hi, partitionFiltration_const, smul_cone_origin])]
    simp [R]
  have he : spliceConfig w.W (U F) s ⊞₂ s α₀ • B.top w.W =
      spliceConfig w.W (U (A y)) s ⊞₂ s α₀ • B.top w.W := by
    rw [← hRs, ← hEF, ← hEY]
    refine FiniteDigitModels.finset_box_fold_congr_on fun j _ ↦ ?_
    by_cases hj : j = α₀
    · subst j
      congr 1
      apply partitionFiltration_eq_of_mutual_factor <;> intro o o' h <;>
        simp only [commonRefinement, U, R, update_self, if_pos rfl, Prod.mk.injEq] at h ⊢ <;>
        exact ⟨by simpa [F, hA x o o' h.2, sub_right_inj] using h.1, h.2⟩
    · simp [U, hj]
  let b := (w.toPlaceEmbedding p).b (Λ.toRealCoordinates X) ∘ (w.toPlaceEmbedding p).centeredFiltrationLift
  change b (spliceConfig w.W (U F) s) ≤ b (spliceConfig w.W (A ∘ update pos α₀ y) s)
  rw [comp_update A pos α₀ y]
  have hOff γ (hGamma : γ ≠ x) : B.IsLocalOffBlock (X γ) :=
    FrobeniusShiftComparison.SpliceComplements.block_compatible_of_factors_through hBc
      (fun _ _ h ↦ congrFun h ⟨γ, hGamma⟩)
  have hc := (DigitBlock.is_closed_cone_away_from_block (W := w.W) B).1
  have hOffA γ (hGamma : γ ≠ x) : B.IsOffDivisor w.W (kernelPartitionFiltration w.W (A γ)) := by
    have hl := FrobeniusShiftComparison.SpliceComplements.block_compatible_of_factors_through (hOff γ hGamma) (hA γ)
    exact (partitionFiltration_fixed_by_stabilizer hl.1).complCoordPartition hl
  have hU : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (spliceConfig w.W (U (A y)) s) := by
    refine DigitBlock.compatible_of_generated_away_block (hc.finsetBoxFold fun j _ ↦ hc.smul _ _ ?_)
    rw [show U (A y) = A ∘ update pos α₀ y from (comp_update A pos α₀ y).symm]
    apply hOffA
    by_cases hj : j = α₀
    · simpa [hj] using hxy.symm
    · simpa [hj] using hpos.ne hj
  have hLambda γ : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (Λ.part γ (X γ)) := by
    by_cases hGamma : γ = x
    · subst γ
      exact DigitBlock.compatible_of_block_supported (block_support_of_input_fixed hB (Λ.fix _ _ (hu _)))
    · exact DigitBlock.compatible_of_generated_away_block ((Λ.fix γ _ (hu γ)).complCoordPartition (hOff γ hGamma))
  have hOpp := block_top_and_opposite w.toNumberFieldLocalShuktaData B
  exact place_pairing_le_of_box_eq p
    (bounded_splice_of_indep_family _ (jointly_indep_comp hJF fun _ ↦ Prod.fst) s)
    (bounded_splice_of_indep_family _ (jointly_indep_comp hJY fun _ ↦ Prod.fst) s)
    (by rw [hB.top]; exact (finite_support_image_of_local_expansion (hu x).1).smul _)
    ((finite_support_image_negate_input B).smul _) (hOpp.smul _) he
    (hOpp.is_split_along_scale_pair hU _)
    (hOpp.is_split_along_scale_pair ((opposite_compatible_set_is_cone hOpp).finsetBoxFold fun γ _ ↦ hLambda γ) _)
    (AdmissibleBoxSums.admissible_finset_box_sum w _ fun γ _ ↦ Λ.replication_bound γ _ (hu γ)).slopeMoment

end ResidueSubtractionPairing

namespace SelectedResidueSplices

/-- A splice of residue samples selected injectively from a uniform family satisfies the local replication condition. -/
theorem selected_residue_splice_is_replicable (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {ν} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ}
    [∀ γ, NeZero (coordinateModuli γ)] (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform fun o γ ↦ X γ o) {κ} [Fintype κ]
    pos (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (spliceConfig w.W (fun α ↦ reduceModularSample p (X (pos α))) s) := by
  classical
  exact bounded_splice_of_indep_family (h := w.toNumberFieldLocalShuktaData) _
    (jointly_indep_comp ((locally_uniform_pi_iff.1
      (PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos hpos X hX)).2)
      fun _ x ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) x)) s

end SelectedResidueSplices

section

namespace TowerStageArithmetic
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

open Finset Nat in
theorem rescaled_step_prefix_aggregate_eq g T A : (rescaleStepBoxUnion g T A).prefixAggregate = A.prefixAggregate := by
  funext m μ
  simp only [StepBoxUnion.prefixAggregate, rescaleStepBoxUnion, extendScaleGrid]
  rw [sum_range_add]
  simp only [not_lt_zero, not_lt_of_ge (le_add_right _ _), if_false, sum_const_zero, add_zero]
  exact sum_congr rfl fun i hi ↦ by simp only [if_pos (mem_range.1 hi)] <;> rfl

/-- The step window transfers to the rescaled tower weights when the two stage profiles agree off the selected automorphism. -/
theorem rescaled_step_window_of_stage_profiles {κ : Type} {Ps : Finset (LiftedFiltration L)} {g T σ} (hσ : σ ≠ 1)
    {n iA tileEnd} {S : κ → StepBoxUnion g} {p} {α : κ} {j₁ j₂} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) {τ lo hi} :
    let A := translatedFamilyGrowth g σ n (iA α) (tileEnd α) (shearSplitIndex g (iA α) (liftedRationalPrime p.1)) (S α)
    (∀ τ', τ' ≠ τ → A j₂ τ' = A j₁ τ') ∧ IsUnitDepthDropOnWindow (A j₁ τ) (A j₂ τ) lo hi →
    IsProfileDropAtAutomorphism (g := extendScaleGrid g T) (frobeniusStageProfile (Ps := Ps) g σ n iA tileEnd S)
      (frobeniusStageIndex p j₁ α) (frobeniusStageIndex p j₂ α) τ lo hi := by
  rintro A ⟨hoff, hdrop⟩
  let R := rescaleStepBoxUnion g T
  have hagg {j} (hj : j ≤ 2 * n + 1) τ' :=
    (stage_weight_eq_prefix_aggregate g hσ n iA tileEnd S p α hj τ').trans
      (rescaled_step_prefix_aggregate_eq g T (A j τ')).symm
  refine ⟨fun τ' ↦ R (A j₁ τ'), fun τ' ↦ R (A j₂ τ'), hagg h₁, hagg h₂,
    fun τ' h ↦ congrArg R (hoff τ' h), fun _ ↦ rfl, fun i ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hdrop i
    by_cases hi : i < g.K
    · simp only [R, rescaleStepBoxUnion, if_pos hi]
      exact ⟨h1, h2, h3, h4⟩
    · simp only [R, rescaleStepBoxUnion, if_neg hi]
      exact ⟨h1, le_rfl, by omega, fun h ↦ h rfl |>.elim⟩

open Nat Nat in
/-- Dividing in two steps gives a rounded value within a factor of two of the first quotient. -/
theorem tower_trimmed_modulus_bounds {q d a : ℕ} (ha : 0 < a) (hf : 0 < q / (d * a)) :
    a * (q / (d * a)) ≤ q / d ∧ q / d ≤ 2 * (a * (q / (d * a))) := by
  rw [← Nat.div_div_eq_div_mul] at hf ⊢
  refine ⟨Nat.mul_div_le _ _, (Nat.lt_mul_div_succ _ ha).le.trans ?_⟩
  rw [mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

end TowerStageArithmetic

end

namespace ResidueDegreeFacts

theorem one_le_residue_degree (p : LiftedFiltration L) : 1 ≤ liftedResidueDegree p := (residue_degree_pos_and_card p).1

end ResidueDegreeFacts

section

open PolynomialFiltrations


namespace FrobeniusNormBounds

open NNReal Finset in
theorem binary_box_profile_eq_zero_or_one g iA Q m μ :
    residueWindowProfile g iA Q m μ = 0 ∨ residueWindowProfile g iA Q m μ = 1 := by
  unfold residueWindowProfile IsScaledIntegral.intervalBlockDigitProfile
  split_ifs with hm
  · by_cases h : iA + 1 ≤ residueWindowEnd g iA Q
    · let I := Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((residueWindowEnd g iA Q : ℝ) * g.η))
      have hc : ((∑ i ∈ Ico (iA + 1) (residueWindowEnd g iA Q),
          (g.encodedInput i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          I.indicator (fun _ ↦ (1 : ℝ)) μ := by
        simpa only [coe_sum, coe_indicator, Pi.one_apply, coe_one] using
          TiledWindowSupport.sum_grid_cell_indicator_eq_Ioc g h μ
      rcases Set.indicator_eq_zero_or_self I (fun _ ↦ (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (coe_eq_one.mp (hc.trans h1))
    · left
      rw [Ico_eq_empty (by omega), sum_empty]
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
  refine ⟨fun ⟨x, τ⟩ ↦ ?_, hQ⟩
  have h := (PlacedProfileAdmissibility.admissible_placed_profiles_inl K
    (Sum.elim (coordinateModuli ∘ pos) fun _ ↦ coordinateModuli x) (by rintro (α | _) <;> apply hQ)).1
  by_cases hx : ∃ α, pos α = x
  · obtain ⟨α, rfl⟩ := hx
    simpa only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, hpos.extend_apply,
      Sum.inl_injective.extend_apply] using h (.inl α, τ)
  · have h0 : ¬ ∃ α, Sum.inl α = (Sum.inr () : κ ⊕ Unit) := by simp
    simpa only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, Function.extend_apply' _ _ _ hx,
      Function.extend_apply' _ _ _ h0, Pi.zero_apply] using h (.inr (), τ)

end FrobeniusComparisonData.ComparisonPlacedProfiles

namespace FrobeniusComparisonData.PlacedProfileSwap

open Equiv Function in
open scoped Classical in
/-- Updating an injective placement to a fresh target is equivalent to swapping the source and target weight indices at the selected automorphism. -/
theorem placed_profile_update_eq_comp_swap {κ ν} (pos : κ → ν) (hpos : Injective pos) α₀ x y
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) componentProfiles :
    ShuktaAnalyticData.extendSingleAutomorphismProfiles (update pos α₀ y) σ componentProfiles = ShuktaAnalyticData.extendSingleAutomorphismProfiles pos σ componentProfiles ∘ swap (x, σ) (y, σ) := by
  classical
  subst x
  have hplace : update pos α₀ y = swap (pos α₀) y ∘ pos := by
    funext i
    by_cases hi : i = α₀
    · subst i
      rw [update_self, comp_apply, swap_apply_left]
    · rw [update_of_ne hi, comp_apply, swap_apply_of_ne_of_ne (hpos.ne hi) (fun h ↦ hy ⟨i, h⟩)]
  funext ⟨γ, τ⟩
  by_cases hTau : τ = σ
  · subst τ
    have hpair : swap (pos α₀, σ) (y, σ) (γ, σ) = (swap (pos α₀) y γ, σ) := by
      simp only [swap_apply_def, Prod.mk.injEq, and_true]
      split_ifs <;> rfl
    simp only [comp_apply, hpair, ShuktaAnalyticData.extendSingleAutomorphismProfiles, ite_true, hplace]
    rw [hpos.extend_comp (swap (pos α₀) y).injective]
    change extend (swap (pos α₀) y) (extend pos componentProfiles 0) 0 γ = _
    simpa only [swap_apply_self] using
      (swap (pos α₀) y).injective.extend_apply (extend pos componentProfiles 0) 0 (swap (pos α₀) y γ)
  · rw [comp_apply, swap_apply_of_ne_of_ne (fun h ↦ hTau (congrArg Prod.snd h))
      (fun h ↦ hTau (congrArg Prod.snd h))]
    simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, if_neg hTau]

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
  obtain ⟨⟨⟨-, hTau⟩, -, -, hTBeta, hlo, -, -, -, -⟩, -⟩ := K.scale_capacity_bound
  obtain ⟨-, hn, hYe, hTe, -⟩ := K.projective_scale_parameters_eq
  obtain ⟨hN0, hdvd, hAN, hlogN⟩ := hN
  rw [hYe, hn, hTe] at hAN
  have hT := K.T_eq
  have hC := K.outer_scale_ge_hundred
  have hT1 := sc.hundred_le_scale
  have hBeta0 := g.base_scale_pos
  have hfc0 := w.uniform_field_degree_estimates.hundred
  have hBetaT := (le_self_pow₀ (by linarith) (by omega)).trans hTBeta
  have hBetaT1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hCT : comparisonBase ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hBetaC := mul_le_mul (hT1.trans hBetaT) hC (by norm_num) hBeta0.le
  obtain ⟨P0, hP0⟩ := sc.primeSupport_nonempty
  obtain ⟨hl, hu⟩ := sc.has_bounded_filtration_support P0 hP0
  have hlogBeta := (Real.log_le_log (by positivity)
    ((mul_le_mul_of_nonneg_left hCT hBeta0.le).trans ((le_self_pow₀ hBetaT1 (by omega)).trans
      (hlo.trans (hl.trans hu))))).trans sc.log_upperY_le_scaleT
  let R := K.Γ
  let r := (R : ℝ)
  have h43 : 4 * comparisonBase ^ 3 ≤ g.β := by
    rw [hT] at hBetaT
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ comparisonBase) (by decide : 4 ≤ 30),
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ comparisonBase ^ 3)]
  have hTaur : 4 * comparisonBase ^ 6 ≤ sc.τ * r := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (h43.trans (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0))) (show 0 ≤ comparisonBase ^ 3 by positivity),
      mul_le_mul_of_nonneg_left K.cube_scale_le_rounding_parameter sc.mismatch_tolerance_pos.le,
      mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hBeta0).1 hTau)
        (show 0 ≤ g.β ^ 2 * comparisonBase ^ 3 by positivity)]
  have hp := (le_self_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le) w.card_basis_index_pos.ne').trans K.prime_pow_basis_card_le_scale
  have hfc : w.fieldConstant ≤ comparisonBase := by linarith [K.prime_gt_field_complexity]
  have hd := w.card_basis_index_le_field_constant.trans hfc
  generalize hA : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at hAN
  have hA1 := hA ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY) (Real.one_le_rpow hBetaT1 (Nat.cast_nonneg _))
  have hr2 : 2 ≤ r := le_trans (by linarith) ((le_self_pow₀ (by linarith) (by norm_num)).trans K.cube_scale_le_rounding_parameter)
  have hr1 : 1 ≤ r := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have hR0 := Nat.cast_pos.mp hr0
  have hN4 := (le_mul_of_one_le_left (by positivity) hA1).trans hAN
  have hM (M : ℕ) (h0 : 0 < M) (hAM : A ≤ M) (hMN : M ≤ N) : K.IsFrobeniusModulus M :=
    ⟨h0.ne', by rwa [hYe, hn, hTe, hA], hlogN.trans' (by gcongr)⟩
  let q3 := N / R ^ 3
  let q4 := N / R ^ 4
  have hq4 := Nat.div_pos (by exact_mod_cast hN4) (pow_pos hR0 _)
  have hq43 : R * q4 ≤ q3 := (TowerStageArithmetic.tower_trimmed_modulus_bounds hR0
    (hq4)).1
  have hq := (Nat.le_mul_of_pos_left q4 hR0).trans hq43
  have hq3 := hq4.trans_le hq
  have hRho := Nat.mul_le_mul_left (R ^ 2) hq
  have h3lo : R ^ 3 * q3 ≤ N := Nat.mul_div_le _ _
  have hN1 := (Nat.mul_le_mul_right q3 (Nat.pow_le_pow_right hR0 (by decide : 2 ≤ 3))).trans h3lo
  have hARho : A ≤ (R ^ 2 * q4 : ℕ) := by
    have hq41 : (1 : ℝ) ≤ q4 := by exact_mod_cast hq4
    have hU : (N : ℝ) < r ^ 4 * ((q4 : ℝ) + 1) := by
      dsimp only [r, q4]
      exact_mod_cast Nat.lt_mul_div_succ N (pow_pos hR0 4)
    push_cast
    calc
      A ≤ q4 + 1 := le_of_mul_le_mul_left (by linarith) (by positivity : 0 < r ^ 4)
      _ ≤ r ^ 2 * q4 := by
        nlinarith [mul_le_mul_of_nonneg_right (hr2.trans (le_self_pow₀ hr1 (by decide : 2 ≠ 0)))
          (Nat.cast_nonneg (α := ℝ) q4)]
  have hRhoR : R ^ 2 * q4 * R ≤ R ^ 2 * q3 := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using Nat.mul_le_mul_left (R ^ 2) hq43
  have hNp := Nat.pos_of_ne_zero hN0
  have hs0 := Nat.div_pos (Nat.le_of_dvd hNp hdvd) (pow_pos hR0 2)
  have cap {k : ℝ} {m Q : ℕ} (hk : 0 ≤ k) (hK : k ≤ comparisonBase ^ 6)
      (hMQ : m * R ≤ Q) (hQ : 0 < Q) : k * m / Q ≤ sc.τ / 4 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hQ)]
    apply le_of_mul_le_mul_left _ hr0
    have hMQ' : (m : ℝ) * r ≤ Q := by dsimp [r]; exact_mod_cast hMQ
    nlinarith only [mul_le_mul_of_nonneg_left hMQ' hk,
      mul_le_mul_of_nonneg_right (show k ≤ sc.τ * r / 4 by linarith only [hK, hTaur]) (Nat.cast_nonneg (α := ℝ) Q)]
  refine ⟨R ^ 2 * q3, R ^ 2 * q4, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, by exact_mod_cast (show (1 : ℝ) < R by linarith), hs0,
    Nat.div_pos (Nat.le_mul_of_pos_right _ hq3) (pow_pos hR0 2), hN1,
    hM _ (by positivity) (hARho.trans (by exact_mod_cast hRho)) hN1,
    hM _ (by positivity) hARho (hRho.trans hN1),
    ?_, ?_, hRhoR.trans (Nat.le_mul_of_pos_left _ two_pos), ?_, ?_, ?_, ?_⟩
  · refine hM _ hs0 ?_ (Nat.div_le_self _ _)
    rw [Nat.cast_div hdvd (by exact_mod_cast (pow_pos hR0 2).ne'), le_div_iff₀ (by exact_mod_cast pow_pos hR0 2)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 2 ≤ 4)) (show 0 ≤ A by linarith)]
  · have h : N / R ^ 2 ≤ 2 * (R * q3) := (TowerStageArithmetic.tower_trimmed_modulus_bounds hR0
      (show 0 < N / (R ^ 2 * R) from hq3)).2
    change N / R ^ 2 * R ≤ 2 * (R ^ 2 * q3)
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right R h
  · refine cap (by positivity) (hd.trans (le_self_pow₀ (by linarith) (by decide))) ?_ hNp
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h3lo
  · let k : ℝ := Fintype.card w.D * (w.fieldConstant * (w.fieldConstant * (liftedRationalPrime p : ℕ) *
        (w.fieldConstant * Fintype.card w.D)))
    have hP : k ≤ comparisonBase ^ 6 := by
      trans comparisonBase * (comparisonBase * (comparisonBase * comparisonBase * (comparisonBase * comparisonBase)))
      · dsimp [k]; gcongr
      · ring_nf; rfl
    convert cap (by dsimp [k]; positivity) hP hRhoR (by positivity) using 1 <;>
      push_cast <;> dsimp [k] <;> ring
  · rw [show ∀ m : ℕ, NumberField.house (((m : 𝓞 L) : L)) = m from fun m ↦ by simpa using NumberField.house_intCast (K := L) (m : ℤ)]
    push_cast
    refine (Real.log_le_log (by positivity) (show 1 + r ^ 2 ≤ (g.β * comparisonBase) ^ 12 by
      linarith [pow_le_pow_left₀ hr0.le K.rounding_parameter_le_fourth_pow 3, mul_le_mul_of_nonneg_right hr2 (sq_nonneg r), one_le_pow₀ (n := 2) hr1])).trans ?_
    rw [Real.log_pow]
    push_cast
    nlinarith only [hlogBeta, hT1]
  · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [mul_le_mul hfc hp (by positivity) (by linarith), mul_le_mul hCT hCT (by linarith) (by linarith)])

end ResiduePreservingResampling

namespace ResidueParameterLog

variable {w : ShuktaAnalyticData L} {c c₂ cF : ℕ} {sc : DigitApproximationScales} {g} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
  {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}

open Classical Real in
/-- The residue parameter is at least one, and the logarithm of the residue quotient size splits into its logarithm plus the logarithm of the prime. -/
theorem log_residue_card_eq_log_parameter_add p :
    1 ≤ inverseFrobeniusExponent p ∧ log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = log (inverseFrobeniusExponent p) + log (liftedRationalPrime p : ℝ) := by
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card p
  have hp : (1 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast p.1.P.2.one_lt.le
  have hp0 : (0 : ℝ) < liftedRationalPrime p := by linarith
  refine ⟨one_le_pow₀ hp, ?_⟩
  rw [hcard, inverseFrobeniusExponent, ← log_mul (pow_pos hp0 _).ne' hp0.ne',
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

open ValuedFiltration in
theorem smul_box_eq_zero_of_box_eq_zero {L' : Type} [NormalizedCompleteValuedLattice L'] {x x' : ValuedFiltration L'} (h : IsOppositeFiltration x x') (t : ℝ≥0) :
    IsOppositeFiltration (t • x) (t • x') := h.smul t

open ValuedFiltration in
theorem is_split_along_smul {L' : Type} [NormalizedCompleteValuedLattice L'] {x x' z : ValuedFiltration L'} (h : IsSplitAlongFiltration x x' z) (t : ℝ≥0) :
    IsSplitAlongFiltration (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold IsSplitElement at h' ⊢
  simp only [cone_pairing_smul_right, ← mul_add, h', mul_zero]

end FrobeniusShiftStep.FrobeniusScaling


namespace PatchedFamilyEstimates

open CoordinatePatching

variable {D : Type} [Fintype D] [DecidableEq D]

open Equiv DigitProbabilityLemmas in
/-- Recombines the residue and quotient at each coordinate. -/
private theorem uniform_radix_recombination {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) {N N₁ : ι → ℕ}
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {Y : DigitSampleSpace → ∀ i, modularBasisCoordinates D (N i)}
    {R : DigitSampleSpace → ∀ i, modularBasisCoordinates D (N₁ i / s)}
    (h : IsLocallyUniform (commonRefinement Y R)) :
    IsLocallyUniform (commonRefinement (fun o i ↦ randomizedRadixResidue s (Y o i) (R o i))
      (fun o i ↦ randomizedRadixQuotient s (Y o i) (R o i))) := by
  classical
  have hI := locally_uniform_pi_iff.1 (locally_uniform_comp_equiv h (arrowProdEquivProdArrow ι _ _).symm)
  have hJ : IsLocallyUniform (fun o i ↦
      (randomizedRadixResidue s (Y o i) (R o i), randomizedRadixQuotient s (Y o i) (R o i))) := by
    refine locally_uniform_pi_iff.2 ⟨?_, IsIndependentDigitFamily.of_coordwise_factors hI.2 ?_⟩
    · intro i
      obtain ⟨hY, hR, hi⟩ := locally_uniform_pair_iff.1 (hI.1 i)
      exact (randomized_radix_split_uniform_indep (hs i).1 (hs i).2 hY hR hi
        (DigitProbability.indep_const_of_local (hI.1 i).1)).1
    · exact fun _ _ _ h ↦ congrArg (fun p ↦ (randomizedRadixResidue s p.1 p.2, randomizedRadixQuotient s p.1 p.2)) h
  exact locally_uniform_comp_equiv hJ (arrowProdEquivProdArrow ι _ _)

end PatchedFamilyEstimates

namespace PatchedFamilyEstimates

open CoordinatePatching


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
  let N α := coordinateModuli (pos α)
  let M α := coordinateModuli (rankProfile α)
  let b := w.binaryFormBasisPolynomial 1
  have hX := locally_uniform_fst_of_pair hInputSideIndep
  obtain ⟨R, hR, hI⟩ := exists_uniform_indep_of_local (∀ α, modularBasisCoordinates w.D (coordinateModuli (rankProfile α) / s))
    (Z := commonRefinement (fun o γ ↦ X γ o) (fun o α ↦ W α o)) hInputSideIndep.1
  let Y' := subtractAuxiliarySample w X pos W
  have hXWR := locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hInputSideIndep, hR, hI.symm⟩) (Equiv.prodAssoc _ _ _)
  have hTR : IsLocallyUniform (commonRefinement (fun o α ↦ Y' α o) R) := by
    have hSh := Indep.shearTransform (PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos hpos X hX)
      (hXWR.indep_generated_of_disjoint_supports.mono
        (fun _ _ h ↦ congrArg (fun x α ↦ x (pos α)) h) (determined_by_refl _))
      (fun v ↦ Equiv.addRight (fun α ↦ reduceBasisCoords b (N α) (-liftModularBasisVector b (v.1 α))))
    exact locally_uniform_pair_iff.2 ⟨hSh.1, hR,
      hSh.2.mono (determined_by_refl _) (determined_by_pair_right _ _)⟩
  obtain ⟨hY', -, hYR⟩ := locally_uniform_pair_iff.1 hTR
  let Y := fun α o ↦ randomizedRadixResidue s (Y' α o) (R o α)
  let Z := fun α o ↦ randomizedRadixQuotient s (Y' α o) (R o α)
  have hUniformRestrictedShiftPair (S : Finset κ) : IsLocallyUniform (commonRefinement
      (commonRefinement (fun o (a : S) ↦ Y' a o) (fun o (a : {α // α ∉ S}) ↦ Y a o))
      (fun o (a : {α // α ∉ S}) ↦ Z a o)) :=
    by
      obtain ⟨hl, hr, hi⟩ := locally_uniform_pair_iff.1 (locally_uniform_comp_equiv
        (locally_uniform_fst_of_pair (locally_uniform_comp_equiv hTR
          (((Equiv.piEquivPiSubtypeProd (· ∈ S) _).prodCongr (Equiv.piEquivPiSubtypeProd (· ∉ S) _)).trans
            (Equiv.prodAssoc _ _ _).symm))) (Equiv.prodAssoc _ _ _))
      refine locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hl,
        PatchedFamilyEstimates.uniform_radix_recombination s (fun (a : {α // α ∉ S}) ↦ hs a) hr,
        hi.mono (determined_by_refl _) ?_⟩) (Equiv.prodAssoc _ _ _).symm
      exact fun _ _ h ↦ congrArg (fun p ↦
        ((fun a ↦ randomizedRadixResidue s (p.1 a) (p.2 a)), fun a ↦ randomizedRadixQuotient s (p.1 a) (p.2 a))) h
  let patchEquiv (S : Finset κ) := (PatchedFamilyEstimates.mixedCoordinatesEquiv (D := w.D) S M N).symm
  have hpatch (S : Finset κ) :
      (fun o α ↦ patchModularSamples w S Y Y' α o) =
      fun o ↦ patchEquiv S ((fun a : S ↦ Y' a o), (fun a : {α // α ∉ S} ↦ Y a o)) := by
    funext o α
    have app {A B : Type} (h : A = B) (f : DigitSampleSpace → A) :
        cast (congrArg (DigitSampleSpace → ·) h) f o = cast h (f o) := by
      cases h; rfl
    by_cases h : α ∈ S <;>
      simp only [patchModularSamples, h, ↓reduceDIte, patchEquiv, PatchedFamilyEstimates.mixedCoordinatesEquiv, Equiv.coe_fn_symm_mk] <;>
      exact app _ _
  refine ⟨Y, Z, ?_, ?_, ?_, ?_⟩
  · have hXR := hXWR.swap.shearTransform
      (fun x ↦ (Equiv.subLeft (fun α j ↦ ((x (pos α) j).val : ZMod ω))).prodCongr (Equiv.refl _))
    refine locally_uniform_pair_iff.2 ⟨hX, locally_uniform_fst_of_pair (PatchedFamilyEstimates.uniform_radix_recombination s hs hTR),
      (hXR.indep_generated_of_disjoint_supports.mono ?_ (determined_by_refl _)).symm⟩
    intro o o' h
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
      Prod.mk.injEq, funext_iff, Pi.sub_apply] at h
    funext α j
    have key {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q) :
        y.val % s = (ZMod.castHom h (ZMod s) y).val := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have esub t : Y' α t j = X (pos α) t j - (W α t j).val := by
      simp [Y', subtractAuxiliarySample, translateModularCoords, reduceBasisCoords,
        basis_repr_lift_modular_vector, sub_eq_add_neg]
    have e1 t : (Y' α t j).val % s =
        (ZMod.castHom hShiftDivisorDvdOmega (ZMod s) (((X (pos α) t j).val : ZMod ω) - W α t j)).val := by
      rw [esub, key (hs α).1]
      simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [Y, randomizedRadixResidue, e1, h.1 α j, h.2 α j]
  · intro S α₀ hAlpha0
    change IsLocallyUniform (commonRefinement (fun o α ↦ patchModularSamples w S Y Y' α o) _)
    rw [hpatch S]
    exact locally_uniform_comp_equiv ((hUniformRestrictedShiftPair S).comp (equal_fiber_sizes_of_surjective_add_hom
      ((AddMonoidHom.id _).prodMap (Pi.evalAddMonoidHom (fun a : {α // α ∉ S} ↦ modularBasisCoordinates w.D (N a / s)) ⟨α₀, hAlpha0⟩))
      (Function.surjective_id.prodMap (Function.surjective_eval _)))) ((patchEquiv S).prodCongr (Equiv.refl _))
  · intro S
    rw [hpatch S]
    exact locally_uniform_comp_equiv (locally_uniform_fst_of_pair (hUniformRestrictedShiftPair S)) (patchEquiv S)
  · exact fun α ↦ radix_split_lift_error_prob_le b (hs α).1 (hs α).2 ((locally_uniform_pi_iff.1 hY').1 α)
      ((locally_uniform_pi_iff.1 hR).1 α)
      (hYR.mono (fun _ _ h ↦ congrFun h α) (fun _ _ h ↦ congrFun h α))

open ShuktaAnalyticData FilteredSubspaceSystem in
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
  obtain ⟨hX, -, hI⟩ := locally_uniform_pair_iff.mp hInputSideIndep
  have hu := (locally_uniform_pi_iff.mp hX).1
  let b := w.binaryFormBasisPolynomial 1
  let C (u : κ → modularBasisCoordinates w.D ω) γ :=
    if h : ∃ α, pos α = γ then reduceBasisCoords b (coordinateModuli γ) (liftModularBasisVector b (u h.choose)) else 0
  obtain ⟨g, hg, hfix⟩ := exists_rename_by_dependent_equiv hX hI fun u ↦ Equiv.addRight (C u)
  have hshift γ : renameDigits g (X γ) = shiftSelectedModularSamples w X pos W γ := by
    funext o
    refine (congrFun (congrFun hg o) γ).trans ?_
    change X γ o + C (fun α ↦ W α o) γ = _
    by_cases h : ∃ α, pos α = γ <;>
      simp [C, b, shiftSelectedModularSamples, h, translateModularCoords, ShuktaAnalyticData.liftBasisVariable]
  have hsub α : renameDigits g (subtractAuxiliarySample w X pos W α) = X (pos α) := by
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    change translateModularCoords _ (renameDigits g (X (pos α)) o) (-liftModularBasisVector _ (renameDigits g (W α) o)) = _
    rw [hshift, show renameDigits g (W α) o = W α o from congrFun (congrFun hfix o) α]
    simp [translateModularCoords, shiftSelectedModularSamples, hex, hinj hex.choose_spec,
      add_assoc, ← reduce_basis_coords_add, reduce_basis_coords_zero]
  have hUf α : IsLocallyUniform (subtractAuxiliarySample w X pos W α) := by
    simpa only [← hsub α, ← DigitProbabilityLemmas.rename_digits_mul, inv_mul_cancel] using!
      (hu (pos α)).renameDigits g⁻¹
  let f := K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) (K.projective_family_moduli_of_admissible hpos)
  have hf : g • f (subtractAuxiliarySample w X pos W) = f (fun α ↦ X (pos α)) := by
    simp [f, ApproximateProjectivePairFamily.projectiveFamilyBoxSum, smul_finset_box_fold,
      DigitPatternLiftFamily.eqv _ g _ (hUf _), hsub]
  have hΛ : g • Λ.toRealCoordinates X = Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W) := by
    simp [GradedSubspaceFamily.toRealCoordinates, smul_finset_box_fold, Λ.eqv _ g _ (hu _), hshift]
  change conePairing (w.reduceFiltration p (f _)) _ = conePairing (w.reduceFiltration p (f _)) _
  rw [← hf, ← hΛ]
  simp [smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq,
    filtration_action_preserves_inner]

end CoordinatePatching

end FrobeniusPairingEstimates

namespace LiftedPrimeFibers

variable {L : Type} [Field L] [NumberField L]

open Nat in
theorem finite_lifts_of_finset (S : Finset Primes) : {p : LiftedFiltration L | p.1.P ∈ S}.Finite := by
  let U := {P : Primes // P ∈ S ∧ IsDiscriminantCoprimePrime L P}
  haveI : Finite U := (S.finite_toSet.subset fun _ h ↦ h.1).to_subtype
  haveI (P : U) : Finite (𝓞 L →+* primeFieldAlgClosure P.1) :=
    finite_of_card_ne_zero (by rw [@card_residue_homs_eq_finrank L _ _ P.1 ⟨P.1.2⟩ P.2.2]; exact Module.finrank_pos.ne')
  refine (Set.finite_range fun x : Σ P : U, 𝓞 L →+* primeFieldAlgClosure P.1 ↦
    (⟨⟨x.1.1, x.2⟩, x.1.2.2⟩ : LiftedFiltration L)).subset ?_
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
  obtain ⟨hm, h : P' = P⟩ := Finset.mem_filter.1 hm
  subst P'
  exact ⟨⟨ι, (hT ι).1 hm⟩, rfl⟩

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
  simp [liftsOverPrimes, finite_lifts_of_finset S]

open Classical Finset Nat in
private theorem sum_lift_weights (T : Finset (LiftedFiltration L)) (S : Finset Primes)
    (hT : ∀ p ∈ T, p.1.P ∈ S) (f : Primes → ℝ) :
    ∑ p ∈ T, f p.1.P = ∑ P ∈ S, ((T.filter fun p ↦ p.1.P = P).card : ℝ) * f P := by
  rw [← sum_fiberwise_of_maps_to hT]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp ↦ congrArg f (mem_filter.1 hp).2

/-- Reindexes a logarithmic sum over Frobenius compatible lifts using arithmetic Frobenius shares. -/
theorem sum_log_weights_frobenius_lifts (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusLifts σ S, Real.log (p.1.P : ℕ) / Module.finrank ℚ L * f p.1.P =
      ∑ P ∈ S, arithmeticFrobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [sum_lift_weights _ S (fun p hp ↦ ((mem_frobenius_lifts σ S p).1 hp).1)
    (fun P ↦ Real.log (P : ℕ) / Module.finrank ℚ L * f P)]
  refine Finset.sum_congr rfl fun P hS ↦ ?_
  by_cases hP : IsDiscriminantCoprimePrime L P
  · rw [card_lift_fiber_eq_card_homs _ P hP (fun ι ↦ ∀ x : 𝓞 L, ι (σ • x) = ι x ^ (P : ℕ))
      (fun ι ↦ by rw [mem_frobenius_lifts]; exact and_iff_right hS), @frob_share_eq_card_homs_div_finrank L _ _ _ P ⟨P.2⟩ hP σ]
    field_simp
  · have hz : ((frobeniusLifts σ S).filter (fun p ↦ p.1.P = P)).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp ↦ hP (hp ▸ p.2))
    rw [hz, show arithmeticFrobeniusShare L σ P = 0 by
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

open Classical Ideal in
/-- The ideal defining the quotient probe at a main or auxiliary prime. -/
def probeIdeal p :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * span {((w.m0 : ℕ) : 𝓞 L)}
  else span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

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

variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus)

theorem disjoint_main_aux_lifts : Disjoint D.Ps D.P₂ :=
  Finset.disjoint_left.2 fun p hp hp2 ↦ (D.frobenius_prime_conditions p hp).2.2.2.2 ((mem_lifts_over_primes D.Qs p).1 hp2)

open Real in
/-- The total local weight of the auxiliary prime fibers equals the logarithm of their rational prime product. -/
theorem sum_aux_weights_eq_log_prime_product : ∑ p ∈ D.P₂, w.normalizedPrimeLogWeight p = log D.N₀ := by
  classical
  have hd : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have h := sum_lift_weights _ D.Qs (fun p hp ↦ (mem_lifts_over_primes (L := L) D.Qs p).1 hp)
    fun P ↦ log (P : ℕ) / Module.finrank ℚ L
  simp only [Ext.normalizedPrimeLogWeight, w.card_basis_index_eq_finrank]
  rw [P₂, h, N₀, Nat.cast_prod, log_prod (fun Q _ ↦ by exact_mod_cast Q.2.ne_zero)]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [card_lift_fiber_eq_card_homs _ Q (D.aux_prime_conditions Q hQ).1 (fun _ ↦ True) (fun _ ↦ by simp [mem_lifts_over_primes, hQ]),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial), @card_residue_homs_eq_finrank L _ _ Q ⟨Q.2⟩ (D.aux_prime_conditions Q hQ).1]
  field_simp

open Classical Ideal NumberField in
/-- Constructs local divisors of the probe ideals with controlled houses, inverse houses and ideal norms. -/
theorem exists_small_divisors_of_probe_ideals (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : LiftedFiltration L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.probeIdeal p ≠ ⊥ ∧ D.probeIdeal p ≤ span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((absNorm (D.probeIdeal p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  let T := D.sc.T
  let d := Fintype.card w.D
  have hT : 1 ≤ T := by linarith [D.sc.hundred_le_scale]
  have hd := w.card_basis_index_pos
  have hT' := D.inner'.2.2.2.2.1
  have hdr : Module.finrank ℤ (𝓞 L) = d := by
    rw [RingOfIntegers.rank, ← w.card_basis_index_eq_finrank]
  have hm := w.uniform_field_degree_estimates.clearing_integer_pos
  have hN : 0 < D.N₀ := Finset.prod_pos fun Q _ ↦ Q.2.pos
  have hu α : T ^ (20 * c₁ + 1) ≤ D.u α :=
    (pow_le_pow_right₀ hT hc).trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity))).trans (D.tower_factor_lower_bound α))
  have root {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : (m : ℝ) ≤ r ^ d) : (m : ℝ) ^ ((1 : ℝ) / d) ≤ r := by
    rwa [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hr (Nat.cast_pos.mpr hd), Real.rpow_natCast]
  have hcap p {r : ℝ} (hr : 0 ≤ r) (hb : (absNorm (D.probeIdeal p) : ℝ) ≤ r ^ d)
      (hle : r ≤ w.m0 * D.N₀ * T) α :
      D.sc'.T ^ c₁ * (absNorm (D.probeIdeal p) : ℝ) ^ ((1 : ℝ) / d) ≤ D.Ω α := by
    rw [hT', ← pow_mul, Ω, M]
    push_cast
    calc
      _ ≤ T ^ (20 * c₁) * (w.m0 * D.N₀ * T) := by gcongr; exact (root hr hb).trans hle
      _ = w.m0 * (D.N₀ * T ^ (20 * c₁ + 1)) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; exact hu α
  choose π hPi 𝔪 h𝔪 hB hPhi using fun p : LiftedFiltration L ↦
    w.uniform_field_degree_estimates.short p.1.residueKernelIdeal (lifted_residue_kernel_ne_bot p)
  refine ⟨fun p ↦ if p ∈ D.Ps then π p else ((p.1.P : ℕ) : 𝓞 L), fun p hp ↦ ?_⟩
  let P := (p.1.P : ℕ)
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast p.1.P.2.one_lt.le
  have hT20 := hT' ▸ le_self_pow₀ hT (by decide)
  by_cases h : p ∈ D.Ps
  · obtain ⟨_, hC, hPT, _, _⟩ := D.frobenius_prime_conditions p h
    obtain ⟨hNorm, _, hf⟩ := FrobeniusPairingEstimates.residue_norm_prime_pow_and_degree p
    have hPT' := (le_self_pow₀ hP hd.ne').trans hPT
    have hCT := hC.le.trans hPT'
    have hC0 := w.uniform_field_degree_estimates.hundred
    have hBW : (absNorm p.1.residueKernelIdeal : ℝ) ≤ (P : ℝ) ^ d := by
      rw [hNorm, Nat.cast_pow]
      exact pow_le_pow_right₀ hP (by simpa [d, w.card_basis_index_eq_finrank] using hf)
    have hn : D.probeIdeal p = p.1.residueKernelIdeal * span {(w.m0 : 𝓞 L)} := if_pos h
    have hne : D.probeIdeal p ≠ ⊥ := by
      simp [hn, mul_eq_bot, span_singleton_eq_bot, lifted_residue_kernel_ne_bot p, hm.ne']
    have hle : D.probeIdeal p ≤ span {π p} := by
      rw [hn, h𝔪 p]
      gcongr
      exact hB p
    simp only [if_pos h]
    refine ⟨RingHom.mem_ker.1 (hPi p), fun h0 ↦ hne (le_bot_iff.1 (hle.trans (span_singleton_eq_bot.2 h0).le)),
      (canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ (hPhi p φ).1.trans ?_,
      (canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ ?_,
      hne, hle, hcap p (r := (P : ℝ) * w.m0) (by positivity) ?_ ?_⟩
    · rw [hT']
      calc
        _ ≤ T * T := by gcongr; exact (root (by positivity) hBW).trans hPT'
        _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_right₀ hT (by decide)
    · have hl := (Real.one_le_rpow (by rw [hNorm, Nat.cast_pow]; exact one_le_pow₀ hP) (by positivity)).trans (hPhi p φ).2
      rw [map_inv₀, norm_inv]
      have h0 := hCT.trans hT20
      have hT0 : 0 ≤ D.sc'.T := by linarith
      simpa using mul_inv_le_of_le_mul₀ (norm_nonneg _) hT0 (hl.trans (by gcongr))
    · rw [hn, map_mul, absNorm_span_natCast, hdr]
      push_cast
      rw [mul_pow]
      gcongr
    · rw [mul_comm (P : ℝ) _, mul_assoc]
      gcongr
      exact hPT'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hN))
  · have hQ := (mem_lifts_over_primes D.Qs p).1 ((Finset.mem_union.1 hp).resolve_left h)
    have hQT := (D.aux_prime_conditions _ hQ).2.2.1
    have hn : D.probeIdeal p = span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by simp [probeIdeal, h]
    have hPdvd := Finset.dvd_prod_of_mem (fun Q : Nat.Primes ↦ (Q : ℕ)) hQ
    simp only [if_neg h]
    refine ⟨RingHom.mem_ker.1 (prime_mem_residue_hom_ker p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero,
      ?_, ?_, by simp [hn, span_singleton_eq_bot, hm.ne', hN.ne'],
      by rw [hn, span_singleton_le_span_singleton]; exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right hPdvd _),
      hcap p (r := w.m0 * (D.N₀ : ℝ)) (by positivity) (by rw [hn, absNorm_span_natCast, hdr]; push_cast; rfl)
        (le_mul_of_one_le_right (by positivity) hT)⟩ <;>
      refine (canonicalEmbedding.norm_le_iff _ _).2 fun φ ↦ ?_ <;>
      simp only [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    · exact hQT.trans hT20
    · exact (inv_le_one_of_one_le₀ hP).trans (hT.trans hT20)

end ReplicatedDigitPairingData

namespace PrefixProbeFiltrations

private theorem partition_eq_of_equal_map_kernels {K} [Field K] (W : FilteredSubspaceSystem K)
    {A Γ Γ' Δ : Type} (Y : DigitSampleSpace → A) {f} {g : A → Δ}
    (h : Setoid.ker f = Setoid.ker g) {φ : Γ → Γ'} (hφ : Function.Injective φ) :
    kernelPartitionFiltration W (fun o ↦ φ (f (Y o))) = kernelPartitionFiltration W (fun o ↦ g (Y o)) := by
  unfold kernelPartitionFiltration
  congr 2
  ext o o'
  exact (hφ.eq_iff).trans (Setoid.ext_iff.mp h (Y o) (Y o'))

variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus}

theorem component_modulus_eq_base_mul_M_mul_v α : componentModulus α = w.m0 * D.M α * D.v₁ := by
  rw [D.component_modulus_factorization α]
  unfold ReplicatedDigitPairingData.M ReplicatedDigitPairingData.N₀
  ac_rfl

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

end OuterDigitEntropy

namespace ReplicatedDigitPairingData
variable (D : ReplicatedDigitPairingData w c c₁ k κ componentModulus commonModulus) {X : κ × Fin D.N → DigitSampleSpace → modularBasisCoordinates w.D commonModulus}

theorem prime_probe_factors_through_sample {Γ : Type} (f : 𝓞 L → Γ) (i : κ × Fin D.N) :
    IsDeterminedBy (fun o ↦ (f (D.liftedMiddleDigits X i o), D.replicatedOuterDigits X i o)) (X i) := by
  intro o o' h
  simp only [liftedMiddleDigits, replicatedOuterDigits, ShuktaAnalyticData.liftBasisVariable, h]

theorem aux_probe_family_factors : IsDeterminedBy (fun o i ↦ D.auxResidueProbe X i o) (fun o i ↦ X i o) :=
  fun o o' h ↦ funext fun i ↦ (D.prime_probe_factors_through_sample (reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀)) i o o' (congrFun h i)

/-- Applying a probe separately to each sample of a uniform family preserves independence. -/
theorem indep_prime_probe_family {Γ : Type} (hX : IsLocallyUniform fun o i ↦ X i o) (f : 𝓞 L → Γ) :
    IsIndependentDigitFamily (fun i o ↦ (f (D.liftedMiddleDigits X i o), D.replicatedOuterDigits X i o)) :=
  IsIndependentDigitFamily.of_coordwise_factors (locally_uniform_pi_iff.mp hX).2 (D.prime_probe_factors_through_sample f)

private theorem local_probe_properties (hX : IsLocallyUniform fun o i ↦ X i o) p :
    IsNonpositiveOnFixedPoints (D.localProbeFiltration X p) ∧
    IsFixedOverVariable (fun o i ↦ X i o) (D.localProbeFiltration X p) ∧
    IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (D.localProbeFiltration X p) := by
  classical
  unfold localProbeFiltration
  split_ifs
  · have hi := D.indep_prime_probe_family hX p.1.ι
    let h := w.toNumberFieldLocalShuktaData
    exact ⟨EquivariantRankArrow.replicationBound_spliceConfig h _ _ hi hi.1,
      (EquivariantRankArrow.splice_config_fixed_by_stabilizer h _ _ hi.1).mono
        (fun o o' e ↦ funext fun i ↦ D.prime_probe_factors_through_sample p.1.ι i o o' (congrFun e i)),
      EquivariantRankArrow.isFiniteSupportImage_spliceConfig h _ _ hi hi.1⟩
  · have hl := hX.1.local_of_determined_by D.aux_probe_family_factors
    exact ⟨(partitionFiltration_replication_bound hl).smul _,
      HasIteratedValuationContraction.stabilizer_fixed_smul
        ((partitionFiltration_fixed_by_stabilizer hl).mono D.aux_probe_family_factors) _,
      (finite_support_image_of_local_expansion hl).smul _⟩

open Classical in
theorem local_probe_replication_bound (hX : IsLocallyUniform fun o i ↦ X i o) p : IsNonpositiveOnFixedPoints (D.localProbeFiltration X p) := (D.local_probe_properties hX p).1

open Classical in
/-- The local probe filtration is fixed by the stabilizer of the full replicated sample. -/
theorem local_probe_fixed_by_stabilizer (hX : IsLocallyUniform fun o i ↦ X i o) p : IsFixedOverVariable (fun o i ↦ X i o) (D.localProbeFiltration X p) := (D.local_probe_properties hX p).2.1

open Classical in
/-- The local probe filtration satisfies the compatibility condition for the number field local Shukta data. -/
theorem local_probe_filtration_compatible (hX : IsLocallyUniform fun o i ↦ X i o) p : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (D.localProbeFiltration X p) := (D.local_probe_properties hX p).2.2

/-- The auxiliary residue filtration has zero mean, satisfies the replication bound and is fixed by the sample stabilizer. -/
theorem aux_filtration_mean_and_symmetries (hX : IsLocallyUniform fun o i ↦ X i o) :
    (D.auxResidueFiltration X).slopeMoment = 0 ∧ IsNonpositiveOnFixedPoints (D.auxResidueFiltration X) ∧ IsFixedOverVariable (fun o i ↦ X i o) (D.auxResidueFiltration X) := by
  have h := hX.1.local_of_determined_by D.aux_probe_family_factors
  have hr := partitionFiltration_replication_bound (W := w.W) h
  exact ⟨hr.slopeMoment, hr,
    (partitionFiltration_fixed_by_stabilizer h).mono D.aux_probe_family_factors⟩

theorem one_le_pairing_beta : 1 ≤ D.g.β := (one_le_pow₀ D.one_le_box_radius).trans D.box_radius_pow_le_beta

theorem two_le_pairing_scale_T : (2 : ℝ) ≤ D.sc.T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.base_prime_le_T

theorem log_card_full_coordinates_le_z : Real.log (Fintype.card (modularBasisCoordinates w.D commonModulus)) ≤ D.z := by
  simpa only [modularBasisCoordinates, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] using D.dim_mul_log_full_modulus_le_z

theorem entropy_cap_nonneg : 0 ≤ D.z := (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)).trans D.log_card_full_coordinates_le_z

open Classical Fintype Real in
/-- Bounds the local point family size by a weighted sum of capped weights times the square root of total entropy. -/
theorem local_family_size_le_sum_sqrt_entropy (hX : IsLocallyUniform fun o i ↦ X i o) :
    w.weightedLocalPointDistance (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * (min (D.extendedWeightCap p) (D.g.β * D.sc.T) *
      sqrt (card κ * D.N * D.z)) :=
  local_family_size_le_weighted_sum (D.localProbeFiltration X) _ fun p hp ↦ by
    rw [filtration_mean_zero_of_smul (D.local_probe_replication_bound hX p).slopeMoment]
    have hu := (locally_uniform_pi_iff.mp hX).1
    set m := min (D.extendedWeightCap p) (D.g.β * D.sc.T) with hm
    have hz := D.entropy_cap_nonneg
    have hBetaT : 0 ≤ D.g.β * D.sc.T := mul_nonneg D.g.base_scale_pos.le (by linarith [D.sc.hundred_le_scale])
    have hcard : (card (κ × Fin D.N) : ℝ) = card κ * D.N := by simp
    suffices h : 0 ≤ m ∧ radialNorm (D.localProbeFiltration X p) ^ 2 ≤ m ^ 2 * (card κ * D.N * D.z) by
      refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h.1 (sqrt_nonneg _)) two_ne_zero).1 ?_
      rw [mul_pow, sq_sqrt (by positivity)]
      exact h.2
    by_cases hP : p ∈ D.Ps
    · have hm0 : 0 ≤ m := le_min (by simpa only [extendedWeightCap, if_pos hP] using D.prime_cap_nonneg p) hBetaT
      refine ⟨hm0, ?_⟩
      have hi : IsIndependentDigitFamily (D.primeResidueProbe X p) := D.indep_prime_probe_family hX p.1.ι
      rw [localProbeFiltration, if_pos hP, EquivariantRankArrow.pairing_bound_on_measurable_piece w.toNumberFieldLocalShuktaData _ _ hi hi.1]
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (?_ : _ ≤ m) 2)
        ((entropy_le_of_fiber_imp (hu i).1 (D.prime_probe_factors_through_sample p.1.ι i)).trans (?_ : _ ≤ D.z))
        (entropy_pair_decomposition _) (sq_nonneg _)).trans_eq ?_
      · rw [coe_toNNReal']
        exact max_le (le_min (by simpa only [extendedWeightCap, if_pos hP] using D.weight_le_prime_cap _ _)
          ((D.weight_eq_zero_or_in_range i.1 p).elim (fun h ↦ h ▸ hBetaT) (·.2))) hm0
      · simpa only [(hu i).H] using D.log_card_full_coordinates_le_z
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    · have hQ := (Finset.mem_union.1 hp).resolve_left hP
      have ha2 := (div_nonneg D.g.base_scale_pos.le (by linarith [D.sc.hundred_le_scale])).trans D.replicated_log_size_le
      have hma : m = D.a₂ := by
        simpa only [hm, extendedWeightCap, if_neg hP, if_pos hQ] using min_eq_left D.replication_count_upper_bound
      refine ⟨hma ▸ ha2, ?_⟩
      simp only [localProbeFiltration, if_neg hP]
      rw [radial_norm_smul, mul_pow, auxResidueFiltration, norm_sq_partitionFiltration (hX.1.local_of_determined_by D.aux_probe_family_factors), coe_toNNReal _ ha2, hma]
      refine mul_le_mul_of_nonneg_left ((entropy_le_of_fiber_imp hX.1 D.aux_probe_family_factors).trans ?_) (sq_nonneg _)
      rw [hX.H, card_fun, Nat.cast_pow, log_pow, ← hcard]
      exact mul_le_mul_of_nonneg_left D.log_card_full_coordinates_le_z (Nat.cast_nonneg _)

open PrefixProbeFiltrations OuterDigitEntropy

private theorem nz_B : NeZero w.m0 ∧ NeZero D.v₁ ∧ (∀ α, NeZero (D.M α)) ∧ ∀ α, NeZero (D.v' α) :=
  ⟨⟨w.uniform_field_degree_estimates.clearing_integer_pos.ne'⟩, ⟨fun h ↦ by
    simpa [h] using (pow_pos (by linarith [D.sc.hundred_le_scale] : (0 : ℝ) < D.sc.T) c).trans_le D.scale_pow_le_inner_factor⟩, fun α ↦ ⟨(middle_tail_moduli_ne_zero D α).1⟩,
    fun α ↦ ⟨(middle_tail_moduli_ne_zero D α).2⟩⟩

open Classical Classical in
private theorem aux_probe_splice (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L}
    (hp : p ∉ D.Ps) (hq : p ∈ D.P₂) :
    D.localProbeFiltration X p = spliceConfig w.W (D.auxResidueProbe X) (fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal) := by
  have hi : IsIndependentDigitFamily (D.auxResidueProbe X) :=
    D.indep_prime_probe_family hX (reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀)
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
  · simp only [localProbeFiltration, extendedLocalWeight, if_pos h]
    exact finset_box_fold_congr_on fun i _ ↦ congrArg (_ • ·) (h₁ h i)
  · rw [D.aux_probe_splice hX h ((Finset.mem_union.mp hp).resolve_left h)]
    exact finset_box_fold_congr_on fun i _ ↦ congrArg (_ • ·) (h₂ h i)

private theorem clearing_integer_residue_ne_zero {p} (hp : p ∈ D.Ps) :
    p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
  rw [map_natCast, ne_eq, CharP.cast_eq_zero_iff (primeFieldAlgClosure p.1.P) (p.1.P : ℕ)]
  exact fun h ↦ (not_le_of_gt (by exact_mod_cast w.uniform_field_degree_estimates.clearing_integer_le_constant.trans_lt (D.frobenius_prime_conditions p hp).2.1))
    (Nat.le_of_dvd w.uniform_field_degree_estimates.clearing_integer_pos h)

open Classical Function in
/-- Identifies the local probe filtration with the weighted box sum of prefix quotient partitions. -/
theorem box_sum_prefix_quotients_eq_local_probe (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L} (hp : p ∈ D.Ps ∪ D.P₂) :
    finsetBoxFold Finset.univ (fun i : κ × Fin D.N ↦ (D.extendedLocalWeight i.1 p).toNNReal • kernelPartitionFiltration w.W (fun o ↦
      (Ideal.Quotient.mk (D.probeIdeal p) (w.liftBasisVariable 1 (fun o ↦ lowerFrameTruncation (componentModulus i.1) (X i o)) o),
        optionalClassCode (D.Ω i.1) (lowerFrameTruncation (componentModulus i.1) (X i o)), tailDigits (componentModulus i.1) (D.v' i.1) (X i o)))) = D.localProbeFiltration X p := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  change spliceConfig w.W _ _ = _
  refine D.splice_eq_local_probe hX hp ?_ ?_ <;> intro h i <;>
    have hm := component_modulus_eq_base_mul_M_mul_v D i.1
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_prefix_probe_of_residue_map hm
      (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) p.1.ι
      (D.clearing_integer_residue_ne_zero h) (by simp [probeIdeal, h])) injective_id
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_prefix_probe_of_principal hm
      (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) ⟨D.u i.1, rfl⟩
      (by simp [probeIdeal, h])) injective_id

open Classical MulSemiringAction in
/-- Identifies the local probe filtration with the weighted box sum of twisted full quotient partitions. -/
theorem box_sum_full_quotients_eq_local_probe (hX : IsLocallyUniform fun o i ↦ X i o) {p : LiftedFiltration L} (hp : p ∈ D.Ps ∪ D.P₂) :
    finsetBoxFold Finset.univ (fun i : κ × Fin D.N ↦ (D.extendedLocalWeight i.1 p).toNNReal • kernelPartitionFiltration w.W (fun o ↦
      (Ideal.Quotient.mk (D.probeIdeal p) (w.liftBasisVariable D.σ (X i) o), optionalClassCode (D.Ω i.1) (X i o), ()))) = D.localProbeFiltration X p := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  let σ := (toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv
  have hSigma : ∀ j, w.binaryFormBasisPolynomial D.σ j = σ (w.binaryFormBasisPolynomial 1 j) := fun j ↦ by
    simp [σ, Ext.binaryFormBasisPolynomial, toAlgEquiv_apply]
  have hPhi : Function.Injective (fun z : (𝓞 L ⧸ D.probeIdeal p) × (w.D → ℕ) ↦ (z.1, z.2, ())) :=
    fun _ _ h ↦ by simpa [Prod.ext_iff] using h
  change spliceConfig w.W _ _ = _
  refine D.splice_eq_local_probe hX hp ?_ ?_ <;> intro h i <;>
    have hm := component_modulus_eq_base_mul_M_mul_v D i.1
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_full_probe_of_frobenius hm
      (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) _ σ hSigma p.1.ι
      (D.clearing_integer_residue_ne_zero h) (D.frobenius_prime_conditions p h).1 (by simp [probeIdeal, h])) hPhi
  · exact partition_eq_of_equal_map_kernels w.W (X i)
      (ker_full_probe_of_principal hm
      (D.full_modulus_eq_component_mul_tail i.1) (w.binaryFormBasisPolynomial 1) _ σ hSigma
      (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp [probeIdeal, h])) hPhi

open Classical in
/-- The weighted logarithmic cardinalities of the outer digit spaces are controlled by two digit box sums. -/
theorem outer_log_card_sum_le_digit_box_sums (hX : IsLocallyUniform fun o i ↦ X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.normalizedPrimeLogWeight p * ∑ i : κ × Fin D.N, D.extendedLocalWeight i.1 p * Real.log (Nat.card (D.RemainingCoordinates i.1)) ≤
      digitBoxSum (D.ν X) (kernelPartitionFiltration w.W fun o i ↦ tailDigits (componentModulus i.1) (D.v' i.1) (X i o)) +
        digitBoxSum (D.ν X) (kernelPartitionFiltration w.W fun o i ↦ truncatedOuterDigits w.m0 (D.M i.1) D.v₁ (componentModulus i.1) (X i o)) := by
  obtain ⟨i1, i2, i3, i4⟩ := nz_B D
  have hM := D.full_modulus_eq_component_mul_tail
  have hU := (locally_uniform_pi_iff.mp hX).1
  have hm := component_modulus_eq_base_mul_M_mul_v D
  have hK i := Setoid.ext_iff.mp (ker_outer_digits_eq_ker_split_outer (D := w.D) (hm i) (hM i))
  simp only [digitBoxSum, ν, local_family_of_finset_supp]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [local_family_of_finset_apply_of_mem _ hp, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _))
  obtain ⟨Γ, Z, hZ, hR, hE⟩ : ∃ (Γ : κ × Fin D.N → Type) (Z : ∀ i, DigitSampleSpace → Γ i), IsIndependentDigitFamily Z ∧
      (∀ i, IsDeterminedBy (D.replicatedOuterDigits X i) (Z i)) ∧ D.localProbeFiltration X p = spliceConfig w.W Z fun i ↦ (D.extendedLocalWeight i.1 p).toNNReal := by
    by_cases hPs : p ∈ D.Ps
    · exact ⟨_, _, D.indep_prime_probe_family hX p.1.ι, fun _ _ _ h ↦ congrArg Prod.snd h, by simp only [localProbeFiltration, extendedLocalWeight, if_pos hPs] <;> rfl⟩
    · exact ⟨_, _, D.indep_prime_probe_family hX (reduceBasisCoords (w.binaryFormBasisPolynomial 1) D.N₀), fun _ _ _ h ↦ congrArg Prod.snd h, D.aux_probe_splice hX hPs ((Finset.mem_union.mp hp).resolve_left hPs)⟩
  rw [hE]
  refine le_trans ?_ (add_le_add (EquivariantRankArrow.entropy_sum_le_place_pairing w.toNumberFieldLocalShuktaData Z _ hZ hZ.1
      (fun i ↦ (uniform_prefix_tail_digits (hm i.1) (hM i.1) (hU i)).snd)
      (fun i o o' h ↦ congrArg Prod.snd ((hK i.1 _ _).1 (hR i o o' h))) p)
    (EquivariantRankArrow.entropy_sum_le_place_pairing w.toNumberFieldLocalShuktaData Z _ hZ hZ.1
      (fun i ↦ (uniform_middle_truncated_outer_digits (hm i.1) (hM i.1) (hU i)).snd)
      (fun i o o' h ↦ congrArg Prod.fst ((hK i.1 _ _).1 (hR i o o' h))) p))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add, ← Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ← Nat.cast_mul]
  refine mul_le_mul (Real.le_coe_toNNReal _) (le_of_eq ?_) (by positivity) (by positivity)
  congr 2
  simp [Nat.card_eq_fintype_card, RemainingCoordinates, modularBasisCoordinates, mul_pow, mul_comm, mul_assoc]

end ReplicatedDigitPairingData

end

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
