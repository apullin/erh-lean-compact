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
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
    have hIndexPos : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ hIndexPos
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : modularBasisCoordinates w.D N →+ primeFieldAlgClosure p.1.P :=
    { toFun := fun x ↦ ∑ c, ZMod.castHom hPN (primeFieldAlgClosure p.1.P) (x c) * p.1.ι (w.binaryFormBasisPolynomial 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, reduceModularSample p X o = φ (X o) := by
    intro o
    simp only [reduceModularSample, ShuktaAnalyticData.liftBasisVariable, liftModularBasisVector, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : modularBasisCoordinates w.D N →+ φ.range := φ.rangeRestrict
  let E : DigitSampleSpace → φ.range := fun o ↦ f (X o)
  have hE := hX.comp (equal_fiber_sizes_of_surjective_add_hom f φ.rangeRestrict_surjective)
  have hReducedSampleEqQuotientImage : ∀ o, reduceModularSample p X o = (E o : primeFieldAlgClosure p.1.P) := fun o ↦ hcap o
  have hModularCoordinateCardPos := card_pos_iff.2 ⟨X (Classical.arbitrary DigitSampleSpace)⟩
  have hReductionImageCardPos := card_pos_iff.2 ⟨E (Classical.arbitrary DigitSampleSpace)⟩
  have hFiberCardOrComparison : ∀ d, card {a // f a = d} * card φ.range = card (modularBasisCoordinates w.D N) := by
    intro d
    have h1 : uniformEventProb (fun ω ↦ E ω = d) = 1 / card φ.range := hE.2 d
    rw [event_prob_of_locally_uniform hX (fun a ↦ f a = d), SharedLabelAssignment.uniformEventProb] at h1
    rw [card_subtype]
    have hSourceCardRealPos : (0 : ℝ) < card (modularBasisCoordinates w.D N) := by exact_mod_cast hModularCoordinateCardPos
    have hTargetCardRealPos : (0 : ℝ) < card φ.range := by exact_mod_cast hReductionImageCardPos
    rw [div_eq_div_iff hSourceCardRealPos.ne' hTargetCardRealPos.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := card (modularBasisCoordinates w.D N) / card φ.range with hScaleDef
  have hm := fun d ↦ Nat.eq_div_of_mul_eq_left hReductionImageCardPos.ne' (hFiberCardOrComparison d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d ↦ equivFinOfCardEq (hm d)
  let Φ : modularBasisCoordinates w.D N ≃ φ.range × Fin m :=
    (sigmaFiberEquiv f).symm.trans ((sigmaCongrRight e).trans (sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a ↦ rfl
  set R : DigitSampleSpace → Fin m := fun ω ↦ (Φ (X ω)).2 with hCutoffDefinition
  have hp : commonRefinement E R = fun ω ↦ Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : IsLocallyUniform (commonRefinement E R) := by
    rw [hp]
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv hX Φ
  obtain ⟨-, hR, hNodeRadiusEq⟩ := locally_uniform_pair_iff.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine hNodeRadiusEq.mono ?_ (determined_by_refl R)
    intro ω ω' h
    rw [hReducedSampleEqQuotientImage, hReducedSampleEqQuotientImage, h]
  · ext ω ω'
    rw [ker_def, ker_def]
    constructor
    · intro h
      simp only [commonRefinement, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [hReducedSampleEqQuotientImage, hReducedSampleEqQuotientImage] at this
      exact this
    · intro h
      simp only [commonRefinement, Prod.mk.injEq]
      exact ⟨by rw [hReducedSampleEqQuotientImage, hReducedSampleEqQuotientImage]; simp only [E, h], by simp only [hCutoffDefinition, h]⟩
  · have h1 : m ≤ card (modularBasisCoordinates w.D N) := Nat.div_le_self _ _
    have h2 : card (modularBasisCoordinates w.D N) = N ^ card w.D := by
      rw [card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem profile_mass_eq_zero_index_integral {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n} (hn : 1 ≤ n) :
    logTotalValuation n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold logTotalValuation
  refine Finset.sum_eq_single 0 (fun m _ hm ↦ ?_) (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem binary_profile_mass_eq_mass_one g iA Q {n} (hn : 1 ≤ n) :
    logTotalValuation n (residueWindowProfile g iA Q) = logTotalValuation 1 (residueWindowProfile g iA Q) := by
  have ha : ∀ m, m ≠ 0 → residueWindowProfile g iA Q m = 0 := fun m hm ↦ by
    funext μ
    simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, hm]
  rw [profile_mass_eq_zero_index_integral ha hn, profile_mass_eq_zero_index_integral ha le_rfl]

private theorem indep_of_joint_indep_of_ne {σ} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z)
    {j k} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := h.exists_disjoint_support_realization
  have h' := (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport j) (hRenamedCoordinateSupport k) (hd hjk)).renameDigits g⁻¹
  have e : ∀ {Θ : Type} (Y : DigitSampleSpace → Θ), renameDigits g⁻¹ (renameDigits g Y) = Y := fun Y ↦ by
    simpa using DigitProbabilityLemmas.rename_digits_mul_inv_cancel g⁻¹ Y
  rwa [e, e] at h'

open ShuktaAnalyticData Function in
/-- The coordinate profile mass minus the approximation error is bounded by the pairing of the realization with the original coordinate partition. -/
theorem profile_mass_le_coordinate_pairing {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) α :
    logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) - (sc.T ^ 5)⁻¹ ≤ conePairing (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) (kernelPartitionFiltration w.W (fixedEntryIndex α)) := by
  classical
  haveI : w.W.IsDense := Ext.extended_filtered_system_is_dense _
  obtain ⟨Λ, hPointwiseRewrite, -⟩ := K.good κ N id injective_id hN
  have hPlacedRealizationFormula : K.U.projectiveFamilyBoxSum N hN fixedEntryIndex = Λ.toRealCoordinates fixedEntryIndex := (hPointwiseRewrite fixedEntryIndex hL).symm
  have hU := locally_uniform_pi_iff.1 hL
  have hsum : ∑ γ, conePairing (kernelPartitionFiltration w.W (fixedEntryIndex α)) (Λ.part γ (fixedEntryIndex γ)) ≤ conePairing (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) (kernelPartitionFiltration w.W (fixedEntryIndex α)) := by
    rw [hPlacedRealizationFormula, cone_pairing_comm]
    exact pairing_finset_box_fold _ _ _
  have hVanishing : ∀ γ, γ ≠ α → conePairing (kernelPartitionFiltration w.W (fixedEntryIndex α)) (Λ.part γ (fixedEntryIndex γ)) = 0 := by
    intro γ hγ
    rw [cone_pairing_comm]
    exact (pairing_joint_full_of_indep (indep_of_joint_indep_of_ne hU.2 hγ) (Λ.fix γ (fixedEntryIndex γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h ↦ hVanishing γ h) (by simp)] at hsum
  have hα := Λ.pairing_mass_error_le α (fixedEntryIndex α) (hU.1 α)
  have he : extend id (fun β ↦ residueWindowProfile g (K.iA β) (inverseFrobeniusExponent p)) 0 α = residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p) :=
    injective_id.extend_apply _ _ α
  have hm : galoisProfileMass sc (extendSingleAutomorphismProfiles id σ fun β ↦ residueWindowProfile g (K.iA β) (inverseFrobeniusExponent p)) α =
      logTotalValuation 1 (residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) := by
    unfold galoisProfileMass
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [extendSingleAutomorphismProfiles, hτ, logTotalValuation]) (by simp)]
    simp only [extendSingleAutomorphismProfiles]
    rw [he]
    exact binary_profile_mass_eq_mass_one g (K.iA α) (inverseFrobeniusExponent p) sc.one_le_digit_depth
  rw [hm, cone_pairing_comm] at hα
  linarith [(abs_le.1 hα).1]

theorem zero_compatible_with_block (w : ShuktaAnalyticData L) (B : DigitBlock) : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) 0 := by
  rw [(block_top_and_opposite w.toNumberFieldLocalShuktaData B).is_split_along_iff_pairing_sum_zero]; simp

theorem block_compatible_list_box (w : ShuktaAnalyticData L) (B : DigitBlock) (l : List w.W.M.F)
    (h : ∀ x ∈ l, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) x) :
    ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using zero_compatible_with_block w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact block_compatible_box_add w.toNumberFieldLocalShuktaData B (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

theorem block_compatible_finset_box (w : ShuktaAnalyticData L) (B : DigitBlock) {σ : Type} s (u : σ → w.W.M.F)
    (h : ∀ i, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (u i)) : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (finsetBoxFold s u) := by
  unfold finsetBoxFold
  exact block_compatible_list_box w B _ fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

/-- Convolving compatible filtrations with zero dual pairing preserves zero pairing with the block's dual. -/
theorem dual_pairing_list_box_eq_zero (w : ShuktaAnalyticData L) (B : DigitBlock) (l : List w.W.M.F)
    (h : ∀ x ∈ l, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) x) (h0 : ∀ x ∈ l, conePairing (B.negateInput w.W) x = 0) :
    conePairing (B.negateInput w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have hPreservedCondition := (block_top_and_opposite w.toNumberFieldLocalShuktaData B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := block_compatible_list_box w B l fun x hx ↦ h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [hPreservedCondition.pairing_box_eq_add_of_flat_locus (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx ↦ h x (by simp [hx])) (fun x hx ↦ h0 x (by simp [hx])), add_zero]

/-- A finite convolution of compatible filtrations with zero dual pairing has zero pairing with the dual block filtration. -/
theorem dual_pairing_finset_box_eq_zero (w : ShuktaAnalyticData L) (B : DigitBlock) {σ : Type} s (u : σ → w.W.M.F)
    (h : ∀ i, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (u i)) (h0 : ∀ i, conePairing (B.negateInput w.W) (u i) = 0) :
    conePairing (B.negateInput w.W) (finsetBoxFold s u) = 0 := by
  unfold finsetBoxFold
  refine dual_pairing_list_box_eq_zero w B _ (fun x hx ↦ ?_) fun x hx ↦ ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

/-- The context realization is compatible with a block representing one coordinate and compatible with all other coordinates. -/
theorem context_realization_compatible_block {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) α (B : DigitBlock)
    (hB : B.Is (fixedEntryIndex α)) (hoff : B.IsLocalOffBlock (fun o (β : {β // β ≠ α}) ↦ fixedEntryIndex β o)) :
    ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) := by
  haveI := w.toNumberFieldLocalShuktaData.toExt.extended_filtered_system_is_dense
  obtain ⟨hu, -⟩ := locally_uniform_pi_iff.1 hL
  obtain ⟨Λ, hPointwiseRewrite, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.projectiveFamilyBoxSum N hN fixedEntryIndex = finsetBoxFold Finset.univ fun γ ↦ Λ.part γ (fixedEntryIndex γ) := (hPointwiseRewrite fixedEntryIndex hL).symm
  rw [e]
  refine block_compatible_finset_box w B _ _ fun γ ↦ ?_
  by_cases hγ : γ = α
  · subst hγ
    exact block_compatible_of_finite_support w.toNumberFieldLocalShuktaData B (FiniteDigitModels.block_support_of_input_fixed hB (Λ.fix γ _ (hu γ)))
  · have statusFlagWeight : B.IsLocalOffBlock (fixedEntryIndex γ) := by
      refine ⟨hoff.1.comp (fun t ↦ t ⟨γ, hγ⟩), fun x y hxy ↦ ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B (Λ.replication_bound γ _ (hu γ)) (IsFixedOverVariable.complCoordPartition (Λ.fix γ _ (hu γ)) statusFlagWeight)).1

/-- A block compatible with the whole sample family is compatible with the context realization, which has zero pairing with its dual. -/
theorem context_realization_off_block_pairing {w : ShuktaAnalyticData L} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    hN (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (hL : IsLocallyUniform (fun o α ↦ fixedEntryIndex α o)) (B : DigitBlock)
    (hoff : B.IsLocalOffBlock (fun o α ↦ fixedEntryIndex α o)) :
    ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) ∧ conePairing (B.negateInput w.W) (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex) = 0 := by
  haveI := w.toNumberFieldLocalShuktaData.toExt.extended_filtered_system_is_dense
  obtain ⟨hu, -⟩ := locally_uniform_pi_iff.1 hL
  obtain ⟨Λ, hPointwiseRewrite, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.projectiveFamilyBoxSum N hN fixedEntryIndex = finsetBoxFold Finset.univ fun γ ↦ Λ.part γ (fixedEntryIndex γ) := (hPointwiseRewrite fixedEntryIndex hL).symm
  have hk : ∀ γ, ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) (Λ.part γ (fixedEntryIndex γ)) ∧ conePairing (B.negateInput w.W) (Λ.part γ (fixedEntryIndex γ)) = 0 := by
    intro γ
    have statusFlagWeight : B.IsLocalOffBlock (fixedEntryIndex γ) := by
      refine ⟨hoff.1.comp (fun t ↦ t γ), fun x y hxy ↦ ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData B (Λ.replication_bound γ _ (hu γ)) (IsFixedOverVariable.complCoordPartition (Λ.fix γ _ (hu γ)) statusFlagWeight)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨block_compatible_finset_box w B _ _ fun γ ↦ (hk γ).1,
    dual_pairing_finset_box_eq_zero w B _ _ (fun γ ↦ (hk γ).1) fun γ ↦ (hk γ).2⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.CoordinateResiduePairings
end
end
end
