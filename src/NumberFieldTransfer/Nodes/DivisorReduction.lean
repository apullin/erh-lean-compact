module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Lifts.CenteredComparisons
public import Amplification.Windows.QuarticTiles
public import Mathlib
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import PolynomialFiltration.DivisorData
public import ShuktaDegree.LatticeDegrees
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import RankedSubspace.ConstraintRealization
public import PolynomialFiltration.GradedSaturation
public import PolynomialFiltration.MultiplicationPullbacks
public import NumberFieldTransfer.Scalars.PrimeComponents
public import PolynomialFiltration.DivisorGeneration
public import Ultraproduct.TightFiltrations
public import PolynomialFiltration.GeneratedPairings
public import PolynomialFiltration.CompletedActions
public import RankedSubspace.Tensor.IntervalMaps
public import Filtration.Valued.OppositePairings
public import Filtration.Valued.ConvolutionMetric
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import NumberFieldTransfer.Nodes.ReductionErrors
public import Amplification.Lifts.ResidueTowerPairings
public import Valuation.Local.Saturation
public import ShuktaDegree.Nodes.FiniteJetProfilesPart2
import Filtration.Geometry.CatZeroSpaces
import ShuktaDegree.Nodes.FiniteJetProfilesPart3
public import Filtration.Partition.GaussianPairLaws
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DigitFiltration.Probability.LeaveOneOutProjection
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Profiles.FiberFieldExpansion

/-! Reduces graded divisors and their filtrations to residue fields and controls local jet pairings through integrated reduction orders. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

theorem factors_pair_of_factors {α β γ : Type} {A : DigitSampleSpace → α} {B : DigitSampleSpace → β} {Z : DigitSampleSpace → γ} (ha : IsDeterminedBy A Z)
    (hb : IsDeterminedBy B Z) : IsDeterminedBy (commonRefinement A B) Z :=
  by grind [IsDeterminedBy]

theorem factors_trans {α β γ : Type} {A : DigitSampleSpace → α} {B : DigitSampleSpace → β} {Z : DigitSampleSpace → γ} (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B Z) : IsDeterminedBy A Z :=
  by grind [IsDeterminedBy]

theorem entropy_eq_of_mutual_factors {α β : Type} {A : DigitSampleSpace → α} {B : DigitSampleSpace → β} (hA : Loc A) (hB : Loc B) (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B A) : H A = H B :=
  le_antisymm (entropy_le_of_fiber_imp hB h₁) (entropy_le_of_fiber_imp hA h₂)

theorem range_ncard_le_of_factors {α β : Type} {A : DigitSampleSpace → α} {Z : DigitSampleSpace → β} (h : IsDeterminedBy A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z ↦ A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    aesop
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

/-- Bounds the distance between original and quotient-box encoded partition filtrations via two-sided decoding failure probabilities. -/
theorem dist_partFiltration_quotBox_enc_le {K : Type} [Field K] (W : FilteredSubspaceSystem K) {O} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) π {q yMod Ω : ℕ} [NeZero q] [NeZero yMod]
    {X'' : DigitSampleSpace → modularBasisCoordinates D q} {Y₀ : DigitSampleSpace → modularBasisCoordinates D yMod} (hU : IsLocallyUniform (commonRefinement X'' Y₀)) (C : DigitSampleSpace → ℕ) (Y' : DigitSampleSpace → modularBasisCoordinates D yMod)
    (hC : IsDeterminedBy C (commonRefinement X'' Y₀))
    (hY' : IsDeterminedBy Y' (commonRefinement (fun ω ↦ X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))) Y₀)) {τ₀} (hτ : τ₀ ≤ 1 / 2)
    (f : modularBasisCoordinates D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod) (g : ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod → modularBasisCoordinates D q × ℕ)
    (hf : uniformEventProb (fun ω ↦ f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : uniformEventProb (fun ω ↦ g ((Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (kernelPartitionFiltration W (commonRefinement X'' C))
      (kernelPartitionFiltration W (commonRefinement (fun ω ↦ (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)))),
        optionalClassCode Ω (X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω))))) Y')) ≤
      2 * fanoBound τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log yMod) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : DigitSampleSpace → modularBasisCoordinates D q, X = fun ω ↦ X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)) := ⟨_, rfl⟩
  have hSubModEqX : ∀ ω, X'' ω - reduceBasisCoords b q (π * liftModularBasisVector b (Y₀ ω)) = X ω := by simp_all
  simp only [hSubModEqX] at hf hg ⊢
  rw [← hX] at hY'
  set V : DigitSampleSpace → modularBasisCoordinates D q × modularBasisCoordinates D yMod := commonRefinement X'' Y₀ with hV
  have hL := hU.1
  have hPartitionCompatibility : IsDeterminedBy X V := by grind [IsDeterminedBy]
  set quotBlockProj : DigitSampleSpace → (O ⧸ 𝔫) × (D → ℕ) := fun ω ↦ (Ideal.Quotient.mk 𝔫 (liftModularBasisVector b (X ω)), optionalClassCode Ω (X ω)) with hJointInputFactorization
  set Z₁ : DigitSampleSpace → modularBasisCoordinates D q × ℕ := commonRefinement X'' C with hOtherSupportCondition
  set Z₂ : DigitSampleSpace → ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod := commonRefinement quotBlockProj Y' with hZ2Def
  have hZ1FactorsV :=
    factors_pair_of_factors (fun ω ω' e ↦ by simp only [hV, Prod.ext_iff] at e
                                             exact e.1) hC
  have hProjFactorsV : IsDeterminedBy quotBlockProj V := fun ω ω' e ↦ by
    grind
  have hYpFactorsV :=
    factors_trans hY' (factors_pair_of_factors hPartitionCompatibility fun ω ω' e ↦ by simp only [hV, Prod.ext_iff] at e
                                                                                       exact e.2)
  have hZ2FactorsV := factors_pair_of_factors hProjFactorsV hYpFactorsV
  have hL₁ := hL.local_of_determined_by hZ1FactorsV
  have hL₂ := hL.local_of_determined_by hZ2FactorsV
  have hLocJointZ1Z2 := hL₁.commonRefinement hL₂
  set N : ℕ := q ^ Fintype.card D * yMod ^ Fintype.card D with hDiscretizationSizeDef
  have hcard : ∀ {α : Type} (A : DigitSampleSpace → α), IsDeterminedBy A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (range_ncard_le_of_factors hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN := hcard _ (factors_pair_of_factors hZ1FactorsV hZ2FactorsV)
  set decodedZ1 : DigitSampleSpace → modularBasisCoordinates D q × ℕ := fun ω ↦ g (Z₂ ω) with hDecodedZ1Def
  set integerCorrection : DigitSampleSpace → ((O ⧸ 𝔫) × (D → ℕ)) × modularBasisCoordinates D yMod := fun ω ↦ f (Z₁ ω) with hReferenceIdentity
  have hDecodedZ1FactorsZ2 : IsDeterminedBy decodedZ1 Z₂ := by grind [IsDeterminedBy]
  have hEncodedZ2FactorsZ1 : IsDeterminedBy integerCorrection Z₁ := by grind [IsDeterminedBy]
  have hpg : uniformEventProb (fun ω ↦ commonRefinement Z₁ Z₂ ω ≠ commonRefinement decodedZ1 Z₂ ω) ≤ τ₀ := by
    grind
  have hpf : uniformEventProb (fun ω ↦ commonRefinement Z₁ Z₂ ω ≠ commonRefinement Z₁ integerCorrection ω) ≤ τ₀ := by
    grind
  have hCoordinateCountBound := (hL₂.local_of_determined_by hDecodedZ1FactorsZ2).commonRefinement hL₂
  have hFirstInputIdentity : Loc (commonRefinement Z₁ integerCorrection) := hL₁.commonRefinement (hL₁.local_of_determined_by hEncodedZ2FactorsZ1)
  have hA := joint_sub_entropy_le_error_bound hLocJointZ1Z2 hCoordinateCountBound hN
  have hB := joint_sub_entropy_le_error_bound hLocJointZ1Z2 hFirstInputIdentity hN
  have hShiftPartitionFixedOverPair : IsDeterminedBy (commonRefinement decodedZ1 Z₂) (commonRefinement Z₁ Z₂) := by grind [IsDeterminedBy]
  have hPairFactorOrFixed : IsDeterminedBy (commonRefinement Z₁ integerCorrection) (commonRefinement Z₁ Z₂) := by grind [IsDeterminedBy]
  have hEntropyJointDecodedEq : H (commonRefinement (commonRefinement Z₁ Z₂) (commonRefinement decodedZ1 Z₂)) = H (commonRefinement Z₁ Z₂) :=
    entropy_eq_of_mutual_factors (hLocJointZ1Z2.commonRefinement hCoordinateCountBound) hLocJointZ1Z2 (fun ω ω' e ↦ Prod.ext e (hShiftPartitionFixedOverPair ω ω' e))
      (fun ω ω' e ↦ (Prod.ext_iff.1 e).1)
  have hEntropyDecodedZ2Eq : H (commonRefinement decodedZ1 Z₂) = H Z₂ :=
    entropy_eq_of_mutual_factors hCoordinateCountBound hL₂ (fun ω ω' e ↦ Prod.ext (hDecodedZ1FactorsZ2 ω ω' e) e) (fun ω ω' e ↦ (Prod.ext_iff.1 e).2)
  have hEntropyJointEncodedEq : H (commonRefinement (commonRefinement Z₁ Z₂) (commonRefinement Z₁ integerCorrection)) = H (commonRefinement Z₁ Z₂) :=
    entropy_eq_of_mutual_factors (hLocJointZ1Z2.commonRefinement hFirstInputIdentity) hLocJointZ1Z2 (fun ω ω' e ↦ Prod.ext e (hPairFactorOrFixed ω ω' e))
      (fun ω ω' e ↦ (Prod.ext_iff.1 e).1)
  have hEntropyZ1EncodedEq : H (commonRefinement Z₁ integerCorrection) = H Z₁ :=
    entropy_eq_of_mutual_factors hFirstInputIdentity hL₁ (fun ω ω' e ↦ Prod.ext e (hEncodedZ2FactorsZ1 ω ω' e)) (fun ω ω' e ↦ (Prod.ext_iff.1 e).1)
  rw [hEntropyJointDecodedEq, hEntropyDecodedZ2Eq] at hA
  rw [hEntropyJointEncodedEq, hEntropyZ1EncodedEq] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log yMod with hT
  have hLogPowerProductExpansion : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, hDiscretizationSizeDef, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne yMod)), Real.log_pow, Real.log_pow]
  have mono : ∀ conditionalPermutation : ℝ, conditionalPermutation = uniformEventProb (fun ω ↦ commonRefinement Z₁ Z₂ ω ≠ commonRefinement decodedZ1 Z₂ ω) ∨
      conditionalPermutation = uniformEventProb (fun ω ↦ commonRefinement Z₁ Z₂ ω ≠ commonRefinement Z₁ integerCorrection ω) → conditionalPermutation ≤ τ₀ →
      Real.binEntropy conditionalPermutation + conditionalPermutation * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro conditionalPermutation hpe hle
    have hDisagreeProbNonneg : 0 ≤ conditionalPermutation := by
      rcases hpe with rfl | rfl <;> exact uniform_event_prob_nonneg _
    have hWeightNonneg : 0 ≤ τ₀ := hDisagreeProbNonneg.trans hle
    have hBinEntropyBound : Real.binEntropy conditionalPermutation ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hDisagreeProbNonneg, by linarith⟩ ⟨hWeightNonneg, by linarith⟩ hle
    have hTargetNonzero : 0 ≤ T := by positivity
    rw [hLogPowerProductExpansion]
    nlinarith
  calc dist (kernelPartitionFiltration W Z₁) (kernelPartitionFiltration W Z₂) ≤ √(H (commonRefinement Z₁ Z₂) - H Z₂) + √(H (commonRefinement Z₁ Z₂) - H Z₁) := dist_partition_le_joint_entropy hL₁ hL₂
    _ ≤ fanoBound τ₀ T + fanoBound τ₀ T := add_le_add (Real.sqrt_le_sqrt (hA.trans (mono _ (Or.inl rfl) hpg))) (Real.sqrt_le_sqrt (hB.trans (mono _ (Or.inr rfl) hpf)))
    _ = 2 * fanoBound τ₀ T := by ring

end ShuktaAnalysis.Field
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShuktaAnalyticData

theorem HasAccurateFieldWindow.mono (w : ShuktaAnalyticData L) {c c' : ℕ} (hcc : c ≤ c') {sc : DigitApproximationScales} {g} (h : w.HasAccurateFieldWindow c' sc g) :
    w.HasAccurateFieldWindow c sc g := ⟨HasAccurateScaledWindow.mono hcc h.1, HasScaledFieldWindow.prime_window_of_exponent_le w h.2 (le_trans (by norm_num) sc.hundred_le_scale) hcc⟩

theorem HasAccurateFieldWindow.of_compatible_scale (w : ShuktaAnalyticData L) {c : ℕ} {sc sc₁ : DigitApproximationScales} {g} (h : w.HasAccurateFieldWindow c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.HasAccurateFieldWindow c sc₁ g := by
  unfold HasAccurateFieldWindow HasScaledFieldWindow HasAccurateScaledWindow HasScaledPrimeWindow at *
  grind

theorem HasApproximateProjectivePair.of_scale_bounds (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b}
    (J : w.HasApproximateProjectivePair sc β q a) (h : a = b) : ∃ J' : w.HasApproximateProjectivePair sc β q b, J'.Y = J.Y := by
  aesop

end ShuktaAnalyticData

theorem HasRationalDigitBoxApproximation.entropyProfile_nonneg (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.HasRationalDigitBoxApproximation J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := exists_fresh_uniform_block (∀ α, modularBasisCoordinates w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω ↦ E ω α) hE
  exact le_trans (Ext.number_field_filtration_degree_nonneg _ hy.fin) hy.ht

theorem HasRationalDigitBoxApproximation.mono_digit_box_approximation_bounds (w : ShuktaAnalyticData L) {sc sc' : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)}
    {J' : ∀ α, w.HasApproximateProjectivePair sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.HasRationalDigitBoxApproximation J R D ε) :
    w.HasRationalDigitBoxApproximation J' R D ε := by
  intro X hX
  have e : w.boxDigitPatternLifts J' X = w.boxDigitPatternLifts J X := by
    grind [ShuktaAnalyticData.boxDigitPatternLifts]
  aesop

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Finds k distinct negative integers in [-(k+2), -1] avoiding a forbidden finset of size at most two. -/
theorem exists_neg_int_nodes_disjoint (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
    ∃ cN : Fin k → ℤ, Function.Injective cN ∧
      ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
  classical
  set I : Finset ℤ := Finset.Icc (-((k : ℤ) + 2)) (-1) with hI
  have hIc : I.card = k + 2 := by
    aesop
  have hExceptionalPrimeEstimate : (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun x ↦ ((x : ℤ) : 𝓞 L)) ?_ ?_) hF
    · intro x hx
      simp_all
    simp
  have hsplit : (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F).card +
      (I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∉ F).card = I.card := by
    convert Finset.card_filter_add_card_filter_not (s := I) (fun x ↦ ((x : ℤ) : 𝓞 L) ∈ F)
  set S : Finset ℤ := I.filter fun x ↦ ((x : ℤ) : 𝓞 L) ∉ F with hS
  have hScalePowerLeK : k ≤ S.card := by
    omega
  obtain ⟨t, scalarExtensionGaloisAction, htc⟩ := Finset.exists_subset_card_eq hScalePowerLeK
  refine ⟨fun i ↦ t.orderEmbOfFin htc i, (t.orderEmbOfFin htc).injective, fun v ↦ ?_⟩
  have h := scalarExtensionGaloisAction (Finset.orderEmbOfFin_mem t htc v)
  simp_all

/-- Bounds the prime-weight measure of primes dividing a nonzero algebraic integer in terms of its house. -/
theorem small_exceptional_weight_mod_prime_nz (w : ShuktaAnalyticData L) {ω} (hω : w.HasFiniteSupportBound ω) {a : 𝓞 L} (ha : a ≠ 0) {T'} (hT' : 0 ≤ T')
    (hH : Real.log (1 + NumberField.house (a : L)) ≤ T') :
    ω.HasSmallExceptionalPrimeWeight (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P ↦ w.readIndexedCoordinate P 1 a ≠ 0 := by
  have hFiltrationNormNonneg : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have hM := w.exceptional_weight_residue_vanishing hω ha (Hn := 1 + NumberField.house (a : L)) (by linarith) (by linarith)
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hM (by
    refine (div_le_div_iff_of_pos_right ω.prime_weight_normalizer_pos).2 ?_
    nlinarith) fun P hSelectedWitnessCondition hP ↦ ?_
  have hPs := hω hSelectedWitnessCondition
  intro h0
  exact hP hPs ((w.residue_embedding_eq_zero_iff_level_one hPs a).2 h0)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearedNodeConstruction

theorem height_log_param_bounds {T β modulusFactor fieldConstant R} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hR : 1 ≤ R) :
    0 ≤ modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) * Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) ∧
    modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) * Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have hTargetNonzero : 0 < T := by linarith
  have hS := pow_pos hTargetNonzero 200
  have hA : modulusFactor * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ modulusFactor * (R + 2) := by nlinarith
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    bound
  have log_node_abs_le_sq : Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  set terminalInputIndex := Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) with hCoordinateCountBound
  have hSecondComparison := mul_le_mul hConstantLeThreshold hFactorLeScale (by linarith) hTargetNonzero.le
  have hDimCardNonneg : 0 ≤ fieldConstant * modulusFactor := by positivity
  have hCoeffProdUpper :=
    mul_le_mul hSecondComparison hA (by linarith) (by positivity)
  have hCoeffProdNonneg : 0 ≤ fieldConstant * modulusFactor * (modulusFactor * (R + 2)) := by positivity
  have h2 :=
    mul_le_mul hCoeffProdUpper log_node_abs_le_sq hLogArgumentGeOne (by positivity)
  have hNormalizationFactorCondition := mul_nonneg hCoeffProdNonneg hLogArgumentGeOne
  have h3 : modulusFactor * (β * R) ≤ T * (β * R) := by bound
  have hAbsorbIntoPowThirty : 0 ≤ modulusFactor * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have hCorrespondenceTransfer : T ≤ T ^ 204 := by
    bound
  have hAggregateEquality : R ≤ R ^ 2 := by nlinarith
  have h4 := mul_le_mul hCorrespondenceTransfer hAggregateEquality (by linarith) (by positivity)
  have hQuantityNonneg : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    nlinarith
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := by nlinarith
  grind

theorem prime_weight_denom_bound_le {T β modulusFactor basisIndexDecidableEq fieldConstant R} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hDenominatorCondition : 0 ≤ basisIndexDecidableEq) (hCoordinateSupportBound : basisIndexDecidableEq ≤ T) (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hR : 1 ≤ R) :
    basisIndexDecidableEq * (8 * (modulusFactor * (R + 2)) * modulusFactor ^ 3 * (modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) *
      Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := height_log_param_bounds hT hβ hN1 hFactorLeScale hc0 hConstantLeThreshold hR
  have hTargetNonzero : 0 < T := by linarith
  have hA : modulusFactor * (R + 2) ≤ 3 * T * R := by nlinarith
  have hSupportingCondition : 0 ≤ modulusFactor * (R + 2) := by nlinarith
  have hCountCubeBound := pow_le_pow_left₀ (by linarith) hFactorLeScale 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) * Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹) with hAuxQuantityDef
  have h1 : 8 * (modulusFactor * (R + 2)) * modulusFactor ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    by bound
  have h2 :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 :=
    mul_le_mul hCoordinateSupportBound h2 (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hI0) hTargetNonzero.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  have hConstLeTPow191 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := by bound
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have := mul_le_mul_of_nonneg_left hConstLeTPow191 (pow_pos hTargetNonzero 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  linarith

theorem scaled_height_param_le_pow {T β modulusFactor fieldConstant MatchesOrbitActivity R} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hWitnessEstimate : MatchesOrbitActivity ≤ β * T ^ 2) (hR : 1 ≤ R) :
    MatchesOrbitActivity * (modulusFactor * (β * R) + fieldConstant * modulusFactor * (modulusFactor * (R + 2)) *
      Real.log (2 * (modulusFactor * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := height_log_param_bounds hT hβ hN1 hFactorLeScale hc0 hConstantLeThreshold hR
  have hTargetNonzero : 0 < T := by linarith
  have h1 := mul_le_mul hWitnessEstimate hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have hConstLeScalePow19 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have : T ^ 2 ≤ T ^ 794 := by bound
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    have := mul_le_mul_of_nonneg_left h' (pow_pos hTargetNonzero 206).le
    linarith
  bound

theorem prime_weight_threshold_le_lambda {T β modulusFactor basisIndexDecidableEq fieldConstant Λ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hDenominatorCondition : 0 ≤ basisIndexDecidableEq) (hCoordinateSupportBound : basisIndexDecidableEq ≤ T) (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    basisIndexDecidableEq * (8 * (modulusFactor * (T ^ cH + 2)) * modulusFactor ^ 3 * (modulusFactor * (β * T ^ cH) + fieldConstant * modulusFactor * (modulusFactor * (T ^ cH + 2)) *
      Real.log (2 * (modulusFactor * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  refine (prime_weight_denom_bound_le hT hβ hN1 hFactorLeScale hDenominatorCondition hCoordinateSupportBound hc0 hConstantLeThreshold (one_le_pow₀ (by linarith))).trans (le_trans ?_ hΛ)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by
    bound) (by positivity)

theorem scaled_height_param_pow_le {T β modulusFactor fieldConstant MatchesOrbitActivity} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T)
    (hc0 : 0 ≤ fieldConstant) (hConstantLeThreshold : fieldConstant ≤ T) (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity) (hWitnessEstimate : MatchesOrbitActivity ≤ β * T ^ 2) :
    MatchesOrbitActivity * (modulusFactor * (β * T ^ cH) + fieldConstant * modulusFactor * (modulusFactor * (T ^ cH + 2)) *
      Real.log (2 * (modulusFactor * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  refine (scaled_height_param_le_pow hT hβ hN1 hFactorLeScale hc0 hConstantLeThreshold hNormScaleNonneg hWitnessEstimate (one_le_pow₀ (by linarith))).trans ?_
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    ring
  rw [e]
  bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearedNodeConstruction
noncomputable section
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

/-- Reduces each graded subspace of a divisor to the residue field. -/
def reducedGradedSteps (𝔟 : SaturatedGradedFamily M) : GradedSubspaceFamily R := fun e ↦ Z.red (𝔟.b e)

theorem reduced_graded_steps_compatible (𝔟 : SaturatedGradedFamily M) : (Z.reducedGradedSteps 𝔟).IsLinearMulStable := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (linearPolynomialMulMatrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.reduction_map_le_and_defect_le (linearPolynomialMulMatrix a b e) (𝔟.b e)
    rw [linear_polynomial_mul_matrix_map] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp [toF]
    rw [linear_polynomial_mul_matrix_map]
    exact 𝔟.sat.mul _ _ e
  have hsplit : linearPolynomialMulMatrix α β e = α • linearPolynomialMulMatrix (1 : primeFieldAlgClosure P) 0 e + β • linearPolynomialMulMatrix (0 : primeFieldAlgClosure P) 1 e := by
    ext i j
    simp [linearPolynomialMulMatrix]
  show (Z.red (𝔟.b e)).map (linearPolynomialMulMatrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (FiniteJetPairings.matrix_map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · refine (SubspaceSystem.Sub.matrix_map_smul_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (SubspaceSystem.Sub.matrix_map_smul_le _ _ _).trans ?_
    simpa using key 0 1

/-- Generates a graded divisor from the reductions of its graded subspaces. -/
def reduceGradedDivisor (𝔟 : SaturatedGradedFamily M) : SaturatedGradedFamily R := SaturatedGradedFamily.gen (Z.reducedGradedSteps 𝔟) (Z.reduced_graded_steps_compatible 𝔟)

end SubspaceReduction

section RenamingActionSection
open Polynomial

theorem homogeneous_representative_ne_zero {K : Type} [Field K] (s : OnePoint K) : toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [toRealCoordinates]
  | coe a => simp [toRealCoordinates]

theorem polynomial_mul_matrix_linear {K : Type} [Field K] (α β : K) n :
    polynomialMulMatrix (C α * X + C β) n (n + 1) = linearPolynomialMulMatrix α β n := by
  ext i j
  simp [polynomialMulMatrix, linearPolynomialMulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- Stability under linear pullbacks gives equality after pulling back along multiplication by a product of nonzero linear factors. -/
theorem IsSaturated.pullback_prod_linear_eq {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K} {a : GradedSubspaceFamily N} (h : a.IsSaturated) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).pullbackTensorValuation (polynomialMulMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    show (a e).pullbackTensorValuation (polynomialMulMatrix (1 : K[X]) e e) = a e
    rw [GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
  | succ m ih =>
    intro l hl e
    have hWitnessQuantitativeBound : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (GradedSaturation.is_linear_form_product_finset (fun i : Fin m ↦ l i.succ) fun i ↦ hl _).linear_form_product_nat_degree_le
      omega
    rw [Fin.prod_univ_succ, ← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hWitnessQuantitativeBound, ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
    show ((a (e + m + 1)).pullbackTensorValuation (polynomialMulMatrix (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).pullbackTensorValuation _ = a e
    rw [polynomial_mul_matrix_linear, h _ _ _ (hl 0)]
    simp_all

theorem IsSaturated.graded_closure_eq_of_pullback_stable {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K} {a : GradedSubspaceFamily N} (h : a.IsSaturated) : a.saturateGradedFamily = a := by
  funext e
  refine le_antisymm ?_ (GradedSaturation.graded_family_le_saturation a e)
  exact iSup_le fun m ↦ iSup_le fun l ↦ iSup_le fun hl ↦ (IsSaturated.pullback_prod_linear_eq h m l hl e).le


/-- The ranks of graded subspaces bound the rank of evaluation at a nonzero homogeneous pair. -/
theorem graded_eval_rank_le_growth {K} [Field K] {N} {a : GradedSubspaceFamily N} (h : a.IsLinearMulStable) {ρ}
    (hlg : ∀ e : ℕ, RankedSubspaceSystem.subspaceRank (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) e :
    RankedSubspaceSystem.subspaceRank (M := N) ((a e).map (homogeneousEvaluationMatrix p e)) ≤ ρ := by
  set L := RankedSubspaceSystem.subspaceRank (M := N) ((a e).map (homogeneousEvaluationMatrix p e))
  have step : ∀ j : ℕ, RankedSubspaceSystem.subspaceRank (a (e + j)) + L ≤ RankedSubspaceSystem.subspaceRank (a (e + j + 1)) := by
    intro j
    have h1 := GradedSaturation.rank_eq_evaluation_add_linear_kernel (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) (e + j)) :=
      SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (h _ _ _)
    have h3 : (a e).map (homogeneousEvaluationMatrix p e) ≤ (a (e + j + 1)).map (homogeneousEvaluationMatrix p (e + j + 1)) :=
      GradedSaturation.evaluation_images_monotone h hp (by omega)
    have h4 := RankedSubspaceSystem.subspace_rank_mono h2
    have h5 := RankedSubspaceSystem.subspace_rank_mono h3
    linarith
  have ind : ∀ j : ℕ, j * L + RankedSubspaceSystem.subspaceRank (a e) ≤ RankedSubspaceSystem.subspaceRank (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      grind
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := RankedSubspaceSystem.subspace_rank_nonneg (a e)
    grind
  by_contra hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have := hj j
  rw [div_lt_iff₀ (by linarith)] at hj'
  nlinarith

end RenamingActionSection


namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

theorem red_bot_eq_bot {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt ↦ ?_).symm
  have h := RankedSubspaceSystem.strictMono_subspace_rank hlt
  rw [Z.reduction_preserves_rank, RankedSubspaceSystem.subspace_rank_bot, RankedSubspaceSystem.subspace_rank_bot] at h
  simp_all

theorem red_pullback_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.pullbackTensorValuation (toF t)) ≤ (Z.red S).pullbackTensorValuation (t.map ι) :=
  SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 ((Z.reduction_map_le_and_defect_le t _).trans (Z.red.monotone (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 le_rfl)))

theorem red_coordinate_product {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (coordinateProduct U) = coordinateProduct fun j ↦ Z.red (U j) := by
  classical
  refine GradedMatrixCalculus.subspace_eq_of_le_of_rank_ge (by
    refine le_iInf fun j ↦ ?_
    let t : Matrix Unit J O := Matrix.of fun _ i ↦ if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i ↦ if i = j then (1 : 𝔽) else 0) := by
      aesop
    have ht' : t.map ι = (fun (_ : Unit) i ↦ if i = j then (1 : primeFieldAlgClosure P) else 0) := by
      aesop
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.red_pullback_le t (U j)
    rw [ht, ht'] at this
    exact this) (le_of_eq ?_)
  rw [Z.reduction_preserves_rank, rank_coordinate_product_eq_sum, rank_coordinate_product_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Z.reduction_preserves_rank _

/-- Reduction preserves the divisor condition and endomorphism rank, weakly decreases degree, and contains each reduced graded subspace. -/
theorem reduce_divisor_rank_degree_le {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    (Z.reduceGradedDivisor 𝔟).HasBoundedDegreeDefect ∧ (Z.reduceGradedDivisor 𝔟).endomorphismRank = 𝔟.endomorphismRank ∧ (Z.reduceGradedDivisor 𝔟).degreeDefect ≤ 𝔟.degreeDefect ∧
      ∀ e, Z.reducedGradedSteps 𝔟 e ≤ (Z.reduceGradedDivisor 𝔟).b e := by
  have hEventuallyLocal :=
    fun s e ↦ graded_eval_rank_le_growth (Z.reduced_graded_steps_compatible 𝔟) (by
    intro e
    have := 𝔟.level_deficit_monotone (Nat.zero_le e)
    simp only [reducedGradedSteps, Z.reduction_preserves_rank]
    simp only [Nat.cast_zero, zero_mul, (GradedSaturation.rank_fin_zero_subspace _)] at this
    linarith) (homogeneous_representative_ne_zero s) e
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedGradedFamily.saturation_rank_and_defect_bounds (Z.reduced_graded_steps_compatible 𝔟) 𝔟.endomorphismRank 𝔟.degreeDefect hEventuallyLocal (by
    intro e
    simp [reducedGradedSteps, Z.reduction_preserves_rank]
    have := le_ciSup h e
    unfold SaturatedGradedFamily.degreeDefect
    linarith)
  aesop

theorem reduce_graded_divisor_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) : Z.reduceGradedDivisor 𝔟 ≤ Z.reduceGradedDivisor upperGradedFamily := by
  intro e
  show (Z.reducedGradedSteps 𝔟).saturateGradedFamily e ≤ (Z.reducedGradedSteps upperGradedFamily).saturateGradedFamily e
  rw [GradedSaturation.saturation_eq_iSup_linear_products, GradedSaturation.saturation_eq_iSup_linear_products]
  refine iSup_mono fun x ↦ ?_
  exact SubspaceSystem.Sub.subspace_pullback_mono _ (Z.red.monotone (SaturatedGradedFamily.subspace_le_iff_coe_le.1 h _))

theorem reduce_graded_divisor_const (S : M.Sub Unit) : Z.reduceGradedDivisor (SaturatedGradedFamily.const S) = SaturatedGradedFamily.const (Z.red S) := by
  have hReindexedProfileFormula : Z.reducedGradedSteps (SaturatedGradedFamily.const S) = (SaturatedGradedFamily.const (Z.red S)).b := by
    funext e
    exact Z.red_coordinate_product _
  apply SaturatedGradedFamily.ext
  show (Z.reducedGradedSteps (SaturatedGradedFamily.const S)).saturateGradedFamily = _
  rw [hReindexedProfileFormula]
  exact IsSaturated.graded_closure_eq_of_pullback_stable (SaturatedGradedFamily.const (Z.red S)).sat

end SubspaceReduction

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

/-- Reduces every step of a divisor filtration and preserves the filtration conditions. -/
def reduceDivisorFiltration (c : FiniteGradedFamilyFiltration M) : FiniteGradedFamilyFiltration R where
  step a := Z.reduceGradedDivisor (c.step a)
  fin := by
    have : (Set.range fun a ↦ Z.reduceGradedDivisor (c.step a)) = Z.reduceGradedDivisor '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.reduce_divisor_rank_degree_le (c.deg a)).1
  anti _ _ h := Z.reduce_graded_divisor_mono (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs ↦ by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.reduce_graded_divisor_const, Z.red_top_eq_top]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.reduce_graded_divisor_const, Z.red_bot_eq_bot]⟩

/-- Evaluates the reduced divisor filtration at a homogeneous pair in the residue field. -/
def reducedDivisorEval (c : FiniteGradedFamilyFiltration M) (p : primeFieldAlgClosure P × primeFieldAlgClosure P) : R.F := (Z.reduceDivisorFiltration c).evaluationFiber p

/-- Takes the supremum of the images of the reduced graded steps under the projective jet matrices. -/
def reducedJetSubspace (𝔟 : SaturatedGradedFamily M) (x : OnePoint (primeFieldAlgClosure P)) q : R.Sub (Fin q) :=
  ⨆ e, (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)

def scalarExtensionOrderHom (𝔟 : SaturatedGradedFamily M) (x : OnePoint (primeFieldAlgClosure P)) (q : ℕ) : ℝ := q * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q)

/-- Integrates the truncated reduction order over the steps of a divisor filtration. -/
def integratedReductionOrder (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) q := ∫ a, Z.scalarExtensionOrderHom (c.step a) x q

end SubspaceReduction

theorem sum_single_row_mul {K : Type} [Field K] e i b (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if i = k then b else 0) * f k) e]
  simp

theorem symm_power_succ_mul_trunc {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    homogeneousSubstitutionMatrix g (e + 1) * trunc K (e + 1) e = linearPolynomialMulMatrix (g 1 0) (g 1 1) e * homogeneousSubstitutionMatrix g e := by
  ext i j
  have hj := j.2
  set p : Polynomial K := rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j) with hp
  have hL : (homogeneousSubstitutionMatrix g (e + 1) * trunc K (e + 1) e) i j = (rowLinearPolynomial g 1 * p).coeff i := by
    simp [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [homogeneousSubstitutionMatrix, Fin.val_castSucc, ite_true, he, hp]
      ring_nf
    · grind
    simp
  have hWitnessQuantitativeBound : p.natDegree ≤ e - 1 := by
    calc p.natDegree ≤ (rowLinearPolynomial g 0 ^ (j : ℕ)).natDegree + (rowLinearPolynomial g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ (by
      unfold rowLinearPolynomial
      compute_degree)) (Polynomial.natDegree_pow_le_of_le _ (by
      unfold rowLinearPolynomial
      compute_degree))
      _ = e - 1 := by omega
  have hR : (linearPolynomialMulMatrix (g 1 0) (g 1 1) e * homogeneousSubstitutionMatrix g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp [Matrix.mul_apply, linearPolynomialMulMatrix, homogeneousSubstitutionMatrix, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, sum_single_row_mul e i (g 1 1) (fun k ↦ p.coeff k)]
  have hWeightedIntegrandEstimate : rowLinearPolynomial g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [hWeightedIntegrandEstimate, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hTailSumOrTruncEq : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hTailSumOrTruncEq]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with hGradedIndep | hColumnIndexPos
  · simp_all
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := by simp_all
    rw [hn, Polynomial.coeff_X_mul]
    rw [Finset.sum_eq_single ⟨n, (by omega)⟩]
    · simp
    · grind
    simp

theorem inverse_jet_succ_mul_linear {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) q e :
    jetExtractionMatrix g q (e + 1) * linearPolynomialMulMatrix (g 1 0) (g 1 1) e = jetExtractionMatrix g q e := by
  have trunc_mul_trunc_of_le [Field K] {q n e} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
    ext i j
    simp [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · rw [Finset.sum_eq_single ⟨i, (by omega)⟩]
      · simp
      · grind
      simp
    simp_all
  have h1 := isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg (e + 1))
  have h0 := isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)
  have key : (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
    calc (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 1 0) (g 1 1) e
        = (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 1 0) (g 1 1) e * (homogeneousSubstitutionMatrix g e * (homogeneousSubstitutionMatrix g e)⁻¹) := by
          simp_all
      _ = (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * (linearPolynomialMulMatrix (g 1 0) (g 1 1) e * homogeneousSubstitutionMatrix g e) * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          simp [Matrix.mul_assoc]
      _ = (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * (homogeneousSubstitutionMatrix g (e + 1) * trunc K (e + 1) e) * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          rw [symm_power_succ_mul_trunc]
      _ = trunc K (e + 1) e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          simp_all
  unfold jetExtractionMatrix
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc_of_le (Or.inr (Nat.le_succ e))]

theorem jet_image_eq_pullback_map_trunc {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} s q e (S : M.Sub (Fin e)) :
    S.map (jetExtractionMatrix (projectiveChartMatrix s) q e) = (S.pullbackTensorValuation (homogeneousSubstitutionMatrix (projectiveChartMatrix s) e)).map (trunc K q e) := by
  have hu : IsUnit (homogeneousSubstitutionMatrix (projectiveChartMatrix s) e).det :=
    isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero (by rw [projective_chart_det_eq_one]
                                                                   simp) e)
  unfold jetExtractionMatrix
  rw [← SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem reduced_jet_images_monotone (𝔟 : SaturatedGradedFamily M) (x : OnePoint (primeFieldAlgClosure P)) q :
    Monotone fun e ↦ (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e) := by
  refine monotone_nat_of_le_succ fun e ↦ ?_
  calc (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)
      = ((Z.reducedGradedSteps 𝔟 e).map (linearPolynomialMulMatrix ((projectiveChartMatrix x) 1 0) ((projectiveChartMatrix x) 1 1) e)).map
          (jetExtractionMatrix (projectiveChartMatrix x) q (e + 1)) := by
        rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, inverse_jet_succ_mul_linear (by rw [projective_chart_det_eq_one]
                                                                                        exact one_ne_zero)]
    _ ≤ (Z.reducedGradedSteps 𝔟 (e + 1)).map (jetExtractionMatrix (projectiveChartMatrix x) q (e + 1)) := SubspaceSystem.Sub.subspace_map_mono _ (Z.reduced_graded_steps_compatible 𝔟 ((projectiveChartMatrix x) 1 0) ((projectiveChartMatrix x) 1 1) e)

theorem reduced_jet_le_generated_jet {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x (q : ℕ) :
    Z.reducedJetSubspace 𝔟 x q ≤ (Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) q := by
  refine iSup_le fun e ↦ ?_
  rw [jet_image_eq_pullback_map_trunc]
  exact le_iSup_of_le e (SubspaceSystem.Sub.subspace_map_mono _ (SubspaceSystem.Sub.subspace_pullback_mono _ ((Z.reduce_divisor_rank_degree_le h).2.2.2 e)))

/-- The ranks of the finite graded jet images converge to the rank of their supremum. -/
theorem tendsto_rank_reduced_jet_images (𝔟 : SaturatedGradedFamily M) x (q : ℕ) :
    Filter.Tendsto (fun e ↦ RankedSubspaceSystem.subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)))
      Filter.atTop (nhds (RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q))) := by
  have hle :=
    fun e ↦ le_iSup (fun e ↦ (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) q e)) e
  obtain ⟨b, hb, ht⟩ := RankedSubspaceSystem.rank_limit_of_monotone_subspaces _ (Z.reduced_jet_images_monotone 𝔟 x q) ⟨RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q), by
    rintro _ ⟨e, rfl⟩
    exact RankedSubspaceSystem.strictMono_subspace_rank.monotone (hle e)⟩
  rwa [le_antisymm (le_of_tendsto' ht fun e ↦ RankedSubspaceSystem.strictMono_subspace_rank.monotone (hle e)) (RankedSubspaceSystem.strictMono_subspace_rank.monotone (iSup_le hb))] at ht

end SubspaceReduction

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem red_total_valuation_eq (Z : SubspaceReduction B ι R) : R.totalValuation = M.totalValuation := by
  have h := Z.reduction_preserves_rank (⊤ : M.Sub Unit)
  rw [Z.red_top_eq_top] at h
  simpa

theorem red_top_fin_eq (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt ↦ ?_
  have h := RankedSubspaceSystem.strictMono_subspace_rank hlt
  rw [Z.reduction_preserves_rank, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, red_total_valuation_eq Z] at h
  simp_all

theorem red_bot_fin_eq (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt ↦ ?_).symm
  have h := RankedSubspaceSystem.strictMono_subspace_rank hlt
  rw [Z.reduction_preserves_rank, RankedSubspaceSystem.subspace_rank_bot, RankedSubspaceSystem.subspace_rank_bot] at h
  simp_all

theorem scalar_extension_order_nonneg {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x q : 0 ≤ Z.scalarExtensionOrderHom 𝔟 x q := by
  have h1 := RankedSubspaceSystem.strictMono_subspace_rank.monotone (Z.reduced_jet_le_generated_jet h x q)
  rw [(Z.reduceGradedDivisor 𝔟).rank_jet_fiber (by rw [projective_chart_det_eq_one]
                                                   simp) q, (Z.reduce_divisor_rank_degree_le h).2.1] at h1
  unfold scalarExtensionOrderHom
  linarith

theorem scalar_extension_order_monotone {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) x : Monotone fun q ↦ Z.scalarExtensionOrderHom 𝔟 x q := by
  have reduced_jet_succ_map_trunc x (q : ℕ) : (Z.reducedJetSubspace 𝔟 x (q + 1)).map (trunc (primeFieldAlgClosure P) q (q + 1)) = Z.reducedJetSubspace 𝔟 x q := by
    have hSuccessiveOrder : ∀ e, trunc (primeFieldAlgClosure P) q (q + 1) * trunc (primeFieldAlgClosure P) (q + 1) e = trunc (primeFieldAlgClosure P) q e := by
      intro e
      ext i j
      simp [Matrix.mul_apply, trunc]
      · rw [Finset.sum_eq_single ⟨i, (by omega)⟩]
        · simp
        · grind
        simp
    unfold reducedJetSubspace
    rw [RankedSubspaceSystem.matrix_map_iSup]
    refine iSup_congr fun e ↦ ?_
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul]
    unfold jetExtractionMatrix
    rw [← Matrix.mul_assoc, hSuccessiveOrder]
  have hg : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]
                                                    simp
  refine monotone_nat_of_le_succ fun q ↦ ?_
  have hsplit := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (trunc (primeFieldAlgClosure P) q (q + 1)) (Z.reducedJetSubspace 𝔟 x (q + 1))
  rw [reduced_jet_succ_map_trunc] at hsplit
  have shift_scale_tendsto_atTop := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (trunc (primeFieldAlgClosure P) q (q + 1)) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) (q + 1))
  rw [(Z.reduceGradedDivisor 𝔟).trunc_map_jet_fiber_eq hg (Nat.le_succ q), (Z.reduceGradedDivisor 𝔟).rank_jet_fiber hg, (Z.reduceGradedDivisor 𝔟).rank_jet_fiber hg,
    (Z.reduce_divisor_rank_degree_le h).2.1] at shift_scale_tendsto_atTop
  have hk := RankedSubspaceSystem.strictMono_subspace_rank.monotone
    (inf_le_inf_right (SubspaceSystem.Sub.pullbackTensorValuation (trunc (primeFieldAlgClosure P) q (q + 1)) ⊥) (Z.reduced_jet_le_generated_jet h x (q + 1)))
  unfold scalarExtensionOrderHom
  grind

theorem scalar_extension_order_const_bot (x : OnePoint (primeFieldAlgClosure P)) (q : ℕ) : Z.scalarExtensionOrderHom (SaturatedGradedFamily.const (⊥ : M.Sub Unit)) x q = 0 := by
  have shift_scale_tendsto_atTop : Z.reducedJetSubspace (SaturatedGradedFamily.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e ↦ by simp [reducedGradedSteps, SaturatedGradedFamily.const_bot_family_apply, red_bot_fin_eq]
  unfold scalarExtensionOrderHom
  rw [shift_scale_tendsto_atTop, SaturatedGradedFamily.asymptotic_rank_const_family]
  simp [RankedSubspaceSystem.subspace_rank_bot]

end SubspaceReduction

theorem integrable_apply_step_of_finite_range {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (c : FiniteGradedFamilyFiltration M) (f : SaturatedGradedFamily M → ℝ) (htop : f (SaturatedGradedFamily.const ⊤) = 0)
    (hbot : f (SaturatedGradedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a ↦ f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hDivisorLeConstTop : ∀ 𝔟 : SaturatedGradedFamily M, 𝔟 ≤ SaturatedGradedFamily.const ⊤ := fun 𝔟 ↦
    SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ by rw [SaturatedGradedFamily.const_top_family_apply]
                                                              simp
  have hVanishing : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have :=
        le_antisymm (hDivisorLeConstTop _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      simp_all
    · have :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) ((fun 𝔟 ↦
    SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ by rw [SaturatedGradedFamily.const_bot_family_apply]
                                                              simp) _)
      simp_all
  have hmeas : Measurable fun a ↦ f (c.step a) := by
    intro s _
    have hpre : (fun a ↦ f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      aesop
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ ↦ ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz ↦ ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 ↦ |f 𝔟|).bddAbove)
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ ↦ C) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · aesop
  simp_all

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

/-- The stepwise scalar extension order of a divisor filtration is integrable at each residue point and truncation depth. -/
theorem integrable_scalar_extension_order (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) (q : ℕ) :
    MeasureTheory.Integrable fun a ↦ Z.scalarExtensionOrderHom (c.step a) x q :=by
  have scalar_extension_order_const_top : Z.scalarExtensionOrderHom (SaturatedGradedFamily.const (⊤ : M.Sub Unit)) x q = 0 := by
    have hu := isUnit_iff_ne_zero.2
      (homogeneous_substitution_det_ne_zero (by rw [projective_chart_det_eq_one]
                                                simp : (projectiveChartMatrix x).det ≠ 0) q)
    have hF : Z.reducedGradedSteps (SaturatedGradedFamily.const (⊤ : M.Sub Unit)) q = ⊤ := by
      simp [reducedGradedSteps, SaturatedGradedFamily.const_top_family_apply, red_top_fin_eq]
    have scalarExtensionGaloisAction : trunc (primeFieldAlgClosure P) q q = 1 := by
      ext i j
      simp [trunc, Matrix.one_apply, Fin.ext_iff]
    have shift_scale_tendsto_atTop : Z.reducedJetSubspace (SaturatedGradedFamily.const (⊤ : M.Sub Unit)) x q = ⊤ := by
      refine top_unique (le_iSup_of_le q ?_)
      rw [hF]
      unfold jetExtractionMatrix
      rw [← SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_eq_pullback_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
        SubspaceSystem.Sub.subspace_pullback_top, scalarExtensionGaloisAction, SubspaceSystem.Sub.subspace_map_one]
    unfold scalarExtensionOrderHom
    rw [shift_scale_tendsto_atTop, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, SaturatedGradedFamily.asymptotic_rank_const_family, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, red_total_valuation_eq Z]
    simp
  exact 
  integrable_apply_step_of_finite_range c (fun 𝔟 ↦ Z.scalarExtensionOrderHom 𝔟 x q) (scalar_extension_order_const_top) (Z.scalar_extension_order_const_bot x q)

theorem integrated_reduction_order_nonneg (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) q : 0 ≤ Z.integratedReductionOrder c x q :=
  MeasureTheory.integral_nonneg fun a ↦ Z.scalar_extension_order_nonneg (c.deg a) x q

theorem integrated_reduction_order_monotone (c : FiniteGradedFamilyFiltration M) (x : OnePoint (primeFieldAlgClosure P)) : Monotone fun q ↦ Z.integratedReductionOrder c x q := fun _ _ hModulusRatioLeDefect ↦
  MeasureTheory.integral_mono (Z.integrable_scalar_extension_order c x _) (Z.integrable_scalar_extension_order c x _)
    fun a ↦ Z.scalar_extension_order_monotone (c.deg a) x hModulusRatioLeDefect

end SubspaceReduction

/-- Distinct projective points give first rows whose two by two determinant is nonzero. -/
theorem pairwise_projective_first_row_det {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w ↦
    projectiveChartMatrix (V.equivFin.symm v).1 0 0 * projectiveChartMatrix (V.equivFin.symm w).1 0 1 ≠
      projectiveChartMatrix (V.equivFin.symm v).1 0 1 * projectiveChartMatrix (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have hSideCondition := fun h ↦
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at hSideCondition ⊢
  generalize (V.equivFin.symm w).1 = t at hSideCondition ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [projectiveChartMatrix, eq_comm]

/-- A real function of the divisor steps is integrable when it vanishes on the constant top and bottom divisors. -/
theorem integrable_divisor_step_of_vanish {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (c : FiniteGradedFamilyFiltration M) (f : SaturatedGradedFamily M → ℝ)
    (htop : f (SaturatedGradedFamily.const ⊤) = 0) (hbot : f (SaturatedGradedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a ↦ f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hDivisorLeConstTop : ∀ 𝔟 : SaturatedGradedFamily M, 𝔟 ≤ SaturatedGradedFamily.const ⊤ := fun 𝔟 ↦
    SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ by rw [SaturatedGradedFamily.const_top_family_apply]
                                                              simp
  have hVanishing : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have :=
        le_antisymm (hDivisorLeConstTop _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      simp_all
    · have :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) ((fun 𝔟 ↦
    SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun e ↦ by rw [SaturatedGradedFamily.const_bot_family_apply]
                                                              simp) _)
      simp_all
  have hmeas : Measurable fun a ↦ f (c.step a) := by
    intro s _
    have hpre : (fun a ↦ f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      aesop
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ ↦ ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz ↦ ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 ↦ |f 𝔟|).bddAbove)
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ ↦ C) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a ↦ ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · aesop
  simp_all

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem cube_weight_sum_le_presentation {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) V q :
    (Z.reduceGradedDivisor 𝔟).degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q ≤ 𝔟.degreeDefect := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.reduce_divisor_rank_degree_le h
  have hMatrixDetNeZero : ∀ s : OnePoint (primeFieldAlgClosure P), (projectiveChartMatrix s).det ≠ 0 := fun s ↦ by
    rw [projective_chart_det_eq_one]
    simp
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.reduceGradedDivisor 𝔟).tendsto_simultaneous_jet_rank (fun i ↦ projectiveChartMatrix (V.equivFin.symm i).1)
    (fun _ ↦ hMatrixDetNeZero _) (pairwise_projective_first_row_det V) (fun _ ↦ q)
    (fun i ↦ Z.reducedJetSubspace 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix (V.equivFin.symm i).1) q ⊓
      Z.reducedJetSubspace 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.endomorphismRank - ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.scalarExtensionOrderHom 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x ↦ Z.scalarExtensionOrderHom 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x ↦ Z.scalarExtensionOrderHom 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inf_eq_right.2 (Z.reduced_jet_le_generated_jet h _ q), scalarExtensionOrderHom]
    ring
  have hle : ∀ e : ℕ, RankedSubspaceSystem.subspaceRank (M := M) (𝔟.b (e + Q)) ≤ RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.reducedJetSubspace 𝔟 (V.equivFin.symm i).1 q).pullbackTensorValuation
        (jetExtractionMatrix (projectiveChartMatrix (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.reduction_preserves_rank _).symm.le.trans (RankedSubspaceSystem.strictMono_subspace_rank.monotone (le_inf (hsub (e + Q)) (le_iInf fun i ↦ ?_)))
    rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback]
    exact le_iSup (fun m ↦ (Z.reducedGradedSteps 𝔟 m).map (jetExtractionMatrix (projectiveChartMatrix (V.equivFin.symm i).1) q m)) (e + Q)
  have hY : Filter.Tendsto (fun e : ℕ ↦ e * 𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).b e)) Filter.atTop
      (nhds (Z.reduceGradedDivisor 𝔟).degreeDefect) := by
    have := hfd.tendsto_defect_sequence
    simp_all
  have hlim := le_of_tendsto_of_tendsto' (hY.sub (h.tendsto_defect_sequence.comp (Filter.tendsto_add_atTop_nat Q))) (hK.sub_const ((Q : ℝ) * 𝔟.endomorphismRank)) fun e ↦ by
    have := hle e
    simp 
    push_cast
    linarith
  linarith

theorem HasAggregateStatusCap (c : FiniteGradedFamilyFiltration M) (V : Finset (OnePoint (primeFieldAlgClosure P))) (q : ℕ) :
    (Z.reduceDivisorFiltration c).degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q ≤ c.degreeDefect := by
  have hReductionComparison : MeasureTheory.Integrable fun a ↦ (Z.reduceGradedDivisor (c.step a)).degreeDefect :=
    integrable_divisor_step_of_vanish (Z.reduceDivisorFiltration c) SaturatedGradedFamily.degreeDefect (SaturatedGradedFamily.const_family_bounded_zero_defect _).2 (SaturatedGradedFamily.const_family_bounded_zero_defect _).2
  have hs :=
    MeasureTheory.integrable_finsetSum V fun x _ ↦ Z.integrable_scalar_extension_order c x q
  unfold FiniteGradedFamilyFiltration.degreeDefect integratedReductionOrder
  change (∫ a, (Z.reduceGradedDivisor (c.step a)).degreeDefect) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ ↦ Z.integrable_scalar_extension_order c x q,
    ← MeasureTheory.integral_add hReductionComparison hs]
  exact MeasureTheory.integral_mono (hReductionComparison.add hs) (integrable_divisor_step_of_vanish c SaturatedGradedFamily.degreeDefect (SaturatedGradedFamily.const_family_bounded_zero_defect _).2 (SaturatedGradedFamily.const_family_bounded_zero_defect _).2) fun a ↦ Z.cube_weight_sum_le_presentation (c.deg a) V q

end SubspaceReduction

open Shukta

/-- For a determinant one matrix, the jet matrix after scalar mapping is the mapped truncation times the symmetric power of the adjugate. -/
theorem map_jet_eq_map_trunc_mul_adjugate {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) q e :
    PolynomialFiltrations.jetExtractionMatrix (g.map φ) q e = (PolynomialFiltrations.trunc O q e * PolynomialFiltrations.homogeneousSubstitutionMatrix g.adjugate e).map φ := by
  have hinv : (PolynomialFiltrations.homogeneousSubstitutionMatrix (g.map φ) e)⁻¹ = (PolynomialFiltrations.homogeneousSubstitutionMatrix g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← PolynomialFiltrations.homogeneous_substitution_matrix_map, ← Matrix.map_mul, ← PolynomialFiltrations.homogeneous_substitution_matrix_mul, Matrix.adjugate_mul, hg, one_smul,
      PolynomialFiltrations.homogeneous_substitution_matrix_one, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold PolynomialFiltrations.jetExtractionMatrix
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [trunc]

theorem to_field_jet_of_det_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    PolynomialFiltrations.jetExtractionMatrix (toF (𝔽 := 𝔽) g) q e = toF (PolynomialFiltrations.trunc O q e * PolynomialFiltrations.homogeneousSubstitutionMatrix g.adjugate e) := map_jet_eq_map_trunc_mul_adjugate (algebraMap O 𝔽) hg q e

theorem map_integral_shear_eq_affine_chart {O K : Type} [CommRing O] [Field K] (φ : O →+* K) u :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = PolynomialFiltrations.projectiveChartMatrix ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PolynomialFiltrations.projectiveChartMatrix, OnePoint.elim_some]

theorem infty_chart_eq_integral_rotation {K : Type} [Field K] :
    PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PolynomialFiltrations.projectiveChartMatrix, OnePoint.elim_infty]

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- The rank of an intersection with a pullback equals the original rank minus the image rank plus the rank of the image intersection. -/
theorem rank_inf_pullback_eq {K : Type} [CommRing K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    t (A : M.Sub ι) (L : M.Sub κ) :
    RankedSubspaceSystem.subspaceRank (A ⊓ L.pullbackTensorValuation t) = RankedSubspaceSystem.subspaceRank A - RankedSubspaceSystem.subspaceRank (A.map t) + RankedSubspaceSystem.subspaceRank (A.map t ⊓ L) := by
  have h1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel t (A ⊓ L.pullbackTensorValuation t)
  have h2 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel t A
  rw [SubspaceSystem.Sub.subspace_inf_pullback_map] at h1
  have h3 : A ⊓ L.pullbackTensorValuation t ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ = A ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ := by
    aesop
  grind

theorem graded_jet_image_le_jet_sup {K : Type} [Field K] {M} (𝔟 : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) q e : (𝔟.b e).map (jetExtractionMatrix g q e) ≤ 𝔟.jetFiber g q := by
  have hF := isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)
  have h1 := Matrix.nonsing_inv_mul _ hF
  have h2 := Matrix.mul_nonsing_inv _ hF
  unfold jetExtractionMatrix
  rw [← SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_eq_pullback_inverse h1 h2]
  exact le_iSup (fun e ↦ ((𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix g e)).map (trunc K q e)) e

theorem to_field_det_of_det_one {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  aesop

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

theorem red_inf_pullback_le {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) A
    L : Z.red (A ⊓ L.pullbackTensorValuation (toF t)) ≤ Z.red A ⊓ (Z.red L).pullbackTensorValuation (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((SubspaceSystem.Sub.galoisConnection_subspace_map_pullback _).le_iff_le.1 ?_)
  refine (Z.reduction_map_le_and_defect_le t _).trans (Z.red.mono ?_)
  exact (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans ((SubspaceSystem.Sub.galoisConnection_subspace_map_pullback _).l_u_le L)

/-- Reduction bounds the truncated divisor pairing by the reduced pairing plus the truncated reduction order. -/
theorem truncated_divisor_pairing_le_red {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (primeFieldAlgClosure P)} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n} (hz : IsBoundedIntegralFiltration z n) {q}
    (hq : 2 * n ≤ q) :
    𝔟.finiteJetPairing (toF g) z n ≤ (Z.reduceGradedDivisor 𝔟).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n + Z.scalarExtensionOrderHom 𝔟 x q := by
  have hJointDependenceSupport := to_field_det_of_det_one (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.reduce_divisor_rank_degree_le h
  have hL := (Z.reduce_filtration_level_component z n).symm
  have key : ∀ e, RankedSubspaceSystem.subspaceRank (𝔟.jetFiber (toF g) (2 * n) ⊓ integralStepWindow z n) ≤
      RankedSubspaceSystem.subspaceRank (𝔟.jetFiber (toF g) (2 * n)) +
        RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) (2 * n) ⊓ integralStepWindow (Z.reduceFiltration z) n) -
        RankedSubspaceSystem.subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * homogeneousSubstitutionMatrix g.adjugate e with ht
    have hSupApproximation : jetExtractionMatrix (projectiveChartMatrix x) (2 * n) e = t.map ι := by
      rw [← hgx]
      exact map_jet_eq_map_trunc_mul_adjugate ι hg (2 * n) e
    have e1 := rank_inf_pullback_eq (toF (𝔽 := 𝔽) t) (𝔟.b e) (integralStepWindow z n)
    have e2 : RankedSubspaceSystem.subspaceRank (𝔟.b e ⊓ (integralStepWindow z n).pullbackTensorValuation (toF t)) ≤
        RankedSubspaceSystem.subspaceRank (M := R) (Z.red (𝔟.b e) ⊓ (integralStepWindow (Z.reduceFiltration z) n).pullbackTensorValuation (t.map ι)) := by
      rw [← Z.reduction_preserves_rank (𝔟.b e ⊓ (integralStepWindow z n).pullbackTensorValuation (toF t)), ← hL]
      exact RankedSubspaceSystem.subspace_rank_mono (Z.red_inf_pullback_le t _ _)
    have hFirstDerivedBound := rank_inf_pullback_eq (t.map ι) (Z.red (𝔟.b e)) (integralStepWindow (Z.reduceFiltration z) n)
    have hSecondDerivedBound : RankedSubspaceSystem.subspaceRank (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ integralStepWindow (Z.reduceFiltration z) n) ≤
        RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) (2 * n) ⊓ integralStepWindow (Z.reduceFiltration z) n) :=
      RankedSubspaceSystem.subspace_rank_mono (inf_le_inf_right _ (by
      rw [← hSupApproximation]
      exact (le_iSup (fun e ↦ (Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix x) (2 * n) e)) e).trans
        (Z.reduced_jet_le_generated_jet h x (2 * n))))
    have hOutputRelation := Z.reduction_preserves_rank (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.jetFiber (toF g) (2 * n) := by
      rw [← (to_field_jet_of_det_one hg (2 * n) e)]
      exact graded_jet_image_le_jet_sup 𝔟 hJointDependenceSupport (2 * n) e
    have hm := RankedSubspaceSystem.subspace_rank_modular ((𝔟.b e).map (toF t)) (𝔟.jetFiber (toF g) (2 * n) ⊓ integralStepWindow z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.jetFiber (toF g) (2 * n) ⊓ integralStepWindow z n) =
        (𝔟.b e).map (toF t) ⊓ integralStepWindow z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have hPositiveMargin : RankedSubspaceSystem.subspaceRank ((𝔟.b e).map (toF t) ⊔ (𝔟.jetFiber (toF g) (2 * n) ⊓ integralStepWindow z n)) ≤
        RankedSubspaceSystem.subspaceRank (𝔟.jetFiber (toF g) (2 * n)) := RankedSubspaceSystem.subspace_rank_mono (sup_le hX inf_le_left)
    show _ ≤ _ - RankedSubspaceSystem.subspaceRank (M := R) ((Z.red (𝔟.b e)).map (jetExtractionMatrix (projectiveChartMatrix x) (2 * n) e))
    grind
  have shift_scale_tendsto_atTop := ge_of_tendsto' ((Z.tendsto_rank_reduced_jet_images 𝔟 x (2 * n)).const_sub
    (RankedSubspaceSystem.subspaceRank (𝔟.jetFiber (toF g) (2 * n)) +
      RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).jetFiber (projectiveChartMatrix x) (2 * n) ⊓ integralStepWindow (Z.reduceFiltration z) n))) key
  have hJetRankAtDoubleDepth := SaturatedGradedFamily.rank_jet_fiber 𝔟 hJointDependenceSupport (2 * n)
  have hom := Z.scalar_extension_order_monotone h x hq
  unfold SaturatedGradedFamily.finiteJetPairing
  unfold scalarExtensionOrderHom at hom
  rw [hrk]
  unfold scalarExtensionOrderHom
  linarith

/-- Reduction bounds the truncated divisor filtration pairing by its residue field counterpart plus the integrated reduction order. -/
theorem truncated_filtration_pairing_le_red c {g} (hg : g.det = 1)
    {x} (hgx : g.map ι = projectiveChartMatrix x) {z : M.F} {n} (hz : IsBoundedIntegralFiltration z n) {q}
    (hq : 2 * n ≤ q) :
    c.finiteJetPairing (toF g) z n ≤ (Z.reduceDivisorFiltration c).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n + Z.integratedReductionOrder c x q := by
  have hJointDependenceSupport := to_field_det_of_det_one (𝔽 := 𝔽) hg
  have hdx : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]
                                                     simp
  have hz' := Z.reduce_preserves_finite_level hz
  have hF :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (fun 𝔟 ↦ 𝔟.finiteJetPairing (toF g) z n)
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hJointDependenceSupport hz, FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hJointDependenceSupport hz, ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hG :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline (Z.reduceDivisorFiltration c) (fun 𝔟 ↦ 𝔟.finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n)
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hdx hz', FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hdx hz', ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hO := Z.integrable_scalar_extension_order c x q
  have hm := (Z.reduceFiltration_mean_eq z).1
  calc c.finiteJetPairing (toF g) z n = ∫ a, ((c.step a).finiteJetPairing (toF g) z n - if a < 0 then z.slopeMoment else 0) := rfl
    _ ≤ ∫ a, ((((Z.reduceDivisorFiltration c).step a).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n -
          if a < 0 then (Z.reduceFiltration z).slopeMoment else 0) + Z.scalarExtensionOrderHom (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) (by
    intro a
    have hs := Z.truncated_divisor_pairing_le_red (c.deg a) hg hgx hz hq
    have hst : (Z.reduceDivisorFiltration c).step a = Z.reduceGradedDivisor (c.step a) := rfl
    grind)
    _ = (Z.reduceDivisorFiltration c).finiteJetPairing (projectiveChartMatrix x) (Z.reduceFiltration z) n + Z.integratedReductionOrder c x q := by
        rw [MeasureTheory.integral_add hG hO]
        rfl

end SubspaceReduction

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

/-- The infinity pairing minus degree plus the summed finite reduction orders is bounded above by every nonzero reduced divisor evaluation pairing. -/
theorem infty_divisor_pairing_sub_deg_le {𝔟} (h : 𝔟.HasBoundedDegreeDefect) {y : M.F} {n} (hy : IsBoundedIntegralFiltration y n) V
    (hV : OnePoint.infty ∉ V) q {p} (hp : p ≠ 0) :
    𝔟.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - 𝔟.degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q ≤
      conePairing (ValuedFiltration.unitStep ((Z.reduceGradedDivisor 𝔟).evaluationFiber p)) (Z.reduceFiltration y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.reduce_divisor_rank_degree_le h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with hProfileDef
  have hgx : g.map ι = projectiveChartMatrix OnePoint.infty := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hProfileDef, projectiveChartMatrix]
  have hJointlyIndepLAndW : toF g = projectiveChartMatrix (OnePoint.infty : OnePoint 𝔽) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hProfileDef, projectiveChartMatrix, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.truncated_divisor_pairing_le_red h (by simp_all) hgx hy (q := q') (le_max_right _ _)
  rw [hJointlyIndepLAndW] at hG
  classical
  have hB := Z.cube_weight_sum_le_presentation h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q ≤ ∑ x ∈ V, Z.scalarExtensionOrderHom 𝔟 x q' :=
    Finset.sum_le_sum fun x _ ↦ Z.scalar_extension_order_monotone h x (le_max_left _ _)
  let D : DivisorFiltrationData R 1 :=
    { g := fun _ ↦ projectiveChartMatrix OnePoint.infty
      det := fun _ ↦ (by
    rw [projective_chart_det_eq_one]
    simp)
      pairwise_distinct_directions := fun v w hvw ↦ absurd (Subsingleton.elim v w) hvw
      z := fun _ ↦ Z.reduceFiltration y
      R := fun _ ↦ n
      int := fun _ ↦ Z.reduce_preserves_finite_level hy }
  have hD := D.bundle_pairing_le_const_fiber_pairing hfd hp
  rw [generated_fiber_one_eq_input D p hp] at hD
  have hWitnessQuantitativeBound : D.familyDivisorDegree (Z.reduceGradedDivisor 𝔟) =
      (Z.reduceGradedDivisor 𝔟).finiteJetPairing (projectiveChartMatrix OnePoint.infty) (Z.reduceFiltration y) n - (Z.reduceGradedDivisor 𝔟).degreeDefect := by
    simp [DivisorFiltrationData.familyDivisorDegree, D]
  linarith

/-- The infinity filtration pairing minus degree plus the summed finite reduction orders is bounded above by the reduced evaluation pairing. -/
theorem infty_filtration_pairing_sub_deg_le c {y : M.F} {n} (hy : IsBoundedIntegralFiltration y n) V
    (hV : OnePoint.infty ∉ V) q {p} (hp : p ≠ 0) :
    c.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - c.degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q ≤ conePairing (Z.reduceFiltration y) (Z.reducedDivisorEval c p) := by
  have hg : (projectiveChartMatrix (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [projective_chart_det_eq_one]; simp
  have hF :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (fun 𝔟 ↦ 𝔟.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n)
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hy, FiltrationDegreeTheory.pairing_unit_step_bot_eq_zero])
      (by rw [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hy, ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hD := FractionalDegreeApproximation.integrable_finite_filtration_degree c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a ↦ Z.scalarExtensionOrderHom (c.step a) x q :=
    fun x _ ↦ Z.integrable_scalar_extension_order c x q
  obtain ⟨hG, hip⟩ := PolynomialBundleEstimates.pairing_eq_integral_centered_step (Z.reducedDivisorEval c p) (Z.reduceFiltration y)
  have hm := (Z.reduceFiltration_mean_eq y).1
  have hPrimaryStepRepresentation : ∀ a, (Z.reducedDivisorEval c p).step a = (Z.reduceGradedDivisor (c.step a)).evaluationFiber p := by aesop
  have hPointwiseRewrite : ∀ a, ((c.step a).finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - if a < 0 then y.slopeMoment else 0) -
      (c.step a).degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom (c.step a) x q ≤
      conePairing (ValuedFiltration.unitStep ((Z.reducedDivisorEval c p).step a)) (Z.reduceFiltration y) - if a < 0 then (Z.reduceFiltration y).slopeMoment else 0 := by
    intro a
    have h := Z.infty_divisor_pairing_sub_deg_le (c.deg a) hy V hV q hp
    rw [hPrimaryStepRepresentation a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.scalarExtensionOrderHom (c.step a) x q = ∑ x ∈ V, Z.integratedReductionOrder c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [cone_pairing_comm]
  calc c.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - c.degreeDefect + ∑ x ∈ V, Z.integratedReductionOrder c x q
      = ∫ a, (((c.step a).finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - if a < 0 then y.slopeMoment else 0) -
          (c.step a).degreeDefect + ∑ x ∈ V, Z.scalarExtensionOrderHom (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        aesop
    _ ≤ ∫ a, (conePairing (ValuedFiltration.unitStep ((Z.reducedDivisorEval c p).step a)) (Z.reduceFiltration y) - if a < 0 then (Z.reduceFiltration y).slopeMoment else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG hPointwiseRewrite
    _ = conePairing (Z.reducedDivisorEval c p) (Z.reduceFiltration y) := hip.symm

/-- The truncated filtration pairing is bounded by the reduced evaluation pairing at the matching chart plus its integrated reduction order. -/
theorem truncated_pairing_le_reduced_eval c {g} (hg : g.det = 1)
    {x} (hgx : g.map ι = projectiveChartMatrix x) {y : M.F} {n} (hy : IsBoundedIntegralFiltration y n) {q}
    (hq : 2 * n ≤ q) :
    c.finiteJetPairing (toF g) y n ≤ conePairing (Z.reduceFiltration y) (Z.reducedDivisorEval c (firstRowKernelVector (projectiveChartMatrix x))) + Z.integratedReductionOrder c x q := by
  have hG := Z.truncated_filtration_pairing_le_red c hg hgx hy hq
  have hd : (projectiveChartMatrix x).det ≠ 0 := by rw [projective_chart_det_eq_one]
                                                    simp
  rw [← FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff hd (Z.reduceDivisorFiltration c) (Z.reduce_preserves_finite_level hy)] at hG
  have hf := FiniteGradedFamilyFiltration.slope_pairing_le_fiber_pairing hd (Z.reduceDivisorFiltration c) (Z.reduceFiltration y)
  have he : Z.reducedDivisorEval c (firstRowKernelVector (projectiveChartMatrix x)) = (Z.reduceDivisorFiltration c).evaluationFiber (firstRowKernelVector (projectiveChartMatrix x)) := rfl
  grind

theorem reduced_eval_distribution_eq (c : FiniteGradedFamilyFiltration M) {p} (hp : p ≠ 0) {p'} (hp' : p' ≠ 0) :
    (Z.reducedDivisorEval c p).slopeMeasure = (c.evaluationFiber p').slopeMeasure := by
  refine ValuedFiltration.law_eq_of_tendsto_step_rank_eq (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a ↦ ?_
  show val (((Z.reduceDivisorFiltration c).evaluation_fiber_steps_is_filtration p).actOnFiltration2.step a) = val ((c.evaluation_fiber_steps_is_filtration p').actOnFiltration2.step a)
  rw [IsValuedFiltration.filtration_action_step2, IsValuedFiltration.filtration_action_step2, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp']
  exact (Z.reduce_divisor_rank_degree_le (c.deg a)).2.1

end SubspaceReduction

theorem lipschitz_cone_pairing_right {L : Type} [NormalizedCompleteValuedLattice L] (x : ValuedFiltration L) :
    LipschitzWith (Real.toNNReal (radialNorm x)) fun y : ValuedFiltration L ↦ conePairing x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (radial_norm_nonneg x)]
  exact abs_pairing_sub_le_norm_mul_dist x y y'

theorem projective_real_coordinates_ne_zero {K : Type} [Field K] (s : OnePoint K) : toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [toRealCoordinates]
  | coe a => simp [toRealCoordinates]

/-- A filtration with finite step range is top below some threshold and bottom above another. -/
theorem exists_step_tails_of_finite_range {L : Type} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := by simp
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a ↦
    Finset.single_le_sum (f := fun U ↦ |f U|) (fun _ _ ↦ abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a ↦ ?_
    calc y.step a = y.step (f (y.step a)) := by simp_all
      _ ≤ y.step b := y.anti (by grind)
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a ↦ ?_
    calc y.step b ≤ y.step (f (y.step a)) := y.anti (by grind)
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem divisor_filtration_eval_step {K : Type} [Field K] {N} (c : FiniteGradedFamilyFiltration N) (p : K × K) a :
    (c.evaluationFiber p).step a = (c.step a).evaluationFiber p := rfl

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem rank_inf_const_le_reduced_eval {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) U {p} (hp : p ≠ 0) :
    (𝔟.meet_closed (SaturatedGradedFamily.const U)).endomorphismRank ≤ RankedSubspaceSystem.subspaceRank (M := R) ((Z.reduceGradedDivisor 𝔟).evaluationFiber p ⊓ Z.red U) := by
  obtain ⟨-, hrk, -, -⟩ := Z.reduce_divisor_rank_degree_le (h.meet_closed (SaturatedGradedFamily.const_family_bounded_zero_defect U).1)
  rw [← hrk, ← SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp]
  apply RankedSubspaceSystem.subspace_rank_mono
  exact le_inf (SaturatedGradedFamily.evaluation_fiber_mono (Z.reduce_graded_divisor_mono (SaturatedGradedFamily.bundle_inf_le_left _ _)) p) ((SaturatedGradedFamily.evaluation_fiber_mono (by
    rw [← Z.reduce_graded_divisor_const]
    exact Z.reduce_graded_divisor_mono (SaturatedGradedFamily.bundle_inf_le_right _ _)) p).trans (SaturatedGradedFamily.evaluation_fiber_const _ p).le)

/-- The reduced divisor evaluation controls the pairing with a test filtration whose steps satisfy the stated rank comparisons. -/
theorem divisor_step_pairing_le_reduced_eval {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {q} (hq : q ≠ 0) {p}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (hCoefficientCondition : ∀ U ∈ Set.range y.step, RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber q ⊓ U) ≤ (𝔟.meet_closed (SaturatedGradedFamily.const U)).endomorphismRank + ε) :
    conePairing (ValuedFiltration.unitStep (𝔟.evaluationFiber q)) y ≤
      conePairing (ValuedFiltration.unitStep ((Z.reduceGradedDivisor 𝔟).evaluationFiber p)) (Z.reduceFiltration y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.reduce_divisor_rank_degree_le h
  have rayClassCharacterData : val (𝔟.evaluationFiber q) = val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p) := by
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hq, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp, hrk]
  have hf := ValuedFiltration.FiltrationPairingTheory.integrable_centered_val_inf_step (𝔟.evaluationFiber q) y
  have hg := ValuedFiltration.FiltrationPairingTheory.integrable_centered_val_inf_step ((Z.reduceGradedDivisor 𝔟).evaluationFiber p) (Z.reduceFiltration y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ ↦ ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hPointwiseRewrite : ∀ b, (val (𝔟.evaluationFiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.evaluationFiber q) else 0) ≤
      (val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p ⊓ (Z.reduceFiltration y).step b) - if b ≤ 0 then val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ ↦ ε) b := by
    intro b
    rw [Z.reduceFiltration_step_eq, rayClassCharacterData]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := by simp_all
      rw [hb₀ b hlo, Z.red_top_eq_top, inf_top_eq, inf_top_eq, rayClassCharacterData, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · rw [hb₁ b hhi, Z.red_bot_eq_bot, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem (by simp_all)]
        simp [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.subspace_rank_bot]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := hCoefficientCondition (y.step b) ⟨b, rfl⟩
        have h2 := Z.rank_inf_const_le_reduced_eval h (y.step b) hp
        simp [RankedSubspaceSystem.lattice_val_eq_subspace_rank]
        linarith
  rw [ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf, ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf]
  calc ∫ b, (val (𝔟.evaluationFiber q ⊓ y.step b) - if b ≤ 0 then val (𝔟.evaluationFiber q) else 0)
      ≤ ∫ b, ((val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p ⊓ (Z.reduceFiltration y).step b) -
          if b ≤ 0 then val ((Z.reduceGradedDivisor 𝔟).evaluationFiber p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ ↦ ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) hPointwiseRewrite
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        rfl

/-- For finite step range, the sum of node pairings is bounded by the reduced divisor evaluation paired with the reduced test filtration. -/
theorem sum_pairing_le_red_eval_of_finite {k : ℕ} (D : DivisorFiltrationData M k) {p : primeFieldAlgClosure P × primeFieldAlgClosure P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := exists_step_tails_of_finite_range hy
  obtain ⟨a₀, ha₀⟩ := D.divisorFiltration.low
  obtain ⟨a₁, ha₁⟩ := D.divisorFiltration.high
  have htop : ∀ a ≤ a₀, D.divisorFiltration.step a = SaturatedGradedFamily.const ⊤ := fun a ha ↦
    le_antisymm (SaturatedGradedFamily.bundle_le_const_top _) (ha₀ ▸ D.divisorFiltration.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.divisorFiltration.step a = SaturatedGradedFamily.const ⊥ := fun a ha ↦
    le_antisymm (ha₁ ▸ D.divisorFiltration.anti ha) (SaturatedGradedFamily.const_bot_le_bundle _)
  set PrimeFieldClosure := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set intervalVolume := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε := δ / (intervalVolume * PrimeFieldClosure + 1)
  have hEventuallyLocal : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.divisorFiltration.step, ∀ U ∈ Set.range y.step,
      RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber (toRealCoordinates s) ⊓ U) ≤ (𝔟.meet_closed (SaturatedGradedFamily.const U)).endomorphismRank + ε := by
    rw [Filter.eventually_all_finite D.divisorFiltration.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedGradedFamily.tendsto_subspace_inf (D.divisorFiltration.deg a) (SaturatedGradedFamily.const_family_bounded_zero_defect U).1
    simp only [SaturatedGradedFamily.evaluation_fiber_const] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ (div_pos hδ (by positivity))))
  obtain ⟨s, hs⟩ := hEventuallyLocal.exists
  have hps := projective_real_coordinates_ne_zero s
  have hIntegratedFormula := (Z.reduceFiltration_mean_eq y).1
  have hf := ValuedFiltration.FiltrationPairingTheory.integrable_centered_weighted_tail (D.divisorFiltration.evaluationFiber (toRealCoordinates s)) y
  have hg := ValuedFiltration.FiltrationPairingTheory.integrable_centered_weighted_tail (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ ↦ PrimeFieldClosure * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have hPointwiseRewrite : ∀ a, (conePairing (ValuedFiltration.unitStep ((D.divisorFiltration.evaluationFiber (toRealCoordinates s)).step a)) y - if a ≤ 0 then y.slopeMoment else 0) ≤
      (conePairing (ValuedFiltration.unitStep ((Z.reducedDivisorEval D.divisorFiltration p).step a)) (Z.reduceFiltration y) - if a ≤ 0 then (Z.reduceFiltration y).slopeMoment else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ ↦ PrimeFieldClosure * ε) a := by
    intro a
    have hr : (Z.reducedDivisorEval D.divisorFiltration p).step a = (Z.reduceGradedDivisor (D.divisorFiltration.step a)).evaluationFiber p := rfl
    rw [divisor_filtration_eval_step, hr, hIntegratedFormula]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := by simp_all
      rw [htop a hlo, SaturatedGradedFamily.evaluation_fiber_const, Z.reduce_graded_divisor_const, Z.red_top_eq_top, SaturatedGradedFamily.evaluation_fiber_const, Set.indicator_of_notMem hnot,
        ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_top_eq_moment, ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_top_eq_moment, hIntegratedFormula]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := by simp_all
        rw [hbot a hhi, SaturatedGradedFamily.evaluation_fiber_const, Z.reduce_graded_divisor_const, Z.red_bot_eq_bot, SaturatedGradedFamily.evaluation_fiber_const, Set.indicator_of_notMem hnot,
          ValuedFiltration.unit_step_bot_eq_zero, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left, cone_pairing_zero_left]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.divisor_step_pairing_le_reduced_eval (D.divisorFiltration.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have hNormEstimate : conePairing (D.divisorFiltration.evaluationFiber (toRealCoordinates s)) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) + intervalVolume * (PrimeFieldClosure * ε) := by
    rw [ValuedFiltration.FiltrationPairingTheory.pairing_eq_integral_centered_step, ValuedFiltration.FiltrationPairingTheory.pairing_eq_integral_centered_step (Z.reducedDivisorEval D.divisorFiltration p)]
    calc _ ≤ ∫ a, ((conePairing (ValuedFiltration.unitStep ((Z.reducedDivisorEval D.divisorFiltration p).step a)) (Z.reduceFiltration y) -
            if a ≤ 0 then (Z.reduceFiltration y).slopeMoment else 0) + (Set.Ioo a₀ a₁).indicator (fun _ ↦ PrimeFieldClosure * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) hPointwiseRewrite
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          rfl
  have hScaledPairingBound : intervalVolume * (PrimeFieldClosure * ε) ≤ δ := by
    have : intervalVolume * (PrimeFieldClosure * ε) = δ * (intervalVolume * PrimeFieldClosure / (intervalVolume * PrimeFieldClosure + 1)) := by
      ring
    have : intervalVolume * PrimeFieldClosure / (intervalVolume * PrimeFieldClosure + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, conePairing (D.z v) y ≤ conePairing (D.divisorFiltration.evaluationFiber (toRealCoordinates s)) y := sum_pairing_le_pairing D (toRealCoordinates s) hps y
    _ ≤ _ := by linarith

/-- The sum of node pairings is bounded by the pairing of the reduced divisor evaluation with the reduced test filtration. -/
theorem sum_pairing_le_reduced_divisor_eval {k : ℕ} (D : DivisorFiltrationData M k) {p} (hp : p ≠ 0) y :
    ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) := by
  have hReductionComparison : LipschitzWith 1 Z.reduceFiltration :=
    LipschitzWith.of_dist_le_mul fun y z ↦ by simpa using Z.dist_reduce_filtration_le y z
  have hL : Continuous fun y ↦ ∑ v, conePairing (D.z v) y :=
    continuous_finsetSum _ fun v _ ↦ (lipschitz_cone_pairing_right (D.z v)).continuous
  have hR : Continuous fun y ↦ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y) :=
    (lipschitz_cone_pairing_right _).continuous.comp hReductionComparison.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y)} :=
    fun y hy ↦ Z.sum_pairing_le_red_eval_of_finite D hp hy
  have hPointwiseSquaredBound := (ValuedFiltration.finite_range_valued_filtrations_dense.mono hsub).closure_eq
  have hy : y ∈ {y : M.F | ∑ v, conePairing (D.z v) y ≤ conePairing (Z.reducedDivisorEval D.divisorFiltration p) (Z.reduceFiltration y)} := by
    simp_all
  simpa

end SubspaceReduction

open scoped NNReal
open Shukta MetricCone PolynomialFiltrations

namespace SubspaceReduction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)


/-- The sum of integrated reduction orders is bounded by a scale ratio times any selected order plus the pairing and distance errors. -/
theorem sum_reduction_order_le_ratio_add {k : ℕ} (D : DivisorFiltrationData M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v ↦ ι (u v)) {T₀ oppositeAfterReduction F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.reduceFiltration T₀ ⊞₂ Z.reduceFiltration oppositeAfterReduction = 0) (hF : ∀ v, Z.reduceFiltration F₁ ⊞₂ Z.reduceFiltration (F₂ v) = Z.reduceFiltration T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsBoundedIntegralFiltration y n) (hx : ∀ v, IsBoundedIntegralFiltration (x v) n) {δ}
    (hApproximationIdentity : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r}
    (h₁ : α₁ ≤ D.divisorFiltration.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - D.divisorFiltration.degreeDefect)
    (h₂ : ∀ v, α₂ ≤ D.divisorFiltration.finiteJetPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) oppositeAfterReduction)
    (hr : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ r) v' :
    ∑ v, Z.integratedReductionOrder D.divisorFiltration (ι (u v) : OnePoint (primeFieldAlgClosure P)) q ≤
      (hi / lo : ℝ) * Z.integratedReductionOrder D.divisorFiltration (ι (u v') : OnePoint (primeFieldAlgClosure P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with hScaleRatioDef
  have hLowerEndpointDef : (0 : ℝ) < lo := by simp_all
  have hEnergyOrPenaltyNonneg := div_nonneg (NNReal.coe_nonneg hi) hLowerEndpointDef.le
  have hLowerMomentComparison : κ * lo = hi := by grind
  have hr0 := le_trans (radial_norm_nonneg _) hr
  set outsideEndpoint : OnePoint (primeFieldAlgClosure P) := (ι (u v') : OnePoint (primeFieldAlgClosure P)) with hxv
  set p : primeFieldAlgClosure P × primeFieldAlgClosure P := firstRowKernelVector (projectiveChartMatrix outsideEndpoint) with hPrimeParameterDef
  have hp : p ≠ 0 := by
    have h2 : p.2 = 1 := rfl
    aesop
  set H := Z.reducedDivisorEval D.divisorFiltration p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp
  have hScaledSizeComparison : radialNorm H ≤ r := by
    have h1 : radialNorm H ^ 2 = radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
      rw [ValuedFiltration.radial_norm_sq_eq_slope_second_moment, ValuedFiltration.radial_norm_sq_eq_slope_second_moment, hH, (Z.reduced_eval_distribution_eq D.divisorFiltration hp hp')]
    simp_all [radialNorm]
  have hV : OnePoint.infty ∉ Finset.univ.image fun v ↦ (ι (u v) : OnePoint (primeFieldAlgClosure P)) := by
    simp
  have hI := Z.infty_filtration_pairing_sub_deg_le D.divisorFiltration hy (Finset.univ.image fun v ↦ (ι (u v) : OnePoint (primeFieldAlgClosure P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab ↦ hu (OnePoint.coe_injective hab)), cone_pairing_comm] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = projectiveChartMatrix outsideEndpoint := by
    rw [show projectiveChartMatrix outsideEndpoint = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hDigitIntervalMeasurable := Z.truncated_pairing_le_reduced_eval D.divisorFiltration hg hgx (hx v') hq
  rw [cone_pairing_comm, ← hPrimeParameterDef, ← hH] at hDigitIntervalMeasurable
  have hpos := Z.sum_pairing_le_reduced_divisor_eval D hp oppositeAfterReduction
  rw [← hH] at hI hpos
  have hNeutralBoxSumComparison := pairing_sum_le_pairing_box H (Z.reduceFiltration T₀) (Z.reduceFiltration oppositeAfterReduction)
  rw [hT, cone_pairing_zero_right] at hNeutralBoxSumComparison
  have hReducedComponentPairingSum := pairing_sum_le_pairing_box H (Z.reduceFiltration F₁) (Z.reduceFiltration (F₂ v'))
  rw [hF v'] at hReducedComponentPairingSum
  have hy1 : |conePairing H (Z.reduceFiltration y) - conePairing H (Z.reduceFiltration (hi • F₁))| ≤ radialNorm H * dist (Z.reduceFiltration y) (Z.reduceFiltration (hi • F₁)) :=
    abs_pairing_sub_le_norm_mul_dist _ _ _
  have hx1 : |conePairing H (Z.reduceFiltration (x v')) - conePairing H (Z.reduceFiltration (lo • F₂ v'))| ≤
      radialNorm H * dist (Z.reduceFiltration (x v')) (Z.reduceFiltration (lo • F₂ v')) := abs_pairing_sub_le_norm_mul_dist _ _ _
  have hdy := le_trans (Z.dist_reduce_filtration_le _ _) hApproximationIdentity
  have hdx := le_trans (Z.dist_reduce_filtration_le _ _) (hxd v')
  rw [Z.reduceFiltration_box_eq, cone_pairing_smul_right] at hy1
  rw [Z.reduceFiltration_box_eq] at hdy
  rw [Z.reduceFiltration_box_eq, cone_pairing_smul_right] at hx1
  rw [Z.reduceFiltration_box_eq] at hdx
  have hny :=
    mul_le_mul hScaledSizeComparison hdy dist_nonneg hr0
  have hnx :=
    mul_le_mul hScaledSizeComparison hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * conePairing H (Z.reduceFiltration (F₂ v')) ≥ α₂ - Z.integratedReductionOrder D.divisorFiltration outsideEndpoint q - r * δ := by
    grind
  have hc' : (hi : ℝ) * conePairing H (Z.reduceFiltration (F₂ v')) ≥ κ * (α₂ - Z.integratedReductionOrder D.divisorFiltration outsideEndpoint q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc hEnergyOrPenaltyNonneg
    rw [← hLowerMomentComparison]
    linarith
  have hbt : conePairing H (Z.reduceFiltration T₀) ≤ b := by linarith
  have ha :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, hDigitIntervalMeasurable, hy2, hny, hc', ha]

/-- A nonnegative finite family whose sum is bounded by each entry times a deficient cardinality factor has total bounded by the slack divided by the margin. -/
theorem sum_le_of_pointwise_ratio_margin {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ} (hθ : 0 < θ) (hParameterAtMostOne : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (hNormOrOrbitWitness : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨interactionEndpointPermutation, -, hMinimizerCondition⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f interactionEndpointPermutation with hm
  have hm0 := hf interactionEndpointPermutation
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w hw ↦ hMinimizerCondition w hw
    simp_all
  have hk := hNormOrOrbitWitness interactionEndpointPermutation
  have hScaledStepLe := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have hOffsetLePositivePart : o ≤ M := le_max_left _ _
  have h1 : (1 / θ) * M = M / θ := by ring
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hθ]
                                   linarith) (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by grind
  linarith

/-- When the scale ratio lies below the cardinality by a positive relative margin, each integrated reduction order is bounded by the common error. -/
theorem reduction_order_le_of_ratio_gap {k : ℕ} (D : DivisorFiltrationData M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (hParameterAtMostOne : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v ↦ ι (u v))
    (hScaledWidthPowerLeLo : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ oppositeAfterReduction F₁} (F₂ : V → M.F)
    (hT : Z.reduceFiltration T₀ ⊞₂ Z.reduceFiltration oppositeAfterReduction = 0) (hF : ∀ v, Z.reduceFiltration F₁ ⊞₂ Z.reduceFiltration (F₂ v) = Z.reduceFiltration T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : IsBoundedIntegralFiltration y n) (hx : ∀ v, IsBoundedIntegralFiltration (x v) n) {δ}
    (hApproximationIdentity : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r}
    (h₁ : α₁ ≤ D.divisorFiltration.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y n - D.divisorFiltration.degreeDefect)
    (h₂ : ∀ v, α₂ ≤ D.divisorFiltration.finiteJetPairing (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, conePairing (D.z w) oppositeAfterReduction)
    (hr : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ r) v :
    Z.integratedReductionOrder D.divisorFiltration (ι (u v) : OnePoint (primeFieldAlgClosure P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_le_of_pointwise_ratio_margin (fun w ↦ Z.integratedReductionOrder D.divisorFiltration (ι (u w) : OnePoint (primeFieldAlgClosure P)) q)
    (fun w ↦ Z.integrated_reduction_order_nonneg D.divisorFiltration _ q) hθ hParameterAtMostOne hScaledWidthPowerLeLo
    (Z.sum_reduction_order_le_ratio_add D hlo u hu F₂ hT hF hq x hy hx hApproximationIdentity hxd h₁ h₂ hb hr)
  have statusFlagWeight :=
    Finset.single_le_sum (f := fun w ↦ Z.integratedReductionOrder D.divisorFiltration (ι (u w) : OnePoint (primeFieldAlgClosure P)) q)
      (fun w _ ↦ Z.integrated_reduction_order_nonneg D.divisorFiltration _ q) (Finset.mem_univ v)
  grind


end SubspaceReduction

end ShuktaAnalysis.Field
open scoped ENNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem local_matrix_image_comp (s : Matrix μ κ O) t (S : B.T.Sub ι) : B.ofComparison s (B.ofComparison t S) = B.ofComparison (s * t) S := by
  simp [ofComparison, SubspaceSystem.Sub.subspace_map_map_eq_mul]

theorem local_matrix_image_one [DecidableEq ι] (S : B.T.Sub ι) : B.ofComparison (1 : Matrix ι ι O) S = S := by
  simp [ofComparison]

theorem local_image_pullback_gc (t : Matrix κ ι O) : GaloisConnection (B.ofComparison t) (B.localMatrixComap t) := by
  intro S S'
  simp [ofComparison]
  rw [← OrderIso.le_symm_apply]
  exact (SubspaceSystem.Sub.galoisConnection_subspace_map_pullback t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem local_matrix_image_add_le_sup (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.ofComparison (t + t') S ≤ B.ofComparison t S ⊔ B.ofComparison t' S := by
  simp [ofComparison]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_sup, SubspaceSystem.Sub.coe_subspace_map, SubspaceSystem.Sub.coe_subspace_map, SubspaceSystem.Sub.coe_subspace_map, generated_subspace_action_add]
  exact Submodule.map_add_le _ _ _

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

theorem local_order_le_mul_endomorphism_rank (𝔟 : SaturatedGradedFamily M) s {E} (hE : 0 ≤ E) : B.infimalLocalShearDefect 𝔟 s E ≤ E * 𝔟.endomorphismRank := by
  set T := B.T
  set I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hpure := B.local_image_pure_and_rank_eq (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hrk : T.endomorphismRank I = 𝔟.endomorphismRank := by rw [hpure.2, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic 𝔟 (by simp)]
  have hCharacterizingCondition : T.rel I (T.approx_tensor_pow E I) = ENNReal.ofReal (E * 𝔟.endomorphismRank) := by
    have h := FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero, hrk] at h
    simpa
  refine (ciInf_le (⟨0, by rintro _ ⟨e, rfl⟩
                           simp⟩) 0).trans ?_
  have hnn : 0 ≤ E * 𝔟.endomorphismRank := mul_nonneg hE (by rw [← hrk]
                                                             exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.approx_tensor_pow E I)).toReal := ENNReal.toReal_mono (by rw [hCharacterizingCondition]
                                                                                 simp) (RelativeRankTheory.rel_le_rel_of_right_ge _ _ le_sup_right)
    _ = E * 𝔟.endomorphismRank := by rw [hCharacterizingCondition, ENNReal.toReal_ofReal hnn]

theorem local_order_const_top (s : O) (E : ℝ) : B.infimalLocalShearDefect (SaturatedGradedFamily.const (⊤ : M.Sub Unit)) s E = 0 := by
  have local_order_nonneg (𝔟 : SaturatedGradedFamily M) : 0 ≤ B.infimalLocalShearDefect 𝔟 s E := 
    Real.iInf_nonneg fun _ ↦ ENNReal.toReal_nonneg
  classical
  refine le_antisymm ?_ (local_order_nonneg _)
  refine (ciInf_le (⟨0, by rintro _ ⟨e, rfl⟩
                           simp⟩) 1).trans (le_of_eq ?_)
  rw [SaturatedGradedFamily.evaluation_fiber_const, SaturatedGradedFamily.const_top_family_apply]
  set t : Matrix Unit (Fin 1) O := homogeneousEvaluationMatrix (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ ↦ 1 with hr
  have hStructureIdentity : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, homogeneousEvaluationMatrix]
  have hr' :=
    le_trans (B.local_matrix_image_le r ⊤) (B.localSubspaceOrderHom.monotone le_top)
  rw [B.T.rel_eq_zero_of_le (le_sup_of_le_left (by
    calc B.localSubspaceOrderHom (⊤ : M.Sub Unit) = B.ofComparison (t * r) (B.localSubspaceOrderHom (⊤ : M.Sub Unit)) := by rw [hStructureIdentity, B.local_matrix_image_one]
      _ = B.ofComparison t (B.ofComparison r (B.localSubspaceOrderHom (⊤ : M.Sub Unit))) := (B.local_matrix_image_comp t r _).symm
      _ ≤ B.ofComparison t (B.localSubspaceOrderHom (⊤ : M.Sub (Fin 1))) := (fun h ↦
    (B.iso Unit).monotone (SubspaceSystem.Sub.subspace_map_mono _ ((B.iso (Fin 1)).symm.monotone h))) hr'))]
  simp

theorem local_order_const_bot (s : O) (E : ℝ) : B.infimalLocalShearDefect (SaturatedGradedFamily.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold infimalLocalShearDefect
  simp [SaturatedGradedFamily.evaluation_fiber_const, B.local_subspace_map_bot]
  simp [B.T.rel_eq_zero_of_le bot_le]

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

/-- Evaluates monomials at the arithmetic progression starting at the given center with step P. -/
def progressionEvalMatrix {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j ↦ (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

/-- Factors the progression evaluation matrix through an integral matrix with a controlled inverse denominator and a normalized factor congruent to the truncated translation matrix. -/
theorem exists_progression_eval_factorization {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) u {q} (hq : 1 ≤ q)
    e :
    ∃ (reducedVandermonde : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      progressionEvalMatrix P u q e = toshiftedReference V * reducedVandermonde ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ reducedVandermonde i j -
        (toshiftedReference (trunc ℤ q e) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  have progression_eval_matrix_eq_translate [CommRing O] (u : O) q e : progressionEvalMatrix P u q e = toshiftedReference (arithProgVandermonde P 0 q e) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e := by
    ext i j
    have h := congrFun (congrFun (evaluation_matrix_mul_substitution (A := O) !![(1 : O), u; 0, 1]
      ((P : O) * ((i : ℕ) : O), 1) e) ()) j
    simp only [homogeneousEvaluationMatrix, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add] at h
    change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
      ∑ k, ((arithProgVandermonde P 0 q e i k : ℤ) : O) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e k j
    rw [add_comm, ← h]
    simp [arithProgVandermonde]
  obtain ⟨normalizedEvalMatrix, V, L, h1, h2, h3, h4⟩ := exists_arith_prog_vandermonde_factor P hP 0 hq e
  refine ⟨toshiftedReference normalizedEvalMatrix * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [progression_eval_matrix_eq_translate, h1]
    have hm : toshiftedReference (V * normalizedEvalMatrix) = (toshiftedReference V : Matrix (Fin q) (Fin q) O) * toshiftedReference normalizedEvalMatrix :=
      by aesop
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, toshiftedReference normalizedEvalMatrix i k * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e k j) -
      ∑ k, toshiftedReference (trunc ℤ q e) i k * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : homogeneousSubstitutionMatrix !![(1 : ℤ), 0; 0, 1] e = 1 := homogeneous_substitution_matrix_one e
    have hPullbackComparison : (P : ℤ) ∣ normalizedEvalMatrix i k - trunc ℤ q e i k := by
      simp_all
    obtain ⟨c, hc⟩ := hPullbackComparison
    simp 
    rw [← Int.cast_sub, hc]
    simp

end ShuktaAnalysis.Field
open scoped ENNReal
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem eq_of_nat_tensor_shifts_eq (T : ClosedSubspaceSystem) {m n : ℕ}
    (h : T.approx_tensor_pow (m : ℝ) (T.o.pow Unit) = T.approx_tensor_pow (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := SaturationCalculus.rel_base_pow_shift_eq_ofReal (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, SaturationCalculus.rel_base_pow_shift_eq_ofReal (Nat.cast_nonneg n)] at hm
  simp_all

theorem int_cast_ne_zero_of_field_algebra (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  simp_all

theorem nat_cast_ne_zero_of_field_algebra (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := int_cast_ne_zero_of_field_algebra (O := O) K (q := (n : ℤ)) (by simp_all)
  simp_all

theorem homogeneous_eval_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have hBaseMemC : B.T.o.pow Unit ∈ B.T.C Unit := ClosedSubspaceSystem.base_pow_mem_closed
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ hBaseMemC
  have hMappedStepMeasurable : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.approx_tensor_pow (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← (B.scalar (κ := Unit) b hb _ hBaseMemC), OrderIso.symm_apply_apply]
  rw [hMappedStepMeasurable, ← SubspaceSystem.Sub.subspace_map_map_eq_mul, h2', (B.scalar (κ := Unit) a ha _ (B.T.shift_mem_closed (B.val b : ℝ) _ hBaseMemC)), SaturationCalculus.shift_shift_base_pow] at h1
  have h4 := eq_of_nat_tensor_shifts_eq B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by simp_all)
  omega

theorem binary_complement_index_sum : B.val 1 = 0 := by
  have hBaseMemC : B.T.o.pow Unit ∈ B.T.C Unit := ClosedSubspaceSystem.base_pow_mem_closed
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ hBaseMemC
  rw [one_smul, SubspaceSystem.Sub.subspace_map_one, OrderIso.apply_symm_apply] at h
  apply eq_of_nat_tensor_shifts_eq B.T
  rw [← h, Nat.cast_zero, ClosedSubspaceSystem.shift_zero_closed hBaseMemC]

theorem local_val_neg_eq {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := by simp
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.homogeneous_eval_mul hn1 hn1
    rw [neg_one_mul, neg_neg, B.binary_complement_index_sum] at h
    omega
  rw [neg_eq_neg_one_mul, B.homogeneous_eval_mul hn1 ha, h1, zero_add]

theorem local_val_prime_pow (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := nat_cast_ne_zero_of_field_algebra 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]
            exact B.binary_complement_index_sum
  | succ e ih => rw [pow_succ, B.homogeneous_eval_mul (pow_ne_zero _ hP) hP, ih, B.valuation_rational_prime_eq_one]

theorem local_val_nat_cast_of_not_dvd {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := nat_cast_ne_zero_of_field_algebra 𝔽 hn
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.mem_prime_pow_iff_le_valuation _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ (by
    have h := (B.mem_prime_pow_iff_le_valuation _ (nat_cast_ne_zero_of_field_algebra 𝔽 P.prop.ne_zero) 1).2 (by rw [B.valuation_rational_prime_eq_one])
    rwa [pow_one] at h))
  have h2 := (B.mem_prime_pow_iff_le_valuation 1 one_ne_zero 1).1 (by simp_all)
  rw [B.binary_complement_index_sum] at h2
  omega

theorem local_val_nat_cast_eq_padic {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by simp_all
  rw [Nat.cast_mul, Nat.cast_pow, B.homogeneous_eval_mul (pow_ne_zero _ (nat_cast_ne_zero_of_field_algebra 𝔽 P.prop.ne_zero)) (nat_cast_ne_zero_of_field_algebra 𝔽 hm),
    B.local_val_prime_pow, B.local_val_nat_cast_of_not_dvd hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem local_val_int_cast_eq_padic {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · rw [Int.cast_natCast, B.local_val_nat_cast_eq_padic (by simp_all)]
    simp
  · have hn : n ≠ 0 := by simp_all
    rw [Int.cast_neg, Int.cast_natCast, B.local_val_neg_eq (nat_cast_ne_zero_of_field_algebra 𝔽 hn), B.local_val_nat_cast_eq_padic hn]
    simp [padicValInt]

theorem has_prime_shift_action : B.T.IsPadicScalingAt P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (int_cast_ne_zero_of_field_algebra 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = toshiftedReference (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.local_val_int_cast_eq_padic hq] at h
  simp_all

end ShuktaAnalysis.Field.PrimeLocalScalarExtension

namespace ShuktaAnalysis.Field.SubspaceReduction
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}

end ShuktaAnalysis.Field.SubspaceReduction
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

theorem map_congruent_matrix_eq_residue_jet {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* primeFieldAlgClosure P} u {q e : ℕ} {reducedVandermonde : Matrix (Fin q) (Fin e) O}
    (hNormalizedMatrixCongruence : ∀ i j, ((P : ℕ) : O) ∣ reducedVandermonde i j -
      (toshiftedReference (trunc ℤ q e) * homogeneousSubstitutionMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    reducedVandermonde.map ι = jetExtractionMatrix (projectiveChartMatrix ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) q e := by
  rw [← map_integral_shear_eq_affine_chart ι u, map_jet_eq_map_trunc_mul_adjugate ι (by
    simp) q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    simp
  have hStructureIdentity : (toshiftedReference (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j
    simp [trunc]
  rw [hadj, ← hStructureIdentity]
  have hP : ι ((P : ℕ) : O) = 0 := by
    simp
  ext i j
  obtain ⟨c, hc⟩ := hNormalizedMatrixCongruence i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- The relative rank defect for pulling back a product subspace is bounded by the sum of the relative defects of the individual row pullbacks. -/
theorem rel_pullback_pow_le_sum_row_rel (T : ClosedSubspaceSystem) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (RepresentsMeasurableSet : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).pullbackTensorValuation RepresentsMeasurableSet) ≤
      ∑ i : Fin q, T.rel S (U.pullbackTensorValuation (reindexMatrix ℤ (fun _ : Unit ↦ i) * RepresentsMeasurableSet)) := by
  classical
  rw [SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i ↦ U.pullbackTensorValuation (reindexMatrix ℤ fun _ : Unit ↦ i)).pullbackTensorValuation RepresentsMeasurableSet) ≤
      ∑ i ∈ s, T.rel S (U.pullbackTensorValuation (reindexMatrix ℤ (fun _ : Unit ↦ i) * RepresentsMeasurableSet)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact le_of_eq (T.rel_eq_zero_of_le le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, SubspaceSystem.Sub.subspace_pullback_inf, Finset.sum_insert ha, SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
      set currentRowPullback := U.pullbackTensorValuation (reindexMatrix ℤ (fun _ : Unit ↦ a) * RepresentsMeasurableSet) with hNodeOrObjectBound
      set pulledBackRowMeet := (s.inf fun i ↦ U.pullbackTensorValuation (reindexMatrix ℤ fun _ : Unit ↦ i)).pullbackTensorValuation RepresentsMeasurableSet with hAdjustedScaleComparison
      refine (RelativeRankSubspaceSystem.rel_triangle_bound T.toRelativeRankSubspaceSystem S (S ⊓ currentRowPullback) (currentRowPullback ⊓ pulledBackRowMeet)).trans ?_
      rw [T.rel_eq_rel_inf_right]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm currentRowPullback pulledBackRowMeet]
      exact RelativeRankSubspaceSystem.rel_inf_inf_le T.toRelativeRankSubspaceSystem S pulledBackRowMeet currentRowPullback
  simp_all

theorem int_matrix_image_le_base_pow (T : ClosedSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ] g {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (SubspaceSystem.Sub.subspace_map_mono g ho).trans ?_
  intro y hy
  rw [SubspaceSystem.Sub.mem_subspace_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit ↦ g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ ↦ by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u
                      exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp 
  exact Finset.sum_congr rfl fun c _ ↦ int_smul_eq_zsmul T.mod _ _

/-- The progression order sum is bounded by the full rank budget minus the reduced jet rank weighted by depth after the valuation loss. -/
theorem sum_progression_orders_le_rank_defect {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι R) (𝔟 : SaturatedGradedFamily M)
    (u : O) {q} (hq : 1 ≤ q) (E e : ℕ)
    (hTransferTagWidthFits : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.endomorphismRank - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        RankedSubspaceSystem.subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) q e)) := by
  classical
  obtain ⟨reducedVandermonde, V, L, hDigitInputVectorUniform, hFirstComponentProperty, hNormalizedMatrixCongruence, -⟩ := exists_progression_eval_factorization (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.localSubspaceOrderHom (𝔟.b e) with hScaleSumDef
  have hSP := (B.local_image_pure_and_rank_eq (𝔟.b e)).1
  set X := B.ofComparison reducedVandermonde S with hGrowthVariableDef
  have hBaseMemC : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ ↦ B.T.lattice_le_closed κ (B.T.base_pow_mem_lattice κ)
  set U : B.T.Sub Unit := B.T.approx_tensor_pow (E : ℝ) (B.T.o.pow Unit) with hU
  have hEvaluationComponentIdentity : ∀ i : Fin q, B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (reindexMatrix ℤ (fun _ : Unit ↦ i) * V) := by
    intro i
    rw [← B.local_matrix_image_int_cast, B.local_matrix_image_comp]
    congr 1
    ext k j
    have hij := congrFun (congrFun hDigitInputVectorUniform i) j
    simp only [progressionEvalMatrix] at hij
    simp only [homogeneousEvaluationMatrix, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, reindexMatrix]
    rfl
  have hPointwiseRewrite : ∀ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.endomorphismRank ∧
      B.T.rel (B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1)) with hAuxQuantityDef
    have hLocalEndomorphismRankEq : B.T.endomorphismRank I = 𝔟.endomorphismRank := by
      rw [hAuxQuantityDef, (B.local_image_pure_and_rank_eq _).2, 𝔟.rank_evaluation_fiber_eq_asymptotic (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hY : B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) S ≤ I := by
      refine (B.local_matrix_image_le (homogeneousEvaluationMatrix (s, 1) e) (𝔟.b e)).trans (B.localSubspaceOrderHom.monotone ?_)
      have hCoordinateFormula : (toF (𝔽 := 𝔽) (homogeneousEvaluationMatrix (s, 1) e) : Matrix Unit (Fin e) 𝔽) = homogeneousEvaluationMatrix (algebraMap O 𝔽 s, 1) e := by
        rw [toF, homogeneous_evaluation_matrix_map, map_one]
      rw [hCoordinateFormula]
      exact le_iSup (fun e ↦ (𝔟.b e).map (homogeneousEvaluationMatrix (algebraMap O 𝔽 s, 1) e)) e
    have hsum := FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul (T := B.T) ((B.local_image_pure_and_rank_eq _).1) hY (Nat.cast_nonneg (α := ℝ) E)
    rw [hLocalEndomorphismRankEq] at hsum
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 (by
      rw [hsum]
      exact ENNReal.ofReal_ne_top)
    refine ⟨?_, h2⟩
    have hRealRelativeRankSumBound := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) (hLocalEndomorphismRankEq ▸ ENNReal.toReal_nonneg))] at hRealRelativeRankSumBound
    have hle : B.infimalLocalShearDefect 𝔟 s E ≤ (B.T.rel I (B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) S ⊔ B.T.approx_tensor_pow (E : ℝ) I)).toReal := by
      unfold infimalLocalShearDefect
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩
                            simp⟩ e
    linarith
  have hCoordinateFormula : ∀ i : Fin q, B.T.rel (B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.pullbackTensorValuation (reindexMatrix ℤ (fun _ : Unit ↦ i) * V)) := by
    intro i
    rw [hEvaluationComponentIdentity i, RelativeRankSubspaceSystem.rel_matrix_map_eq_comap B.T.toRelativeRankSubspaceSystem]
  set shiftedProductLattice := B.T.approx_tensor_pow (E : ℝ) (B.T.o.pow (Fin q)) with hFirstTermDef
  set C' := B.T.approx_tensor_pow ((E : ℝ) - w) (B.T.o.pow (Fin q)) with hChosenConstructionEq
  have hAuxiliaryQuantityCondition : U.pow (Fin q) = shiftedProductLattice := by
    rw [hU, hFirstTermDef, ClosedSubspaceSystem.subspace_pow_unit_eq, ClosedSubspaceSystem.shift_pow_closed (T := B.T) _ (by simpa [ClosedSubspaceSystem.subspace_pow_unit_eq] using hBaseMemC Unit)]
  have hBC : shiftedProductLattice ∈ B.T.C (Fin q) := B.T.shift_mem_closed _ _ (hBaseMemC _)
  have hXC : X ∈ B.T.C (Fin q) := B.iso_matrix_image_mem_closed reducedVandermonde S hSP.1
  have integerNodeProjectiveConv : X ⊓ shiftedProductLattice.pullbackTensorValuation V ≤ C' := by
    set allKernelPlaces := X ⊓ shiftedProductLattice.pullbackTensorValuation V with hComparisonObjectDef
    have hZC := B.T.inf_comap_mem_closed V X hXC shiftedProductLattice hBC
    have hCombinedProfilePairing : allKernelPlaces.map V ≤ shiftedProductLattice := SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 inf_le_right
    have hSelectedWitnessEq : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      simpa
    have hell : SubspaceSystem.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        allKernelPlaces = B.T.approx_tensor_pow (w : ℝ) allKernelPlaces := by
      rw [B.has_prime_shift_action allKernelPlaces hZC _ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')), hSelectedWitnessEq]
    have h2 : B.T.approx_tensor_pow (w : ℝ) C' = shiftedProductLattice := by
      rw [hChosenConstructionEq, hFirstTermDef, ← ClosedSubspaceSystem.shift_add_closed (T := B.T) _ _ (hBaseMemC _)]
      congr 1
      ring
    refine (ClosedSubspaceSystem.shift_le_shift_iff_closed (T := B.T) (w : ℝ) hZC (B.T.shift_mem_closed _ _ (hBaseMemC _))).1 ?_
    rw [h2]
    exact by
      rw [← hell, ← hFirstComponentProperty, ← SubspaceSystem.Sub.subspace_map_map_eq_mul L V allKernelPlaces]
      refine (SubspaceSystem.Sub.subspace_map_mono L hCombinedProfilePairing).trans ?_
      rw [hFirstTermDef, ← ClosedSubspaceSystem.shift_map_closed (T := B.T) _ L (hBaseMemC _)]
      exact (ClosedSubspaceSystem.shift_le_shift_iff_closed (T := B.T) _ (B.T.map_mem_closed L _ (hBaseMemC _)) (hBaseMemC _)).2
        (int_matrix_image_le_base_pow B.T L le_rfl)
  have hrel : B.T.rel X C' ≤ B.T.rel X (shiftedProductLattice.pullbackTensorValuation V) := by
    rw [← B.T.rel_eq_rel_inf_right X (shiftedProductLattice.pullbackTensorValuation V)]
    exact RelativeRankSubspaceSystem.rel_le_rel_of_right_ge B.T.toRelativeRankSubspaceSystem X integerNodeProjectiveConv
  have hLocalSourceLeBase : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (SubspaceSystem.Sub.subspace_map_mono reducedVandermonde ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.iso_matrix_image_base_pow_le reducedVandermonde)
  have hconv := ClosedSubspaceSystem.convexOn_shifted_lattice_loss (T := B.T) hXC hLocalSourceLeBase
  set t : ℝ := (E : ℝ) - w with hScaleFormula
  have hAlmostEverywhereCondition : 1 ≤ t := by rw [hScaleFormula]
                                                linarith
  have hLocalScalarShiftZero : B.T.local_scalar_map_eq_valuation_shift X 0 = 0 := by
    unfold ClosedSubspaceSystem.local_scalar_map_eq_valuation_shift
    rw [ClosedSubspaceSystem.shift_zero_closed (T := B.T) (hBaseMemC _), B.T.rel_eq_zero_of_le hLocalSourceLeBase]
    rfl
  have hLinearLocalShiftLower : t * B.T.local_scalar_map_eq_valuation_shift X 1 ≤ B.T.local_scalar_map_eq_valuation_shift X t := by
    have hPositiveOrNonneg : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one hPositiveOrNonneg]
                                        exact hAlmostEverywhereCondition
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hPositiveOrNonneg.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, hLocalScalarShiftZero] at this
    rw [one_div_mul_cancel hPositiveOrNonneg.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this hPositiveOrNonneg.le
    rw [← mul_assoc, mul_one_div_cancel hPositiveOrNonneg.ne', one_mul] at h3
    exact h3
  have shift_scale_tendsto_atTop : RankedSubspaceSystem.subspaceRank (M := R) ((Z.reducedGradedSteps 𝔟 e).map (jetExtractionMatrix (projectiveChartMatrix ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) q e)) =
      B.T.local_scalar_map_eq_valuation_shift X 1 := by
    rw [← map_congruent_matrix_eq_residue_jet u hNormalizedMatrixCongruence]
    exact Z.reduced_matrix_rank_eq_local_rank reducedVandermonde (𝔟.b e)
  have hAtomMassOrLocalPairingFormula : t * B.T.local_scalar_map_eq_valuation_shift X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine hLinearLocalShiftLower.trans ?_
    rw [← ENNReal.toReal_sum fun i _ ↦ (hPointwiseRewrite i).2]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ (hPointwiseRewrite i).2) (hrel.trans (by
    rw [← hAuxiliaryQuantityCondition]
    refine (rel_pullback_pow_le_sum_row_rel B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ ↦ (hCoordinateFormula i).symm))
  have hPairingSumUpperBound : ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.ofComparison (homogeneousEvaluationMatrix (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.endomorphismRank := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ ↦ (hPointwiseRewrite i).1).trans (le_of_eq ?_)
    simp
    ring
  nlinarith

/-- The sum of local orders along a prime progression is at most the integrated scale factor times the truncated reduction order plus a quadratic rank error. -/
theorem sum_progression_orders_le_jet_bound {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι R) {𝔟}
    (h : 𝔟.HasBoundedDegreeDefect) u {q} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.endomorphismRank + E * Z.scalarExtensionOrderHom 𝔟 ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := exists_progression_eval_factorization (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hTransportedTermDef
  set x : OnePoint (primeFieldAlgClosure P) := ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) with hx
  have hρ : 0 ≤ 𝔟.endomorphismRank := by
    rw [← 𝔟.rank_evaluation_fiber_eq_asymptotic (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.local_image_pure_and_rank_eq _).2]
    exact ENNReal.toReal_nonneg
  have hCoordinateOrder := Z.scalar_extension_order_nonneg h x q
  have shift_scale_tendsto_atTop : RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q) ≤ q * 𝔟.endomorphismRank := by
    unfold SubspaceReduction.scalarExtensionOrderHom at hCoordinateOrder
    linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  rcases le_or_gt E w with hTransferTagWidthFits | hTransferTagWidthFits
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast hTransferTagWidthFits.trans hw
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg q) hρ)
    calc ∑ i : Fin q, B.infimalLocalShearDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.endomorphismRank :=
          Finset.sum_le_sum fun i _ ↦ B.local_order_le_mul_endomorphism_rank 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.endomorphismRank := by simp
                                           ring
      _ ≤ 2 * q ^ 2 * 𝔟.endomorphismRank + E * Z.scalarExtensionOrderHom 𝔟 x q := by nlinarith
  · have hlim := Z.tendsto_rank_reduced_jet_images 𝔟              x q
    have hle :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.endomorphismRank)) (fun e ↦ B.sum_progression_orders_le_rank_defect        Z 𝔟 u hq E e (by exact_mod_cast hTransferTagWidthFits))
    have hJetValuationLossBound : (w : ℝ) * RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.endomorphismRank := by
      rcases le_or_gt 0 (RankedSubspaceSystem.subspaceRank (Z.reducedJetSubspace 𝔟 x q)) with hIdealNeBot | hIdealNeBot
      · nlinarith
      nlinarith
    unfold SubspaceReduction.scalarExtensionOrderHom
    nlinarith

end PrimeLocalScalarExtension
open scoped NNReal
open Shukta MetricCone PolynomialFiltrations

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}

theorem proj_eval_mean_defect_le {k : ℕ} (D : DivisorFiltrationData M k) {a} (ha : a ≤ -(D.totalWindowRadius : ℝ)) : D.divisorFiltration.step a = SaturatedGradedFamily.const ⊤ := by
  have hc := Int.ceil_le.2 (by exact_mod_cast ha)
  apply SaturatedGradedFamily.ext
  funext e'
  rw [SaturatedGradedFamily.const_top_family_apply]
  exact D.divisor_generated_eq_top_of_radius_lt (by unfold DivisorFiltrationData.signedRelRank
                                                    omega) e'

theorem proj_eval_vandermonde_transfer {k : ℕ} (D : DivisorFiltrationData M k) {a} (ha : (D.totalWindowRadius : ℝ) < a) : D.divisorFiltration.step a = SaturatedGradedFamily.const ⊥ := by
  show D.saturatedDivisorFamily (D.signedRelRank a) = SaturatedGradedFamily.const ⊥
  have hc := Int.lt_ceil.2 (by simpa)
  have hi : D.signedRelRank a = 0 := by unfold DivisorFiltrationData.signedRelRank
                                        omega
  rw [hi]
  apply SaturatedGradedFamily.ext
  funext e'
  rw [SaturatedGradedFamily.const_bot_family_apply]
  exact D.divisor_generated_zero_eq_bot e'

theorem proj_eval_prime_reduction_bound (hM : M.totalValuation = 1) (𝔟 : SaturatedGradedFamily M) : 𝔟.endomorphismRank ≤ 1 := by
  rw [← 𝔟.rank_evaluation_fiber_eq_asymptotic (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ RankedSubspaceSystem.subspaceRank (⊤ : M.Sub Unit) := RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
    _ = 1 := by simpa

end ShuktaAnalysis.Field
end
noncomputable section
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- For congruent matrices, the local image of a bounded closed subspace is contained in the other image joined with the valuation shifted base. -/
theorem local_image_le_of_matrix_congruence {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (hLocalTargetLeBase : Y ≤ B.T.o.pow ι) :
    B.ofComparison t Y ≤ B.ofComparison t' Y ⊔ B.T.approx_tensor_pow (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    simp 
    grind
  have hRootLeWindowOrMem := B.iso_matrix_image_mem_closed (Matrix.of r) Y hY
  have hAuxiliaryComparison : B.ofComparison ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.approx_tensor_pow (B.val c) (B.ofComparison (Matrix.of r) Y) := by
    rw [← B.local_matrix_image_comp]
    exact B.scalar c hc _ hRootLeWindowOrMem
  rw [ht]
  refine (B.local_matrix_image_add_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [hAuxiliaryComparison]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed (T := B.T) _ hRootLeWindowOrMem ClosedSubspaceSystem.base_pow_mem_closed).2 (((B.local_image_pullback_gc (Matrix.of r)).monotone_l hLocalTargetLeBase).trans (B.iso_matrix_image_base_pow_le (Matrix.of r)))

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Polynomial
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem local_valuation_pow_all {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.homogeneous_eval_mul (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp_all
  | k + 1 => by
    rw [pow_succ, B.homogeneous_eval_mul (pow_ne_zero k ha) ha, local_valuation_pow_all ha k]
    ring

theorem local_matrix_image_zero (S : B.T.Sub ι) : B.ofComparison (0 : Matrix κ ι O) S = ⊥ := by
  simp [ofComparison]

open Classical in
/-- Returns the one row matrix extracting the specified coordinate. -/
def coordinateRow {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i ↦ if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem to_field_coordinate_row_sum (n : ℕ) : toF (𝔽 := 𝔽) (PolynomialFiltrations.polynomialMulMatrix (X : O[X]) n n) = PolynomialFiltrations.polynomialMulMatrix (X : 𝔽[X]) n n := by
  ext r i
  simp only [Matrix.map_apply, PolynomialFiltrations.polynomialMulMatrix, ← pow_succ']
  simp

theorem homogeneous_eval_eq_sum_residue (a : O) (n : ℕ) : PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (coordinateRow j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [coordinateRow, PolynomialFiltrations.homogeneousEvaluationMatrix]
  · intro b _ hb
    simp [coordinateRow, Ne.symm hb]
  simp

omit [IsDomain O] in
theorem pow_dvd_eval_mul_sub_shift (a : O) n k i :
    a ^ n ∣ (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - PolynomialFiltrations.polynomialMulMatrix (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n * PolynomialFiltrations.polynomialMulMatrix (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, PolynomialFiltrations.homogeneousEvaluationMatrix, PolynomialFiltrations.polynomialMulMatrix, ← pow_succ']
    simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp [PolynomialFiltrations.homogeneousEvaluationMatrix, one_pow, mul_one, smul_eq_mul, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb ↦ by
        grind) (fun h' ↦ absurd (Finset.mem_univ _) h')]
    simp [pow_succ]
    rw [mul_comm, sub_self]
    simp
  · rw [Finset.sum_eq_zero fun r _ ↦ by
      grind]
    have hn := (congrArg (fun m ↦ a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    simp_all

theorem rel_eval_add_initial_rank_le {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.approx_tensor_pow ((i * B.val a : ℕ) : ℝ) (B.localSubspaceOrderHom (U i)) ≤ N)
    {H : M.Sub (Fin n)} (hSubgradBound : H.map (PolynomialFiltrations.polynomialMulMatrix (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.ofComparison (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) (B.localSubspaceOrderHom H)) N +
      ENNReal.ofReal (B.val a * RankedSubspaceSystem.subspaceRank (H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U j)) ≤
      ENNReal.ofReal (B.val a * RankedSubspaceSystem.subspaceRank H) := by
  have to_field_coordinate_row (j : Fin n) : toF (𝔽 := 𝔽) (coordinateRow (R := O) j) = coordinateRow j := by
    ext k i
    simp [coordinateRow]
  have local_eval_le_of_coordinate_bounds {Y} (hY : ∀ j : Fin n, B.ofComparison (coordinateRow j) Y ≤ B.localSubspaceOrderHom (U j)) : B.ofComparison (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) Y ≤ N := by
    classical
    rw [homogeneous_eval_eq_sum_residue]
    refine Finset.sum_induction _ (fun t ↦ B.ofComparison t Y ≤ N) ?_ ?_ ?_
    · intro t t' h h'
      exact (B.local_matrix_image_add_le_sup t t' Y).trans (sup_le h h')
    · simp [ofComparison]
    · intro j _
      have hmul : B.ofComparison (a ^ (j : ℕ) • (coordinateRow j : Matrix Unit (Fin n) O)) Y =
          B.ofComparison (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.ofComparison (coordinateRow j) Y) := by
        rw [B.local_matrix_image_comp, Matrix.smul_mul, Matrix.one_mul]
      rw [hmul]
      calc _ ≤ B.ofComparison (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.localSubspaceOrderHom (U j)) :=
            (B.local_image_pullback_gc _).monotone_l (hY j)
        _ = B.T.approx_tensor_pow (B.val (a ^ (j : ℕ)) : ℝ) (B.localSubspaceOrderHom (U j)) :=
            B.scalar _ (pow_ne_zero _ ha) _ (B.local_image_pure_and_rank_eq _).1.1
        _ ≤ N := by
            rw [B.local_valuation_pow_all ha]
            simp_all
  have shifted_graded_slice_le_sup_pullback i : B.T.approx_tensor_pow (B.val a : ℝ) (B.localSubspaceOrderHom (H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U (j + (i + 1)))) ≤
        B.localSubspaceOrderHom (H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U (j + i)) ⊔ B.localMatrixComap (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) N := by
    classical
    have hS := (B.local_image_pure_and_rank_eq (H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U (j + (i + 1)))).1
    rw [← (B.scalar a ha _ hS.1)]
    have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = PolynomialFiltrations.polynomialMulMatrix (X : O[X]) n n +
        (a • (1 : Matrix (Fin n) (Fin n) O) - PolynomialFiltrations.polynomialMulMatrix (X : O[X]) n n) := by abel
    rw [hsplit]
    refine (B.local_matrix_image_add_le_sup _ _ _).trans (sup_le_sup ?_ ?_)
    · refine le_trans (B.local_matrix_image_le _ _) (B.localSubspaceOrderHom.monotone ?_)
      rw [to_field_coordinate_row_sum]
      refine le_inf ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_left).trans hSubgradBound) ?_
      exact (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (FiniteJetPairings.shift_matrix_maps_step_product_le U n i)
    · refine (B.local_image_pullback_gc (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n)).le_u ?_
      rw [B.local_matrix_image_comp]
      refine (B.local_image_le_of_matrix_congruence (pow_ne_zero n ha) (pow_dvd_eval_mul_sub_shift a n) hS.1 hS.2.1).trans ?_
      rw [local_matrix_image_zero, bot_sup_eq, B.local_valuation_pow_all ha, ← B.local_subspace_map_top, ← top]
      grind
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U (j + i) :=
    by aesop
  have pure : ∀ i, B.T.IsSaturatedSubspace (B.localSubspaceOrderHom (F i)) := fun i ↦ (B.local_image_pure_and_rank_eq _).1
  have mono' : ∀ i, B.localSubspaceOrderHom (F i) ≤ B.localSubspaceOrderHom (F (i + 1)) := fun i ↦ by
    rw [hF, hF]
    exact B.localSubspaceOrderHom.monotone (inf_le_inf_left _ (PolynomialFiltrations.coordinate_product_mono fun j ↦ mono (by omega)))
  have hc := FiniteJetPairings.rel_chain_add_initial_rank_le pure mono' (by
    refine (B.local_image_pullback_gc _).le_u (local_eval_le_of_coordinate_bounds fun j ↦ (B.local_image_pullback_gc _).l_le ?_)
    exact (B.localSubspaceOrderHom.monotone (by
      rw [to_field_coordinate_row, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [PolynomialFiltrations.coordinateProduct, add_zero]
      exact iInf_le (fun j' : Fin n ↦ (U j').pullbackTensorValuation (coordinateRow (R := 𝔽) j')) j)).trans ((B.localization_inf_comap _ _ _).le.trans inf_le_right)) (Nat.cast_nonneg _) (fun i ↦ by
      rw [hF, hF]
      exact shifted_graded_slice_le_sup_pullback i) n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n ↦ U (j + n)) = fun _ ↦ ⊤ :=
      funext fun j ↦ top_le_iff.mp (by rw [← top]
                                       bound)
    rw [hU, PolynomialFiltrations.coordinate_product_top, inf_top_eq]
  have hF0 : F 0 = H ⊓ PolynomialFiltrations.coordinateProduct fun j : Fin n ↦ U j := by simp_all
  rw [hFn, hF0, (B.local_image_pure_and_rank_eq _).2, (B.local_image_pure_and_rank_eq _).2] at hc
  have e : B.T.rel (B.ofComparison (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) (B.localSubspaceOrderHom H)) N =
      B.T.rel (B.localSubspaceOrderHom H) (B.localMatrixComap (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) N) := by
    rw [← B.rel_local_map_sup_eq_rel_pullback]
    exact (RelativeRankSubspaceSystem.rel_sup_right_eq _ _ _).symm
  simp_all

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
namespace ShuktaAnalysis.Field.PrimeLocalScalarExtension
open Shukta
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem local_val_pow_eq_mul {a : O} (ha : a ≠ 0) n : B.val (a ^ n) = n * B.val a := by
  induction n with
  | zero => simpa using (by
    have h := B.homogeneous_eval_mul (one_ne_zero (α := O)) (one_ne_zero (α := O))
    simp_all)
  | succ k ih =>
    rw [pow_succ, B.homogeneous_eval_mul (pow_ne_zero k ha) ha, ih]
    ring

theorem local_eval_le_truncated_eval_sup {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (shift_scale_tendsto_atTop : Γ.map (PolynomialFiltrations.trunc 𝔽 n e) ≤ H) :
    B.ofComparison (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) e) (B.localSubspaceOrderHom Γ) ≤
      B.ofComparison (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n) (B.localSubspaceOrderHom H) ⊔ B.T.approx_tensor_pow ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have pow_dvd_eval_sub_truncated_eval_in_ring k i : a ^ n ∣ PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) e k i - (PolynomialFiltrations.homogeneousEvaluationMatrix (a, 1) n * PolynomialFiltrations.trunc O n e) k i := by
    simp [PolynomialFiltrations.homogeneousEvaluationMatrix, PolynomialFiltrations.trunc, Matrix.mul_apply, one_pow, mul_one, mul_zero]
    by_cases h : (i : ℕ) < n
    · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
      · simp
      · grind
      simp
    · rw [Finset.sum_eq_zero]
      · rw [sub_zero]
        exact pow_dvd_pow a (not_lt.1 h)
      grind
  have hY := B.local_image_pure_and_rank_eq Γ
  have h1 := B.local_image_le_of_matrix_congruence (pow_ne_zero n ha) (pow_dvd_eval_sub_truncated_eval_in_ring) hY.1.1 hY.1.2.1
  rw [local_val_pow_eq_mul B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.local_matrix_image_comp]
  apply (B.local_image_pullback_gc _).monotone_l
  have hStructureIdentity : toF (𝔽 := 𝔽) (PolynomialFiltrations.trunc O n e) = PolynomialFiltrations.trunc 𝔽 n e := by
    ext i j
    simp [PolynomialFiltrations.trunc]
  calc B.ofComparison (PolynomialFiltrations.trunc O n e) (B.localSubspaceOrderHom Γ) ≤ B.localSubspaceOrderHom (Γ.map (toF (𝔽 := 𝔽) (PolynomialFiltrations.trunc O n e))) := B.local_matrix_image_le _ Γ
    _ = B.localSubspaceOrderHom (Γ.map (PolynomialFiltrations.trunc 𝔽 n e)) := by simp_all
    _ ≤ B.localSubspaceOrderHom H := by gcongr

end ShuktaAnalysis.Field.PrimeLocalScalarExtension
open scoped ENNReal NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations Polynomial

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

theorem finite_step_range_of_integral {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {R : ℕ} (hz : IsBoundedIntegralFiltration z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ ↦ z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp 
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti (by gcongr))).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti (by gcongr))).symm
  bound

/-- A valuation weighted truncated pairing, corrected by the mean and local order, bounds the local pairing from below at a congruent point. -/
theorem local_eval_pairing_ge_order_defect {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {s u : O} (hThirdDirectionNe : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : IsBoundedIntegralFiltration z R) :
    (B.val (s - u) : ℝ) * (𝔟.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * 𝔟.endomorphismRank - B.infimalLocalShearDefect 𝔟 s (2 * R)) ≤
      B.T.latticeDegree (B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))) (B.toPlaceEmbedding.centeredFiltrationLift ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with hTransportedTermDef
  set frobeniusFactorNNReal : ℝ≥0 := (w : ℝ≥0) with hNNRealValuationDef
  have hPointDifferenceNonzero := sub_ne_zero.2 hThirdDirectionNe
  have hw1 : 1 ≤ w := by
    have h := (B.mem_prime_pow_iff_le_valuation (s - u) hPointDifferenceNonzero 1).1 (by simp_all)
    exact h
  set I := B.localSubspaceOrderHom (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hpure := B.local_image_pure_and_rank_eq (𝔟.evaluationFiber (algebraMap O 𝔽 s, 1))
  have hrk : T.endomorphismRank I = 𝔟.endomorphismRank := by rw [hpure.2, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic 𝔟 hp]
  have hInvIntegrableOnIoo := hpure.1.2.1
  have hg : (toF (upperUnipotentShearMatrix u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  set translatedJetSubspace : M.Sub (Fin n) := 𝔟.jetFiber (toF (upperUnipotentShearMatrix u)) n with hTranslatedJetSubspaceDef
  have hN := SaturatedGradedFamily.jet_fiber_polynomial_map_le 𝔟 hg X n
  have hTranslatedJetRank := SaturatedGradedFamily.rank_jet_fiber 𝔟 hg n
  have hfin := finite_step_range_of_integral hz
  let U : ℕ → M.Sub Unit := fun i ↦ z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast
                                                           ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((frobeniusFactorNNReal : ℝ≥0) : ℝ) = (w : ℝ) := by simp [hNNRealValuationDef]
  set N := T.approx_tensor_pow ((R : ℝ) * (frobeniusFactorNNReal : ℝ)) (B.toPlaceEmbedding.filtrationLift (frobeniusFactorNNReal • z)).pt.1 with hDiscretizationSizeDef
  have hnq : ∀ i : ℕ, T.approx_tensor_pow ((i * w : ℕ) : ℝ) (B.localSubspaceOrderHom (U i)) ≤ N := by
    intro i
    have h' := FiniteJetPairings.shift_local_step_le_tensor_point B.toPlaceEmbedding hfin frobeniusFactorNNReal (R : ℝ) (i : ℝ)
    simpa
  set Y := T.approx_tensor_pow ((n * w : ℕ) : ℝ) (T.o.pow Unit) with hPlaceScaleFamilyDef
  have hTruncatedBoxBound : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.local_subspace_map_top] at h'
  have hTerminalRelation := B.rel_eval_add_initial_rank_le hPointDifferenceNonzero mono top hnq hN
  set localDifferenceEvalImage := B.ofComparison (homogeneousEvaluationMatrix (s - u, 1) n) (B.localSubspaceOrderHom translatedJetSubspace) with hLocalDifferenceEvalDef
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) ⊔ T.approx_tensor_pow (2 * R) I) + T.rel localDifferenceEvalImage N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := homogeneousSubstitutionMatrix !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have hLiftedTranslationMatrixEq : toF F' = homogeneousSubstitutionMatrix ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      homogeneous_substitution_matrix_map (algebraMap O 𝔽) _ e
    have hProductEstimate : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (upperUnipotentShearMatrix u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperUnipotentShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    have hChangeOfBasisEq : G'.map (homogeneousSubstitutionMatrix (toF (upperUnipotentShearMatrix u)) e) = 𝔟.b e := by
      rw [hG', hLiftedTranslationMatrixEq, SubspaceSystem.Sub.subspace_map_map_eq_mul, ← homogeneous_substitution_matrix_mul, hProductEstimate, homogeneous_substitution_matrix_one, SubspaceSystem.Sub.subspace_map_one]
    have hEventuallyLocal : homogeneousEvaluationMatrix (s - u, 1) e * F' = homogeneousEvaluationMatrix (s, 1) e := by
      rw [hF', evaluation_matrix_mul_substitution]
      congr 1
      simp
    have h2 : B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) ≤ B.ofComparison (homogeneousEvaluationMatrix (s - u, 1) e) (B.localSubspaceOrderHom G') := by
      rw [← hEventuallyLocal, ← B.local_matrix_image_comp]
      exact (B.local_image_pullback_gc _).monotone_l (B.local_matrix_image_le F' (𝔟.b e))
    have h3 := B.local_eval_le_truncated_eval_sup hPointDifferenceNonzero (le_trans (SubspaceSystem.Sub.subspace_map_mono _ (by
        rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, hChangeOfBasisEq])) (le_iSup (fun e' ↦
        ((𝔟.b e').pullbackTensorValuation (homogeneousSubstitutionMatrix (toF (upperUnipotentShearMatrix u)) e')).map (trunc 𝔽 n e')) e))
    set localPointEvalImage := B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) with hRepresentationOnFiber
    have hLocalEvalImageClosed : localPointEvalImage ∈ T.C Unit := B.iso_matrix_image_mem_closed _ _ (B.local_image_pure_and_rank_eq (𝔟.b e)).1.1
    have hShiftedSubspaceCondition : T.approx_tensor_pow ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ hTruncatedBoxBound
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]
        push_cast
        ring
      rw [hPlaceScaleFamilyDef, e1]
      exact (T.shift_le_shift_iff_closed _ hpure.1.1 T.base_pow_mem_closed).2 hInvIntegrableOnIoo
    have hSecondTriangleEstimate := FiniteJetPairings.rel_shift_mul_nat_le_mul_rel (T := T) hpure.1.1 hLocalEvalImageClosed (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := (RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _)
      _ ≤ _ := add_le_add hSecondTriangleEstimate (by
      calc _ ≤ T.rel localPointEvalImage N + T.rel (T.approx_tensor_pow ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using RelativeRankTheory.rel_sup_sup_le_add _ localPointEvalImage N _ N
        _ = T.rel localPointEvalImage N := by rw [T.rel_eq_zero_of_le hShiftedSubspaceCondition, add_zero]
        _ ≤ T.rel (localDifferenceEvalImage ⊔ Y) N := RelativeRankTheory.rel_le_rel_of_left_le _ (h2.trans h3) N
        _ ≤ T.rel localDifferenceEvalImage N + T.rel Y N := by simpa using RelativeRankTheory.rel_sup_sup_le_add _ localDifferenceEvalImage N Y N
        _ = T.rel localDifferenceEvalImage N := by rw [T.rel_eq_zero_of_le hTruncatedBoxBound, add_zero])
      _ = _ := rfl
  have hEndomorphismRankNonnegative : 0 ≤ 𝔟.endomorphismRank := by rw [← hrk]
                                                                   exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have hDifferenceValuationPos : 0 < wr := by rw [hwr]
                                              exact_mod_cast hw1
  set gradedIntersectionRank := RankedSubspaceSystem.subspaceRank (translatedJetSubspace ⊓ coordinateProduct fun j : Fin n ↦ U j) with hGradedIntersectionRankDef
  have hDifferenceEvalDefectFinite :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hTerminalRelation)
  have hNextHoldXBudgetLe : (T.rel localDifferenceEvalImage N).toReal ≤ wr * (2 * R * 𝔟.endomorphismRank - gradedIntersectionRank) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTerminalRelation
    rw [ENNReal.toReal_add hDifferenceEvalDefectFinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]
                                     push_cast
                                     ring
    rw [hTranslatedJetRank, hn'] at e2
    have h1 := le_max_left (wr * gradedIntersectionRank) 0
    have h2 : max (wr * (2 * R * 𝔟.endomorphismRank)) 0 = wr * (2 * R * 𝔟.endomorphismRank) := max_eq_left (by positivity)
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.endomorphismRank - gradedIntersectionRank)) / wr ≤ B.infimalLocalShearDefect 𝔟 s (2 * R) :=
    le_ciInf (by
    intro e
    have hm : (w : ENNReal) *
        T.rel I (B.ofComparison (homogeneousEvaluationMatrix (s, 1) e) (B.localSubspaceOrderHom (𝔟.b e)) ⊔ T.approx_tensor_pow (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by
      refine ne_top_of_le_ne_top ?_ (RelativeRankTheory.rel_le_rel_of_right_ge _ _ le_sup_right)
      have h' := FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top)
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, hDifferenceEvalDefectFinite⟩) (key e)
    rw [ENNReal.toReal_add hm hDifferenceEvalDefectFinite, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ hDifferenceValuationPos, mul_comm]
    linarith)
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.endomorphismRank - gradedIntersectionRank) + wr * B.infimalLocalShearDefect 𝔟 s (2 * R) := by
    rw [div_le_iff₀ hDifferenceValuationPos] at hτ
    linarith
  have hb : ((R : ℝ) - z.slopeMoment) * (frobeniusFactorNNReal : ℝ) * T.endomorphismRank I - (T.rel I N).toReal ≤
      T.latticeDegree I (B.toPlaceEmbedding.centeredFiltrationLift (frobeniusFactorNNReal • z)).pt.1 := FiniteJetPairings.rank_shift_sub_rel_le_centered_value B.toPlaceEmbedding hpure.1 z frobeniusFactorNNReal (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R = gradedIntersectionRank - R * 𝔟.endomorphismRank := rfl
  nlinarith

end PrimeLocalScalarExtension
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- The local order of the steps of a divisor filtration is integrable for each center and cutoff. -/
theorem integrable_local_order_step (c : FiniteGradedFamilyFiltration M) s E :
    MeasureTheory.Integrable fun a ↦ B.infimalLocalShearDefect (c.step a) s E := by
  have h := PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (fun 𝔟 ↦ B.infimalLocalShearDefect 𝔟 s E) (B.local_order_const_bot s E)
    (B.local_order_const_top s E)
  simp_all

/-- The truncated filtration pairing minus the mean correction and integrated local order is bounded above by the local pairing at the congruent point. -/
theorem truncated_pairing_sub_order_le_local (c : FiniteGradedFamilyFiltration M) {s u} (hThirdDirectionNe : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R}
    (hz : IsBoundedIntegralFiltration z R) :
    c.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * (c.evaluationFiber (algebraMap O 𝔽 s, 1)).slopeMoment -
        ∫ a, B.infimalLocalShearDefect (c.step a) s (2 * R) ≤
      B.toPlaceEmbedding.b (c.evaluationFiber (algebraMap O 𝔽 s, 1)) (B.toPlaceEmbedding.centeredFiltrationLift z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with hAffinePairDef
  have hp : p ≠ 0 := by simp_all
  have hPointDifferenceNonzero := sub_ne_zero.2 hThirdDirectionNe
  have hw1 := (B.mem_prime_pow_iff_le_valuation (s - u) hPointDifferenceNonzero 1).1 (by simpa using hP)
  set frobeniusFactorNNReal : ℝ≥0 := (B.val (s - u) : ℝ≥0) with hNNRealValuationDef
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have hDifferenceValuationPos : 0 < w := by positivity
  have hqr : ((frobeniusFactorNNReal : ℝ≥0) : ℝ) = w := by simp_all
  have hm : totalValuation (M.Sub Unit) = 1 := B.total_valuation_eq_one
  set y := c.evaluationFiber p with hy
  have hPrimaryStepRepresentation : ∀ a, y.step a = (c.step a).evaluationFiber p := by aesop
  have hCenteredTestFiniteRange : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedGradedFamily M ↦ 𝔟.evaluationFiber p) '' Set.range c.step := by
      grind
    exact (c.fin.image _).subset hsub
  set n0 := B.toPlaceEmbedding.centeredFiltrationLift (frobeniusFactorNNReal • z) with hCardNatPos
  have hEmbeddedPointDefectZero := (B.toPlaceEmbedding.centered_lift_metric_and_slope (frobeniusFactorNNReal • z) 0).2.1
  have hg : (toF (upperUnipotentShearMatrix u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  set f : SaturatedGradedFamily M → ℝ := fun 𝔟 ↦
    𝔟.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * 𝔟.endomorphismRank - B.infimalLocalShearDefect 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a ↦
      (c.step a).finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - if a < 0 then z.slopeMoment else 0 :=
    PolynomialBundleEstimates.integrable_step_sub_strict_baseline c (fun 𝔟 ↦ 𝔟.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R)
      (by simp only [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hz, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left])
      (by simp only [PolynomialBundleEstimates.const_bundle_cutoff_pairing_eq hg hz, ValuedFiltration.pairing_unit_step_top_eq_moment])
  have hI2 := ValuedFiltration.integrable_val_step_sub_strict_baseline y
  have hJointTailEstimate := B.integrable_local_order_step c s (2 * R)
  have hfeq : (fun a ↦ f (c.step a)) = fun a ↦
      ((c.step a).finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - if a < 0 then z.slopeMoment else 0) -
        z.slopeMoment * (ContinuousValuedLattice.val (y.step a) - if a < 0 then totalValuation (M.Sub Unit) else 0) -
          B.infimalLocalShearDefect (c.step a) s (2 * R) := by
    funext a
    rw [hPrimaryStepRepresentation a, RankedSubspaceSystem.lattice_val_eq_subspace_rank, SaturatedGradedFamily.rank_evaluation_fiber_eq_asymptotic _ hp, hm]
    grind
  have shift_scale_tendsto_atTop : MeasureTheory.Integrable fun a ↦
      ((c.step a).finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - if a < 0 then z.slopeMoment else 0) -
        z.slopeMoment * (ContinuousValuedLattice.val (y.step a) - if a < 0 then totalValuation (M.Sub Unit) else 0) :=
    by fun_prop
  have hIntegratedStepFormula : ∫ a, f (c.step a) =
      c.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * y.slopeMoment - ∫ a, B.infimalLocalShearDefect (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub shift_scale_tendsto_atTop hJointTailEstimate,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← ValuedFiltration.slope_moment_eq_integral_strict_center]
    rfl
  have hfint : MeasureTheory.Integrable fun a ↦ f (c.step a) := by
    rw [hfeq]
    exact shift_scale_tendsto_atTop.sub hJointTailEstimate
  have hgint : MeasureTheory.Integrable fun a ↦ B.toPlaceEmbedding.T.latticeDegree (B.toPlaceEmbedding.localSubspaceOrderHom ((c.step a).evaluationFiber p)) n0.pt.1 := by
    have h' := PolynomialBundleEstimates.integrable_step_sub_strict_baseline (r := 0) c (fun 𝔟 ↦ B.toPlaceEmbedding.T.latticeDegree (B.toPlaceEmbedding.localSubspaceOrderHom (𝔟.evaluationFiber p)) n0.pt.1)
      (by
        simp only [SaturatedGradedFamily.evaluation_fiber_const]
        rw [B.toPlaceEmbedding.local_subspace_map_bot]
        exact ClosedSubspaceSystem.lattice_degree_bot n0.pt.2)
      (by
        simp only [SaturatedGradedFamily.evaluation_fiber_const]
        rw [B.toPlaceEmbedding.local_subspace_map_top, ClosedSubspaceSystem.SaturatedLatticeEmbedding.lattice_degree_origin_eq_degree_defect n0.pt.2]
        exact hEmbeddedPointDefectZero)
    simp_all
  have hPointwiseRewrite :=
    fun a ↦ B.local_eval_pairing_ge_order_defect (c.deg a) hThirdDirectionNe hP hz
  have hmono :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint hPointwiseRewrite
  rw [MeasureTheory.integral_const_mul, hIntegratedStepFormula] at hmono
  have hby : B.toPlaceEmbedding.b y n0 = ∫ a, B.toPlaceEmbedding.T.latticeDegree (B.toPlaceEmbedding.localSubspaceOrderHom ((c.step a).evaluationFiber p)) n0.pt.1 := by
    rw [B.toPlaceEmbedding.busemann_eq_integral_on_degree_zero y hCenteredTestFiniteRange n0 hEmbeddedPointDefectZero]
    simp_rw [hPrimaryStepRepresentation]
  rw [← hby] at hmono
  have hLocalPairingCenterInvariant : ∀ n, B.toPlaceEmbedding.b y n = B.toPlaceEmbedding.b y.centerBySlopeMoment n := fun n ↦ by
    have h' := B.toPlaceEmbedding.busemann_scale_translate 1 (-y.slopeMoment) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have hReferenceCharacterization : ∀ (x : M.F) (t : ℝ≥0), B.toPlaceEmbedding.centeredFiltrationLift (t • x) = B.toPlaceEmbedding.centeredFiltrationLift (t • x.centerBySlopeMoment) := by
    intro x t
    show B.toPlaceEmbedding.filtrationLift (t • x).centerBySlopeMoment = B.toPlaceEmbedding.filtrationLift (t • x.centerBySlopeMoment).centerBySlopeMoment
    rw [ValuedFiltration.centered_filtration_smul, ValuedFiltration.centered_filtration_smul, ValuedFiltration.centered_idem hm]
  have hy0 := ValuedFiltration.centered_mean_eq_zero hm y
  have hx0 : (frobeniusFactorNNReal • z.centerBySlopeMoment).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, ValuedFiltration.centered_mean_eq_zero hm, mul_zero]
  have hLowerEndpoint : (1 : ℝ≥0) ≤ frobeniusFactorNNReal := by bound
  have hInvariantOrInverseBound := inv_le_one_of_one_le₀ hLowerEndpoint
  have hCardinalityPos := place_pairing_smul_ge_of_le_one B.toPlaceEmbedding hy0 hx0 hInvariantOrInverseBound
  have hScalarSignOrAnnihilation := ne_of_gt (lt_of_lt_of_le one_pos hLowerEndpoint)
  have hScaleGrowthBound : frobeniusFactorNNReal⁻¹ • frobeniusFactorNNReal • z.centerBySlopeMoment = z.centerBySlopeMoment := by rw [smul_smul, inv_mul_cancel₀ hScalarSignOrAnnihilation, one_smul]
  rw [hScaleGrowthBound] at hCardinalityPos
  have e1 : B.toPlaceEmbedding.b y n0 = B.toPlaceEmbedding.b y.centerBySlopeMoment (B.toPlaceEmbedding.centeredFiltrationLift (frobeniusFactorNNReal • z.centerBySlopeMoment)) := by
    grind
  have e2 : B.toPlaceEmbedding.b y (B.toPlaceEmbedding.centeredFiltrationLift z) = B.toPlaceEmbedding.b y.centerBySlopeMoment (B.toPlaceEmbedding.centeredFiltrationLift z.centerBySlopeMoment) := by
    rw [hLocalPairingCenterInvariant]
    have h' := hReferenceCharacterization z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have hCoeInvValuation : ((frobeniusFactorNNReal⁻¹ : ℝ≥0) : ℝ) = 1 / w := by simpa
  rw [hCoeInvValuation, ← e1] at hCardinalityPos
  calc _ = 1 / w * (w * (c.finiteJetPairing (toF (upperUnipotentShearMatrix u)) z R - z.slopeMoment * y.slopeMoment -
          ∫ a, B.infimalLocalShearDefect (c.step a) s (2 * R))) := by field_simp
    _ ≤ _ := by nlinarith

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
open scoped NNReal
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- The progression order sum at each divisor step is bounded by a support indicator term plus the truncated reduction order term. -/
theorem sum_step_orders_le_indicator_add {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι windowUpperNNReal) {k}
    (D : DivisorFiltrationData M k) u {q} (hq : 1 ≤ q) (R : ℕ) a :
    ∑ i : Fin q, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator 1 a +
        2 * R * Z.scalarExtensionOrderHom (D.divisorFiltration.step a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q := by
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by simp
  by_cases ha : a ∈ Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sum_progression_orders_le_jet_bound Z (D.divisorFiltration.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := proj_eval_prime_reduction_bound B.total_valuation_eq_one (D.divisorFiltration.step a)
    simp 
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have hCoordinateOrder := Z.scalar_extension_order_nonneg (D.divisorFiltration.deg a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q
    have hsum : ∑ i : Fin q, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.totalWindowRadius : ℝ)) with h1 | h1
      · rw [proj_eval_mean_defect_le D h1]
        exact Finset.sum_eq_zero fun i _ ↦ B.local_order_const_top _ _
      · rw [proj_eval_vandermonde_transfer D (by
          simp_all)]
        exact Finset.sum_eq_zero fun i _ ↦ B.local_order_const_bot _ _
    nlinarith

/-- Some point in the prime progression has integrated local order bounded by the average of the uniform progression budget. -/
theorem exists_progression_point_order_le {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal} (Z : SubspaceReduction B ι windowUpperNNReal) {k}
    (D : DivisorFiltrationData M k) u {q} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.totalWindowRadius + 2 * R * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q) / q := by
  have hScalarSignOrAnnihilation : (0 : ℝ) < q := by simpa
  have hint : ∀ i : Fin q, Integrable fun a ↦
      B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i ↦ B.integrable_local_order_step D.divisorFiltration _ _
  have hIndepXppY0 : Integrable ((Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator (1 : ℝ → ℝ)) :=
    continuous_one.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ ↦ 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator 1 a :=
    by fun_prop
  have hCoordinateOrder : Integrable fun a : ℝ ↦
      2 * (R : ℝ) * Z.scalarExtensionOrderHom (D.divisorFiltration.step a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q :=
    (Z.integrable_scalar_extension_order D.divisorFiltration _ _).const_mul _
  have hSideCondition : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hSideCondition (f := fun i : Fin q ↦
      ∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ ↦ (4 * q ^ 2 * D.totalWindowRadius + 2 * R * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hScalarSignOrAnnihilation.ne']
      exact (by
    rw [← integral_finsetSum _ fun i _ ↦ hint i]
    calc ∫ a, ∑ i : Fin q, B.infimalLocalShearDefect (D.divisorFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.totalWindowRadius : ℝ)) D.totalWindowRadius).indicator 1 a +
            2 * R * Z.scalarExtensionOrderHom (D.divisorFiltration.step a) ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ ↦ hint i) (hind.add hCoordinateOrder)
            fun a ↦ B.sum_step_orders_le_indicator_add Z D u hq R a
      _ = 4 * q ^ 2 * D.totalWindowRadius + 2 * R * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q := by
          rw [integral_add hind hCoordinateOrder, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by simp),
            SubspaceReduction.integratedReductionOrder]
          ring))
  aesop

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
end
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

theorem radial_norm_le_of_integral_filtration {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (hM : M.totalValuation = 1) {z : M.F} {R}
    (h : IsBoundedIntegralFiltration z R) : radialNorm z ≤ R := by
  have hsq := h.radial_norm_sq_eq_weighted_rank_sum
  set g : ℝ → ℝ := fun a ↦ RankedSubspaceSystem.subspaceRank (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab ↦
    RankedSubspaceSystem.strictMono_subspace_rank.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) ≤ 0 := by
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, (Finset.sum_range_reflect
      (fun i : ℕ ↦ (2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i))) (2 * R))]
      ring
    have hPointwiseTermControl : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by simp_all)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by simp_all)
      have := key (R - i) (R - (2 * R - 1 - i))
      linarith
    linarith [Finset.sum_nonpos hPointwiseTermControl]
  nlinarith

theorem centered_norm_le_of_integral {𝔽 : Type} [Field 𝔽] {M : RankedSubspaceSystem.{0} 𝔽} (hM : M.totalValuation = 1) {z : M.F} {R}
    (h : IsBoundedIntegralFiltration z R) : radialNorm z.centerBySlopeMoment ≤ R :=
  (ValuedFiltration.centered_norm_le_norm (by simpa) z).trans (radial_norm_le_of_integral_filtration hM h)

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}

theorem centered_proj_conv_norm_sq_le (hM : M.totalValuation = 1) {h : M.F} {totalWindowRadius R₀ k} (hk : 1 ≤ k) (hh : IsBoundedIntegralFiltration h totalWindowRadius)
    (hAggregateEquality : totalWindowRadius ≤ k * R₀) : dist (truncateToIntegralFiltration (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : totalValuation (M.Sub Unit) = 1 := by simpa
  have hTotalRadiusCastEqCountMulRadius : (totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast hAggregateEquality
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTruncationLimit : ((k : ℝ≥0)⁻¹ • h).truncateRange ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply ValuedFiltration.ext
    funext a
    rw [ValuedFiltration.step_truncate_range]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [ValuedFiltration.smul_filtration_step (inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)))]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have hNormalizationStep := h1
                                       push_cast at hNormalizationStep
                                       linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by simp_all
      nlinarith
  unfold truncateToIntegralFiltration
  rw [hTruncationLimit, dist_comm]
  refine (ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val one_pos _).trans ?_
  simp_all

theorem centered_proj_smul_conv_approx (hM : M.totalValuation = 1) {k} (D : DivisorFiltrationData M k) {p p'} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radialNorm (D.divisorFiltration.evaluationFiber p).centerBySlopeMoment = radialNorm (D.divisorFiltration.evaluationFiber p').centerBySlopeMoment := by
  have hm : totalValuation (M.Sub Unit) = 1 := by simpa
  have h1 := ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm (D.divisorFiltration.evaluationFiber p)
  have h2 := ValuedFiltration.centered_norm_sq_eq_sub_mean_sq hm (D.divisorFiltration.evaluationFiber p')
  rw [D.divisorFiltration.fiber_norm_eq_sqrt_integrated_meet hp, D.generated_fiber_mean_eq_sum hp] at h1
  rw [D.divisorFiltration.fiber_norm_eq_sqrt_integrated_meet hp', D.generated_fiber_mean_eq_sum hp'] at h2
  exact (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem centered_proj_conv_eval_dist_le {k : ℕ} (D : DivisorFiltrationData M k) {R₀} (hR : ∀ v, D.R v ≤ R₀) : D.totalWindowRadius ≤ k * R₀ := by
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := by bound
    _ = k * R₀ := by simp

end ShuktaAnalysis.Field
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone PolynomialFiltrations

namespace PrimeLocalScalarExtension
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} (B : PrimeLocalScalarExtension 𝔽 O M P 𝔓)

/-- For congruent points, the squared local distance between normalized centered divisor evaluations is bounded by the node radius and integrated local order. -/
theorem local_eval_dist_sq_le_order {k : ℕ} (D : DivisorFiltrationData M k) (hk : 2 ≤ k) {R₀} (hR : ∀ v, D.R v ≤ R₀) {s t}
    (hst : s ≠ t) (hP : s - t ∈ 𝔓) (ht : D.IsOffDivisor (algebraMap O 𝔽 t, 1)) :
    dist (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 t, 1)).centerBySlopeMoment))
        (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 s, 1)).centerBySlopeMoment)) ^ 2 ≤
      4 * R₀ + 2 * (∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) / k := by
  have centered_proj_conv_pairing_ge (hM : M.totalValuation = 1) {p} (hp : p ≠ 0) : radialNorm (D.divisorFiltration.evaluationFiber p).centerBySlopeMoment ≤ D.totalWindowRadius := 
    centered_norm_le_of_integral hM (D.convolution_fiber_has_integral_cutoff hp)
  have hm := B.total_valuation_eq_one
  have hm' := B.toPlaceEmbedding.total_valuation_eq_one
  have hIndexScalePositive : (0 : ℝ) < k := by positivity
  have hXiValueCondition : ((k : ℝ≥0)) ≠ 0 := by linarith
  have hGradedIndep := inv_ne_zero hXiValueCondition
  have ht' : (algebraMap O 𝔽 t, (1 : 𝔽)) ≠ 0 := by simp
  have hs' : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp
  have hz : IsBoundedIntegralFiltration (truncateToIntegralFiltration (R₀ + 1) ((k : ℝ≥0)⁻¹ • D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 t, 1))) (R₀ + 1) :=
    truncate_to_integral_is_bounded (R₀ + 1) _
  have htc := B.truncated_pairing_sub_order_le_local D.divisorFiltration hst hP hz
  rw [D.generated_fiber_mean_eq_sum hs'] at htc
  have hMatrixDetNeZero : (toF (upperUnipotentShearMatrix t) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  have hSlopeFamilyProperties : (-(toF (upperUnipotentShearMatrix t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1, (toF (upperUnipotentShearMatrix t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) =
      (algebraMap O 𝔽 t, (1 : 𝔽)) := by
    simp [upperUnipotentShearMatrix]
  have hoff : D.IsOffDivisor (-(toF (upperUnipotentShearMatrix t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 1,
      (toF (upperUnipotentShearMatrix t) : Matrix (Fin 2) (Fin 2) 𝔽) 0 0) := by simp_all
  have hct := centeredFiberComparison hm D hk (toF (upperUnipotentShearMatrix t)) hMatrixDetNeZero hoff (k : ℝ≥0) (by simp) hXiValueCondition _ (R₀ + 1) hz
  dsimp only at hct
  rw [hSlopeFamilyProperties, ← D.generated_fiber_eq_of_avoids_nodes ht] at hct
  have hOtherIndexRelation := centered_proj_conv_pairing_ge hm ht'
  have hJointLawPreserved := centered_proj_smul_conv_approx hm D hs' ht'
  have node_prime_approx := D.convolution_fiber_has_integral_cutoff ht'
  generalize D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 t, 1) = comparisonTerm at hz htc hct hOtherIndexRelation hJointLawPreserved node_prime_approx ⊢
  generalize D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 s, 1) = hIndexedEvaluation at htc hJointLawPreserved ⊢
  generalize hConstructedFiltrationDef : truncateToIntegralFiltration (R₀ + 1) ((k : ℝ≥0)⁻¹ • comparisonTerm) = z at hz htc hct
  generalize hAuxQuantityDef : (∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at htc ⊢
  set v := B.toPlaceEmbedding with statusFlagWeight
  have hNormalizedFirstMeanZero : ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, ValuedFiltration.centered_mean_eq_zero hm', mul_zero]
  have hNormalizedSecondMeanZero : ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, ValuedFiltration.centered_mean_eq_zero hm', mul_zero]
  have hδ : dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) ≤ 1 := by
    rw [← centered_proj_smul_of_ne_zero hGradedIndep comparisonTerm, ← hConstructedFiltrationDef]
    exact (ValuedFiltration.centered_dist_le_dist hm' _ _).trans (centered_proj_conv_norm_sq_le hm (by omega) node_prime_approx (centered_proj_conv_eval_dist_le D hR))
  have total_error_nonneg : 0 ≤ dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := dist_nonneg
  have hr : radialNorm ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * k = radialNorm comparisonTerm.centerBySlopeMoment := by
    rw [radial_norm_smul]
    push_cast
    field_simp
  have hrs : radialNorm ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) = radialNorm ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := by
    rw [radial_norm_smul, radial_norm_smul, hJointLawPreserved]
  have hr0 : 0 ≤ radialNorm ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := radial_norm_nonneg _
  have hrR : radialNorm ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) ≤ R₀ := by
    have h2 : (D.totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast centered_proj_conv_eval_dist_le D hR
    nlinarith
  generalize radiusOrDecayDef : radialNorm ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) = r at hr hrs hr0 hrR
  have hFiberComparison : (k : ℝ) * r ^ 2 - dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * ((k : ℝ) * r) - I ≤ v.b hIndexedEvaluation (v.centeredFiltrationLift z) := by
    rw [← hr] at hct
    push_cast at hct
    have e : (r * k) ^ 2 / k = k * r ^ 2 := by field_simp
    linarith
  have hb : ∀ n, v.b ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) n = (k : ℝ)⁻¹ * v.b hIndexedEvaluation n := by
    intro n
    rw [← centered_proj_smul_of_ne_zero hGradedIndep hIndexedEvaluation]
    show v.b (((k : ℝ≥0)⁻¹ • hIndexedEvaluation).translateLevels (-((k : ℝ≥0)⁻¹ • hIndexedEvaluation).slopeMoment)) n = _
    rw [v.busemann_scale_translate]
    simp
  have hRelativeRankComparison : r ^ 2 - dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * r - I / k ≤
      v.b ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) (v.centeredFiltrationLift z) := by
    have : r ^ 2 - dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * r - I / k =
        (k : ℝ)⁻¹ * ((k : ℝ) * r ^ 2 - dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * ((k : ℝ) * r) - I) := by
      field_simp
    simp_all
  have hSecondMembership := (v.centered_lift_metric_and_slope z z).2.1
  have hvt := (v.centered_lift_metric_and_slope ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) 0).2.1
  have hν : dist (v.centeredFiltrationLift z) (v.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment)) ≤ dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := by
    have := (v.centered_lift_metric_and_slope z ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment)).1
    rwa [center_eq_self_of_slope_moment_zero hNormalizedFirstMeanZero] at this
  have hNormalizedApproximationBound : v.b ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) (v.centeredFiltrationLift z) - v.b ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) (v.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment)) ≤
      r * dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := by
    have h := abs_lift_pairing_error_le v hNormalizedSecondMeanZero hSecondMembership hvt
    rw [hrs] at h
    calc _ ≤ r * dist (v.centeredFiltrationLift z) (v.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment)) := by grind
      _ ≤ r * dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) := mul_le_mul_of_nonneg_left hν hr0
  have hLocalSelfPairingBound := (v.centered_lift_pairing_and_dist_bounds ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment) ((k : ℝ≥0)⁻¹ • hIndexedEvaluation.centerBySlopeMoment)).2 _ hvt
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hNormalizedFirstMeanZero, center_eq_self_of_slope_moment_zero hNormalizedSecondMeanZero, hrs, radiusOrDecayDef] at hLocalSelfPairingBound
  have hδr : dist z.centerBySlopeMoment ((k : ℝ≥0)⁻¹ • comparisonTerm.centerBySlopeMoment) * r ≤ R₀ := by nlinarith
  grind

theorem local_order_always_nonneg (𝔟 : SaturatedGradedFamily M) s E : 0 ≤ B.infimalLocalShearDefect 𝔟 s E :=
  Real.iInf_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- At congruent off-node points, the squared local distance between normalized centered evaluations is bounded by the truncation depth, node radius, and integrated reduction order. -/
theorem local_eval_dist_sq_le_jet_order {ι : O →+* primeFieldAlgClosure P} {windowUpperNNReal : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)} (Z : SubspaceReduction B ι windowUpperNNReal) {k} (D : DivisorFiltrationData M k)
    (hk : 2 ≤ k) {R₀} (hR : ∀ v, D.R v ≤ R₀) {q} (hq : 1 ≤ q) {u u'} (hPointDifferenceInPrime : u - u' ∈ 𝔓)
    (hu : D.IsOffDivisor (algebraMap O 𝔽 u, 1)) (hu' : D.IsOffDivisor (algebraMap O 𝔽 u', 1)) :
    dist (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u, 1)).centerBySlopeMoment))
        (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u', 1)).centerBySlopeMoment)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.exists_progression_point_order_le Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set pointReductionOrder : ℝ := Z.integratedReductionOrder D.divisorFiltration ((ι u : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) q with hPointReductionOrderDef
  set I : ℝ := ∫ a, B.infimalLocalShearDefect (D.divisorFiltration.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set EncodedInteraction : ℝ := (4 * q ^ 2 * D.totalWindowRadius + 2 * ((R₀ + 1 : ℕ) : ℝ) * pointReductionOrder) / q with hComparisonWitness
  set S : ℝ := 4 * R₀ + 2 * EncodedInteraction / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a ↦ B.local_order_always_nonneg _ _ _
  have hIndexScalePositive : (0 : ℝ) < k := by positivity
  have hModulusPositive : (0 : ℝ) < q := by simpa
  have hS0 : 0 ≤ S := by
    have := le_trans hI0 hi
    positivity
  have hPrimeMembershipOrSizeBound : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    simp
  have side : ∀ t : O, s - t ∈ 𝔓 → D.IsOffDivisor (algebraMap O 𝔽 t, 1) →
      dist (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 t, 1)).centerBySlopeMoment))
        (B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 s, 1)).centerBySlopeMoment)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · simp_all
    · refine le_trans (B.local_eval_dist_sq_le_order D hk hR hst hP ht) ?_
      bound
  have h1 := side u (by rw [hs]
                        simpa using Ideal.mul_mem_right _ _ hPrimeMembershipOrSizeBound) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by ring
    rw [this]
    exact Ideal.add_mem _ hPointDifferenceInPrime (Ideal.mul_mem_right _ _ hPrimeMembershipOrSizeBound)) hu'
  set firstLocalEvalPoint := B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u, 1)).centerBySlopeMoment)
  set secondLocalEvalPoint := B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 u', 1)).centerBySlopeMoment)
  set xs := B.toPlaceEmbedding.centeredFiltrationLift ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (algebraMap O 𝔽 s, 1)).centerBySlopeMoment)
  have hDistanceComparison : dist firstLocalEvalPoint secondLocalEvalPoint ≤ dist firstLocalEvalPoint xs + dist secondLocalEvalPoint xs := by
    simpa [dist_comm xs secondLocalEvalPoint] using dist_triangle firstLocalEvalPoint xs secondLocalEvalPoint
  have hsq : dist firstLocalEvalPoint secondLocalEvalPoint ^ 2 ≤ 4 * S := by
    have h0 := dist_nonneg (x := firstLocalEvalPoint) (y := secondLocalEvalPoint)
    nlinarith [sq_nonneg (dist firstLocalEvalPoint xs - dist secondLocalEvalPoint xs)]
  refine le_trans hsq ?_
  have hAggregateEquality : (D.totalWindowRadius : ℝ) ≤ k * R₀ := by exact_mod_cast centered_proj_conv_eval_dist_le D hR
  have hsplit : 2 * EncodedInteraction / k = 8 * q * D.totalWindowRadius / k + 4 * (R₀ + 1) * pointReductionOrder / (q * k) := by
    grind
  have hPositiveMargin : 8 * q * (D.totalWindowRadius : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ hIndexScalePositive]
    nlinarith
  linarith

end PrimeLocalScalarExtension
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearCongruenceBounds

theorem amplified_error_le_scale_budget {β T R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hk : T ^ 60 ≤ k)
    (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀) (hR0LeThreeBetaTPow6 : R₀ ≤ 3 * β * T ^ 6)
    (hOrderControl : 0 ≤ Ord) (hOrderLeBetaSqPow40 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (β / T ^ 9) + √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have hTargetNonzero : 0 < T := by linarith
  have hSummationOrLowerBound : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, hFirstTermDef⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← hFirstTermDef] at hq hq'
  have hBetaEqScaledDepth : β = B * T ^ 10 := by grind
  clear hFirstTermDef
  subst hBetaEqScaledDepth
  have hDepthGeScalePow190 : T ^ 190 ≤ B := by
    nlinarith
  have hB := le_trans hT (le_trans (le_self_pow₀ hSummationOrLowerBound (by norm_num)) hDepthGeScalePow190)
  have hB0 : 0 < B := by linarith
  have hIndexPos := lt_of_lt_of_le (by positivity) hk
  have hScalarSignOrAnnihilation : (0 : ℝ) < q := by linarith
  have hQMulKPos := mul_pos hScalarSignOrAnnihilation hIndexPos
  have hOrderRatioLeDepth : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ hQMulKPos]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := hOrderLeBetaSqPow40
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := by bound
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    linarith
  have hMajorantConstantLower : 1 ≤ B * T ^ 16 := by bound
  have hUpperEndpoint : (q : ℝ) ≤ 2 * B := by linarith
  have t1 := mul_le_mul hUpperEndpoint hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    nlinarith
  have hSecondTriangleEstimate : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    nlinarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have hBudgetSlack : 0 ≤ B * (B * T ^ 16) := by positivity
  have hTorsionOrPointwiseSum : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    grind
  have hS :=
    (Real.sqrt_le_left (by positivity)).mpr hTorsionOrPointwiseSum
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    field_simp
  have hBetaOverPowNineEq : B * T ^ 10 / T ^ 9 = B * T := by
    field_simp
  have h1 : B * T ≤ B * T ^ 8 := by
    bound
  have hArithmeticRewrite : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have hPositiveMargin : 0 ≤ B * T ^ 8 := by positivity
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearCongruenceBounds
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {σ : Type}


theorem box_fold_fixed_by_partition {Γ : Type} (Z : DigitSampleSpace → Γ) (u : σ → h.W.M.F) (l : List σ) (hu : ∀ j ∈ l, IsFixedOverVariable Z (u j)) :
    IsFixedOverVariable Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (fixed_over_variable_is_closed_cone Z).1.zero
  | cons j l ih =>
    exact (fixed_over_variable_is_closed_cone Z).1.box _ (hu j (by simp)) _ (ih fun k hk ↦ hu k (by simp_all))

theorem admissible_box_fold (u : σ → h.W.M.F) (hu : ∀ j, IsNonpositiveOnFixedPoints (u j)) (l : List σ) :
    IsNonpositiveOnFixedPoints ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp [IsNonpositiveOnFixedPoints]
  | cons j l ih =>
    exact h.replication_bound_smul_box.2.1 _ _ (hu j) ih

theorem fixed_by_coord_partition_mono {I K : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOverVariable (restrictDigitCoordinates I) x) (hIK : I ⊆ K) : IsFixedOverVariable (restrictDigitCoordinates K) x :=
  hx.mono (DigitProjectionLemmas.determined_by_restrict_of_depends_on ((DigitProjectionLemmas.depends_on_restrict_digit_coordinates I).mono (by simp_all)))

variable [DecidableEq σ]

theorem local_pairing_le_box_fold_of_zero (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {y : h.W.M.F} (hy : y.slopeMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset RichIndex) (hu : ∀ j, IsFiniteSupportFiltrationImage h (u j)) (huf : ∀ j, IsFixedOverVariable (restrictDigitCoordinates (I j)) (u j))
    (hu0 : ∀ j, IsNonpositiveOnFixedPoints (u j)) (S : Set σ) (hOtherBlockPairingsZero : ∀ j ∈ S, conePairing y (u j) = 0) :
    ∀ (l : List σ) (K : Finset RichIndex) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b ↦ Disjoint (I a) (I b)) → IsFixedOverVariable (restrictDigitCoordinates K) x → IsNonpositiveOnFixedPoints x →
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift x) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.extended_filtered_system_is_dense
  induction l with
  | nil => simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp 
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk ↦ hK k (by simp [List.mem_toFinset.mp hk])⟩
    have hIndependentBoxRearrange := (box_dist_assoc_of_indep (indep_coord_partitions_of_disjoint hKM) hx0 hx (fixed_by_coord_partition_mono (huf j) Finset.subset_union_left) (box_fold_fixed_by_partition _ u l fun k hk ↦ fixed_by_coord_partition_mono (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right))).2
    rw [hIndependentBoxRearrange]
    obtain ⟨a, hFirstConstraint, hSecondConstraint⟩ := hu j
    have hCurrentBlockDisjoint := (hK j (by simp)).symm
    have hoff := place_pairing_of_independent_inputs hI p (indep_coord_partitions_of_disjoint hCurrentBlockDisjoint) hFirstConstraint (by simp_all) hx hx0.slopeMoment hy
    rw [hSecondConstraint, hOtherBlockPairingsZero j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk ↦ hS k (by simp_all))
      (fun k hk ↦ Finset.disjoint_union_left.mpr ⟨hK k (by simp_all), hp.1 k hk⟩) hp.2
      ((fixed_over_variable_is_closed_cone _).1.box _ (fixed_by_coord_partition_mono hx Finset.subset_union_left) _
        (fixed_by_coord_partition_mono (huf j) Finset.subset_union_right)) (h.replication_bound_smul_box.2.1 _ _ hx0 (hu0 j)))

theorem local_pairing_le_add_other_blocks (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {y : h.W.M.F} (hy : y.slopeMoment = 0) (u : σ → h.W.M.F)
    (I : σ → Finset RichIndex) (hu : ∀ j, IsFiniteSupportFiltrationImage h (u j)) (huf : ∀ j, IsFixedOverVariable (restrictDigitCoordinates (I j)) (u j))
    (hu0 : ∀ j, IsNonpositiveOnFixedPoints (u j)) (i : σ) (hOtherBlockPairingsZero : ∀ j, j ≠ i → conePairing y (u j) = 0) (J : Finset RichIndex) (ρ : h.W.M.F)
    (hρ : IsFixedOverVariable (restrictDigitCoordinates J) ρ) (hRhoNonneg : IsNonpositiveOnFixedPoints ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b ↦ Disjoint (I a) (I b)) →
      (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (u i ⊞₂ ρ)) ≤
        (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  haveI := h.toExt.extended_filtered_system_is_dense
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hi hnd shift_scale_tendsto_atTop hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hOffsetSupportDisjointUnion : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk ↦ shift_scale_tendsto_atTop k (by simp_all)
    have hjl :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk ↦ hp.1 k (List.mem_toFinset.mp hk)
    have hUnionCardLe := shift_scale_tendsto_atTop j (by simp)
    have hFloorLeScaledBeta :=
      box_fold_fixed_by_partition _ u l fun k hk ↦ fixed_by_coord_partition_mono (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := admissible_box_fold u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM := Finset.disjoint_union_right.mpr ⟨hUnionCardLe, hOffsetSupportDisjointUnion⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := cone_box_comm _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (box_dist_assoc_of_indep (indep_coord_partitions_of_disjoint hM) hRhoNonneg hρ (fixed_by_coord_partition_mono (huf j) Finset.subset_union_left)
              (fixed_by_coord_partition_mono hFloorLeScaledBeta Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [cone_box_comm ρ (u j)]
      rw [he]
      exact local_pairing_le_box_fold_of_zero hI p hy u I hu huf hu0 {k | k ≠ j} (fun k hk ↦ hOtherBlockPairingsZero k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk ↦ by aesop)
        (fun k hk ↦ Finset.disjoint_union_left.mpr ⟨hp.1 k hk, shift_scale_tendsto_atTop k (by simp [hk])⟩) hp.2
        ((fixed_over_variable_is_closed_cone _).1.box _ (fixed_by_coord_partition_mono (huf j) Finset.subset_union_left) _
          (fixed_by_coord_partition_mono hρ Finset.subset_union_right)) (h.replication_bound_smul_box.2.1 _ _ (hu0 j) hRhoNonneg)
    · have hM := Finset.disjoint_union_right.mpr ⟨hOffsetSupportDisjointUnion, hUnionCardLe⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [cone_box_comm _ ρ, cone_box_comm (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (box_dist_assoc_of_indep (indep_coord_partitions_of_disjoint hM) hRhoNonneg hρ (fixed_by_coord_partition_mono hFloorLeScaledBeta Finset.subset_union_left)
              (fixed_by_coord_partition_mono (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [cone_box_comm ρ]
      obtain ⟨a, hFirstConstraint, hSecondConstraint⟩ := hu j
      have hCurrentBlockDisjoint := Finset.disjoint_union_right.mpr ⟨hjl, hUnionCardLe.symm⟩
      have hoff := place_pairing_of_independent_inputs hI p (indep_coord_partitions_of_disjoint hCurrentBlockDisjoint) hFirstConstraint (by simp_all)
        ((fixed_over_variable_is_closed_cone _).1.box _ (fixed_by_coord_partition_mono hFloorLeScaledBeta Finset.subset_union_left) _ (fixed_by_coord_partition_mono hρ Finset.subset_union_right))
        (h.replication_bound_smul_box.2.1 _ _ hF0 hRhoNonneg).slopeMoment hy
      grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L}

/-- Adding an independent weighted partition filtration cannot increase the local pairing of admissible filtrations fixed by the original partition. -/
theorem local_pairing_box_indep_le (hI : HasIsometricPartitionEmbedding h) (p : LiftedFiltration L) {Γ Δ} [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E)
    {Z : DigitSampleSpace → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : IsFixedOverVariable Z q) (hScalarSignOrAnnihilation : IsNonpositiveOnFixedPoints q) (hy : IsFixedOverVariable Z y)
    (hy0 : IsNonpositiveOnFixedPoints y) (t : ℝ≥0) :
    (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift (q ⊞₂ t • kernelPartitionFiltration h.W E)) ≤ (h.toPlaceEmbedding p).b y ((h.toPlaceEmbedding p).centeredFiltrationLift q) := by
  classical
  haveI := Ext.extended_filtered_system_is_dense h.toExt
  obtain ⟨B, hFactorBoundCond, hIndependentLiftSpecification⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE hi
  have hFE : kernelPartitionFiltration h.W E = B.top h.W := by
    unfold kernelPartitionFiltration DigitBlock.top
    rw [hFactorBoundCond]
  rw [hFE]
  have hcone := Ext.replication_bound_smul_box h.toExt
  have hBlockTopAdmissible := (B.replication_bound (W := h.W)).1
  have hBlockOppositeAdmissible := (B.replication_bound (W := h.W)).2
  set 𝒦 : Set h.W.M.F := {x | IsNonpositiveOnFixedPoints x ∧ B.IsFinitelySupportedSubspace x}
  have hCone : IsBoxCone 𝒦 := by
    refine ⟨⟨(by
    simp [IsNonpositiveOnFixedPoints]), (block_fixed_set_is_closed_cone (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (block_fixed_set_is_closed_cone (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (block_fixed_set_is_closed_cone (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have hConeElementsAdmissibleSupported : ∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ B.IsFinitelySupportedSubspace x := by aesop
  have hTopMomentZero := hBlockTopAdmissible.slopeMoment
  have hNegatedTopMomentZero := hBlockOppositeAdmissible.slopeMoment
  have hScaledTopInCone := hCone.smul t _ ⟨hBlockTopAdmissible, (DigitBlock.finitely_supported_top (W := h.W) B).1⟩
  have hScaledOppositeInCone := hCone.smul t _ ⟨hBlockOppositeAdmissible, (DigitBlock.finitely_supported_top (W := h.W) B).2⟩
  have hReductionPointAdmissible := IsFixedOverVariable.complCoordPartition hq hIndependentLiftSpecification
  have hZeroAwayFromBlock : B.IsOffDivisor h.W (0 : h.W.M.F) := IsFixedOverVariable.complCoordPartition ((fixed_over_variable_is_closed_cone Z).1.zero) hIndependentLiftSpecification
  have hShearedFiltrationOffBlock := IsFixedOverVariable.complCoordPartition hy hIndependentLiftSpecification
  have hProductEstimate := box_product_identities_of_cone hCone hConeElementsAdmissibleSupported hScaledTopInCone hScaledOppositeInCone hReductionPointAdmissible hZeroAwayFromBlock
  have hTopBoxProductIdentities := box_product_identities_of_cone hCone hConeElementsAdmissibleSupported hScaledTopInCone hScaledTopInCone hReductionPointAdmissible hZeroAwayFromBlock
  have hnt := FiniteDigitModels.block_complement_box_top_zero (W := h.W) B
  have hsq : radialNorm (B.negateInput h.W) ^ 2 + radialNorm (B.top h.W) ^ 2 + 2 * conePairing (B.negateInput h.W) (B.top h.W) = 0 := by
    rw [← radial_norm_sq_box, hnt, radial_norm_zero]
    ring
  have hOppositeTopPairingAbs : |conePairing (B.negateInput h.W) (B.top h.W)| ≤ radialNorm (B.negateInput h.W) * radialNorm (B.top h.W) := abs_cone_pairing_le_mul_norm _ _
  have hnn : radialNorm (B.negateInput h.W) = radialNorm (B.top h.W) := by
    have hDepthLeOutside : -(radialNorm (B.negateInput h.W) * radialNorm (B.top h.W)) ≤ conePairing (B.negateInput h.W) (B.top h.W) := by
      linarith [neg_abs_le (conePairing (B.negateInput h.W) (B.top h.W))]
    nlinarith
  have hOppositePairingEqNegNormSq : conePairing (B.top h.W) (B.negateInput h.W) = -radialNorm (B.top h.W) ^ 2 := by
    rw [hnn] at hsq
    rw [cone_pairing_comm]
    linarith
  have hsum : t • B.negateInput h.W ⊞₂ t • B.top h.W = 0 := by rw [← smul_box_distrib, hnt, smul_cone_origin]
  have hx0 : (q ⊞₂ t • B.top h.W).slopeMoment = 0 := by
    rw [ValuedFiltration.slope_moment_box_add, hScalarSignOrAnnihilation.slopeMoment, ValuedFiltration.slope_moment_smul, hTopMomentZero]
    ring
  have hu0 : (t • B.negateInput h.W).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hNegatedTopMomentZero, mul_zero]
  have hNonzeroOrCentered : (t • B.top h.W).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hTopMomentZero, mul_zero]
  have hOtherBlockPairingsZero : conePairing y (t • B.negateInput h.W) = 0 := by
    rw [cone_pairing_comm]
    exact pairing_block_away_eq_zero hScaledOppositeInCone.1 hScaledOppositeInCone.2 hShearedFiltrationOffBlock
  have hChangeOfBasisEq : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.negateInput h.W = q := by
    have := hProductEstimate.2.2
    rw [box_zero_right, box_zero_right] at this
    rw [cone_box_comm q, this, cone_box_comm (t • B.top h.W), hsum, box_zero_left]
  have key := centered_lift_pairing_bound (h.toPlaceEmbedding p) hx0 hu0 hNonzeroOrCentered hy0.slopeMoment hsum (by
    intro c
    have hR : (c : ℝ) * dist (t • B.negateInput h.W) (t • B.top h.W) =
        dist ((c * t) • B.negateInput h.W) ((c * t) • B.top h.W) := by
      rw [dist_scale_cone_points, dist_scale_cone_points, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, zero_smul', zero_smul', dist_self, dist_self]
    · have hVarPos := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt := kernel_partition_admissible_of_local hE.1
      have hxn := (digit_complement_input_admissible B.I).move B.g.2
      have hBlockTopPartitionFormula : B.top h.W = h.W.F (IndexedPartitionFiltration.F (Setoid.ker E)) := by
        unfold DigitBlock.top
        rw [hFactorBoundCond]
      have hBlockOppositeStepFormula : B.negateInput h.W = h.W.F ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I).move B.g.1) := by
        unfold DigitBlock.negateInput digitSupportComplement
        rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.act_on_realized_test_function _ _ (digit_complement_input_admissible B.I)]
      obtain ⟨HasFiniteSupportBound, hIn⟩ := hxn
      obtain ⟨PairingSlotIndex, hCoordinateCardBudget⟩ := hxt
      have hpn : (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I).move B.g.1).scaleFiltration ((c * t : ℝ≥0) : ℝ)).HasFiniteFiltrationSupport := ⟨HasFiniteSupportBound, hIn.scaleFiltration hVarPos⟩
      have hPointwiseRewrite : ((IndexedPartitionFiltration.F (Setoid.ker E)).scaleFiltration ((c * t : ℝ≥0) : ℝ)).HasFiniteFiltrationSupport := ⟨PairingSlotIndex, hCoordinateCardBudget.scaleFiltration hVarPos⟩
      have hsn : (c * t) • B.negateInput h.W = h.W.F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I).move B.g.1).scaleFiltration ((c * t : ℝ≥0) : ℝ)) := by
        rw [hBlockOppositeStepFormula, h.W.scale (c * t) _ ha ⟨HasFiniteSupportBound, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((IndexedPartitionFiltration.F (Setoid.ker E)).scaleFiltration ((c * t : ℝ≥0) : ℝ)) := by
        rw [hBlockTopPartitionFormula, h.W.scale (c * t) _ ha ⟨PairingSlotIndex, hCoordinateCardBudget⟩]
      have hm1 : ((c * t) • B.negateInput h.W).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hNegatedTopMomentZero, mul_zero]
      have hComparisonInequality : ((c * t) • B.top h.W).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hTopMomentZero, mul_zero]
      have key := hI p _ _ hpn hPointwiseRewrite
      rw [← hsn, ← hst, center_eq_self_of_slope_moment_zero hm1, center_eq_self_of_slope_moment_zero hComparisonInequality] at key
      exact key) (by
    have e1 : conePairing (q ⊞₂ t • B.top h.W) (t • B.negateInput h.W) = conePairing (t • B.top h.W) (t • B.negateInput h.W) + conePairing q 0 := by
      rw [cone_box_comm q, ← hProductEstimate.2.1, box_zero_right]
    have e2 : conePairing (q ⊞₂ t • B.top h.W) (t • B.top h.W) = conePairing (t • B.top h.W) (t • B.top h.W) + conePairing q 0 := by
      rw [cone_box_comm q, ← hTopBoxProductIdentities.2.1, box_zero_right]
    have e0 : conePairing q (0 : h.W.M.F) = 0 := by
      have := cone_pairing_smul_smul (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, zero_smul'] at this
      rw [this]
      simp
    rw [e1, e2, e0, cone_pairing_smul_smul, cone_pairing_smul_smul, hOppositePairingEqNegNormSq, cone_pairing_self]
    ring)
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

/-- Splicing independent paired partitions gives the box sum of the two separate splices with the same weights. -/
theorem splice_joint_eq_box_of_indep {h : NumberFieldLocalShuktaData L} {Δ : ι → Type} (Z : ∀ j, DigitSampleSpace → Γ j) (Z' : ∀ j, DigitSampleSpace → Δ j)
    (hP : IsIndependentDigitFamily fun j ↦ commonRefinement (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) t :
    spliceConfig h.W (fun j ↦ commonRefinement (Z j) (Z' j)) t = spliceConfig h.W Z t ⊞₂ spliceConfig h.W Z' t := by
  classical
  haveI := h.toExt.extended_filtered_system_is_dense
  have hc := Ext.replication_bound_smul_box h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y ↦ Sum.rec (motive := fun _ ↦ h.W.M.F)
    (fun j ↦ t j • kernelPartitionFiltration h.W (Z j)) (fun j ↦ t j • kernelPartitionFiltration h.W (Z' j)) y
  have hx : ∀ y, IsNonpositiveOnFixedPoints (x y) ∧ IsFixedOverVariable (Sum.rec (motive := fun x ↦ DigitSampleSpace → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (admissible_realization_replication_bound (kernel_partition_admissible_of_local (hi j).1)), (fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (admissible_realization_replication_bound (kernel_partition_admissible_of_local (hi j).2.1)), (fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer (hi j).2.1)⟩
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family (jointly_indep_sum_of_pairs hP hi) hx
  refine Eq.trans ?_ (hCone.finset_box_fold_pointwise_box (s := Finset.univ) (fun j _ ↦ hmem (Sum.inl j)) (fun j _ ↦ hmem (Sum.inr j)))
  refine finset_box_fold_congr_on fun j _ ↦ ?_
  rw [(partition_joint_eq_box_of_indep (hi j)).1, smul_box_distrib]

theorem bounded_splice_of_indep_family {h : NumberFieldLocalShuktaData L} (Z : ∀ j, DigitSampleSpace → Γ j) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) t :
    IsFiniteSupportFiltrationImage h (spliceConfig h.W Z t) := by
  classical
  obtain ⟨g, I, hI, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hConjugatedMem : g • spliceConfig h.W Z t = spliceConfig h.W (fun j ↦ renameDigits g (Z j)) t := by
    unfold spliceConfig
    rw [smul_finset_box_fold]
    refine finset_box_fold_congr_on fun j _ ↦ ?_
    rw [action_commutes_with_weight_smul, smul_partitionFiltration g (integerNodeProjectiveConv.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : IndexedPartitionFiltration RichIndex) (J : Finset RichIndex), p.IsSupportedFiltration J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j ↦ t j • kernelPartitionFiltration h.W (renameDigits g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨IndexedPartitionFiltration.inducedConstruction, ∅, IndexedPartitionFiltration.isSupported_zeroFiltration, fun _ _ ↦ Finset.disjoint_empty_left _, h.W.realization_zero_test_function⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, shift_scale_tendsto_atTop, hProjectionFixedByJoint⟩ := ih (List.nodup_cons.1 hnd).2
      have ha := (List.nodup_cons.1 hnd).1
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, (by simp_all), ?_⟩
        simp_all
      · have hon :=
          IndexedPartitionFiltration.isSupported_stepFiltration (depends_on_iff_kernel_support.1 (hRenamedCoordinateSupport a))
        have hTestScalarRealPos : (0 : ℝ) < t a := by positivity
        have hCardinalityPos := hon.scaleFiltration hTestScalarRealPos
        have hd := (shift_scale_tendsto_atTop a ha).symm
        refine ⟨((IndexedPartitionFiltration.F (Setoid.ker (renameDigits g (Z a)))).scaleFiltration (t a)).add p, I a ∪ J, hCardinalityPos.add hp hd, ?_, ?_⟩
        · aesop
        · rw [h.W.add _ _ _ _ hCardinalityPos hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, hProjectionFixedByJoint,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hProjectionFixedByJoint⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hPrimeScaledLevelCondition : p.HasFiniteFiltrationSupport := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, hPrimeScaledLevelCondition.move (g⁻¹).2, ?_⟩
  rw [← smul_realization_eq_realization_move (W := h.W) g⁻¹ hPrimeScaledLevelCondition, hProjectionFixedByJoint]
  have : spliceConfig h.W (fun j ↦ renameDigits g (Z j)) t =
      (Finset.univ.toList.map fun j ↦ t j • kernelPartitionFiltration h.W (renameDigits g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← hConjugatedMem, inv_smul_smul]

end

variable {h : NumberFieldLocalShuktaData L}

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
