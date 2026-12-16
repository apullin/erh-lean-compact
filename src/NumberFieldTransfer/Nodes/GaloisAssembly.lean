module

public import NumberFieldTransfer.Nodes.RandomTupleMixing
import Amplification.Galois.TwistedCarryCoupling
public import NumberFieldTransfer.Nodes.FiniteAndInfinitePairings
import NumberFieldTransfer.Scalars.PrimeComponents
import DigitFiltration.Fourier.ShiftEnergy
import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Lifts.ResidueTowerPairings
public import Amplification.Projective.DerivativeLowerBounds
import NumberFieldTransfer.Sampling.BasisResidueDecoding
import Amplification.Galois.StepTruncationTransfer
import NumberFieldTransfer.Filtrations.RationalBoxApproximation
import DigitFiltration.Assembly.FractionalSteps
import Amplification.Windows.InterpolationScales
import Amplification.Theta.ProfileInterlacing
import DigitFiltration.Shears.PrimeLocalCoordinates
import DigitFiltration.Lifts.PlaneWindowEstimates
import DigitFiltration.Profiles.CombinationCores
import Filtration.Valued.StepComparisons
import PolynomialFiltration.GeneratedPairings
public import Amplification.Galois.TiledProfileAssembly

/-! Assembles integral Galois node data and obtains convolution norm, projective derivative, and interpolation pairing bounds. -/

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone PolynomialFiltrations Finset Function

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvNormLowerHelpers

private theorem int_node_matrix_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 :=
  GaloisShearLifts.int_node_matrix_entry_bound ..

private theorem house_int_cast_natAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) :=
  GaloisShearLifts.house_int_cast_natAbs x

/-- Packages integer node matrices and a projective node family into integral node data. -/
private def mkBaseIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := int_node_matrix_entry_bound (L := L) (cN v) i l
    rw [hx, house_int_cast_natAbs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end ConvNormLowerHelpers

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical ConvNormLowerHelpers GaloisShearLifts in
/-- Lower-bounds the squared radial norm of the projective convolution at (0, 1) in terms of the profile L2 energy and gap. -/
theorem node_conv_eval_norm_sq_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    (k : ℝ) ^ 2 * sumLogSelfPairing n b - 2 * k * profileDiffIntegralSum n (b (none, indexedStep)) (b (some (.inr j), indexedStep)) -
        globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  have := (node_filtration_norm_le_profile_l2 hI).2.1
  cases hI
  rename_i hT hlog hcard hb hm hmax _ hcut hsupp hprime hint hk hgap _ _
    hw hconst hres _ _ _ _ hneg _ hinj hmat hrad hfin hdeg happ heps hL
  generalize hX : (_ : ℝ) * _ = X at hL
  -- Choose one prime satisfying injectivity, approximation and comparison together.
  obtain ⟨P, hp, ⟨hi, ha⟩, hu⟩ := ((hinj.exceptional_bound_of_comparison ω
    (ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦ happ v)).exceptional_bound_of_comparison ω
    (projectiveConv_norm_sq_prime_comparison w ω hw
      (mkBaseIntegralNodeData w cN D hmat hfin (by omega))).2).exists ω $ by
    simp [← lt_sub_iff_add_lt']
    refine lt_of_le_of_lt ?_ (show 1 / 4 < _ by nlinarith)
    have : 1 ≤ R := by nlinarith
    have := le_trans (w.number_field_filtration_degree_nonneg $ hfin ⟨0, by omega⟩) $ hdeg _
    have : k + R + B + T ≤ X := by nlinarith
    have hx1 : 1 ≤ X := by linarith
    -- The degree, radius and height sums are each at most X².
    have hs {f : Fin k → ℝ} {t} (h : ∀ v, f v ≤ t) (ht : t ≤ X) : ∑ v, f v ≤ X * X := by
      grw [sum_le_sum fun v _ ↦ h v, ht]
      simp
      gcongr
      linarith
    have := w.uniform_field_degree_estimates.hundred
    have hc : w.fieldConstant ≤ X := by linarith
    field_simp [ω.prime_weight_normalizer_pos]
    simp [integralNodeErrorWeight, mkBaseIntegralNodeData, DivisorFiltrationData.totalWindowRadius]
    grw [Real.log_le_self (by positivity), hs hdeg, hs hrad, hs hrad, hs hrad, hs (t := k + 3),
      w.card_basis_index_le_field_constant, hc, hc, ← hL,
      ← pow_le_pow_right₀ hx1 (show 13 ≤ 90 by decide)]
    -- After clearing denominators the error is at most 16 X⁵ + 32 X¹².
    · nlinarith only [show 48 ≤ X by linarith, sq_nonneg (X ^ 6), pow_le_pow_right₀ hx1 (show 5 ≤ 12 by decide)]
    · norm_cast
      grind
    all_goals linarith

  have h7 := ω.seven_le_supported_prime P hp
  rcases hres P hp with ⟨F, hF⟩
  simp [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ _ h7] at ha
  have he := le_trans dist_nonneg $ ha ⟨0, by omega⟩ F hF
  have hf := OnePoint.coe_injective.comp hi
  have hN := (card_image_of_injective univ hf).trans $ card_fin _
  have hs a m u h := (hsupp a m u h).imp_right (·.trans_le $ hprime P hp)
  rcases shear_family_fourier_norm_bounds (w.sys P h7) b _ w.explicit_digit_interval_criteria (by linarith)
    (hlog P hp) (by simp) (by
      rwa [Fintype.card_prod, mul_comm, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, ← w.card_basis_index_eq_finrank, Nat.cast_mul]) hb hmax hs hint
    (by simp) (hk.trans hN.ge) (hN.symm ▸ hgap) (by positivity) F (by convert hF.1) with ⟨hg, hn, hl, -⟩
  have hnd := (primePointEmbedding (K := primeFieldAlgClosure P) P).injective.comp hf
  have hE := (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria _ hb hs).1
  specialize hl .infty
  rw [hN, hE, localGapIntegral_eq_globalGapIntegral w.explicit_digit_interval_criteria _ _ (hb _) (hb _) (hs _) (hs _),
    InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P, map_eq_image, image_image] at hl

  -- Transfer the Fourier estimate to the evaluation fiber.
  rw [globalProjectiveErrorTerm, ← sub_sub, sub_le_iff_le_add]
  refine le_trans (sub_le_sub hl ?_) $ le_trans
    (PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (M := k * (exclSet * T))
      dist_nonneg dist_nonneg (mul_nonneg (Nat.cast_nonneg k) he) ?_ ?_) $
    hu (hw hp) _ hnd (by
      intro v
      simp [primePointEmbedding]
      exact shear_matrix_annihilates_affine_node ..)
      (extend _ (w.reducedSubspaceHom P ∘ D.z) 0)
      (hnd.extend_apply _ _) .infty (0, 1) (by simp)
  · rw [← sub_nonneg]
    unfold projectiveFanoErrorTerm fanoBound
    ring_nf
    positivity
  refine sub_le_comm.2 $ le_trans (le_of_abs_le $ abs_dist_sub_le ..) $ le_trans (dist_projective_conv_le ..) ?_
  swap
  grw [norm_projective_conv_le_sum]
  -- Both the norm and the distance reduce to pointwise bounds on the same image.
  all_goals
    rw [sum_image hnd.injOn]
    conv_rhs => rw [← nsmul_eq_mul, ← card_fin k]
    apply sum_le_card_nsmul
    intro v _
    try rw [hnd.extend_apply]
    simp [extendFamilyToOnePoint]
  · rwa [((w.core P).core_map_preserves_pairing_norm _ 0).2, ← Real.sqrt_sq (radial_norm_nonneg _), hn, hE]
  · rw [dist_comm, hg _ (cN v) (by simp [← ZMod.intCast_eq_intCast_iff])]
    exact ha v F hF

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical in
theorem profile_shift_identity {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * radialNorm (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq - 2 * k * shearProfileData.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ∧
    D.divisorFiltration.degreeDefect ≤ k * shearProfileData.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt shearProfileData.profileL2NormSq ≤ g.β * sc.T ^ 3 ∧
    globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := hScaleIntegralRegime
  have hScalePowLeBeta : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith only [hT]
  have hScalePow1000LeBeta : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ hSummationOrLowerBound (by omega)) hScalePowLeBeta
  have hOneLeScale : 1 ≤ g.β := le_trans (one_le_pow₀ hSummationOrLowerBound) hScalePow1000LeBeta
  have hStrictNondegeneracy : 0 < g.β := by linarith only [hOneLeScale]
  have hScalePow60Lower : 1 ≤ sc.T ^ 60 := one_le_pow₀ hSummationOrLowerBound
  have hSampleCountLtCeilMargin : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hScalePow60LeSampleCount : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hKLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have hTPow61Prop : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [hSampleCountLtCeilMargin, hTPow61Prop, hT, hScalePow60Lower]
  have hIndexPos : (1 : ℝ) ≤ k := hScalePow60Lower.trans hScalePow60LeSampleCount
  have hGaloisCardEqBasisCard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), ShuktaAnalyticData.card_basis_index_eq_finrank]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, hGaloisCardEqBasisCard, Nat.cast_mul, mul_comm]
    exact shearProfileData.card
  obtain ⟨hTotalInterpolationError, -⟩ := ScaleParamBounds.interpolation_and_entropy_error_bounds (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT hScalePow1000LeBeta hKLeTPow61 hcard (by positivity) le_rfl
  obtain ⟨hProfileEnergyNonneg, hProfileNormLeCap, hNodeNormBound⟩ := node_filtration_norm_le_profile_l2 hI
  have hInterpolationDegreeEstimate := node_conv_eval_norm_sq_lower_bound hI
  have hScaledElementMemSpan : shearProfileData.profileL2NormSq = sumLogSelfPairing sc.n shearProfileData.b := rfl
  have hFirstGrowthConstantNonneg : shearProfileData.D₁ = profileDiffIntegralSum sc.n (shearProfileData.b (none, shearProfileData.τ)) (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ)) := rfl
  rw [hScaledElementMemSpan, hFirstGrowthConstantNonneg]
  have hEntropyPenaltyNonneg : 0 ≤ projectiveFanoErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound
    positivity
  have hRequiredEstimate : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold globalProjectiveErrorTerm
    linarith only [hEntropyPenaltyNonneg]
  set E := globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set profileL2NormSq := sumLogSelfPairing sc.n shearProfileData.b with hProfileEnergyDef
  set D₁ := profileDiffIntegralSum sc.n (shearProfileData.b (none, shearProfileData.τ)) (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ)) with hProfileGapMassDef
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with hScaledErrorDef
  set exclSet := g.β * sc.T ^ 2 with hProfileCapDef
  set s := √profileL2NormSq with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = profileL2NormSq := Real.sq_sqrt hProfileEnergyNonneg
  have hPrimeDistErrNonneg : 0 ≤ e₁ := by positivity
  have hOneLeScalePow190 : 1 ≤ sc.T ^ 190 := one_le_pow₀ hSummationOrLowerBound
  have hScaledErrorLeBeta : e₁ ≤ g.β := by
    rw [hScaledErrorDef]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ hOneLeScalePow190
      _ = g.β := mul_one _
  have hTermwiseComparison : 1 ≤ sc.T ^ 2 := one_le_pow₀ hSummationOrLowerBound
  have hTermLowerNonneg : 0 ≤ exclSet := by positivity
  have hErrorLeProfileCap : e₁ ≤ exclSet := by
    rw [hProfileCapDef]; nlinarith only [hScaledErrorLeBeta, hTermwiseComparison, hStrictNondegeneracy]
  have hOneLeCapScale : 1 ≤ exclSet * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeScale hTermwiseComparison) hSummationOrLowerBound
  have hCastUpper : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hSecondaryComparison : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hIndexPos]
  have hSampleSqCapNonneg : 0 ≤ (k : ℝ) ^ 2 * exclSet * sc.T := by positivity
  have hInflatedProfileSq : (s + e₁) ^ 2 ≤ profileL2NormSq + 3 * exclSet * sc.T * e₁ := by
    have h3 : s * e₁ ≤ exclSet * sc.T * e₁ := mul_le_mul_of_nonneg_right hProfileNormLeCap hPrimeDistErrNonneg
    have h4 : e₁ * e₁ ≤ exclSet * e₁ := mul_le_mul_of_nonneg_right hErrorLeProfileCap hPrimeDistErrNonneg
    have h5 : exclSet * e₁ * 1 ≤ exclSet * e₁ * sc.T := mul_le_mul_of_nonneg_left hSummationOrLowerBound (mul_nonneg hTermLowerNonneg hPrimeDistErrNonneg)
    nlinarith only [hsq, h3, h4, h5]
  have three_le_node_count : (k : ℝ) ^ 2 * (3 * exclSet * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * exclSet * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * exclSet * sc.T := by
      nlinarith only [hSampleSqCapNonneg, hPrimeDistErrNonneg]
    have h2 : 0 ≤ 10 * exclSet ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, hRequiredEstimate]
  have hLeadingTermCondition : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * exclSet * sc.T * e₁) := by positivity
    linarith only [h1, three_le_node_count]
  have hLowerComparison : E ≤ g.β ^ 2 * sc.T ^ 30 := hTotalInterpolationError
  have hz2 : ∀ v, radialNorm (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (radial_norm_nonneg _) (hNodeNormBound v) 2
  have hDiagonalOrDecayFormula := node_conv_energy_le_half_norm_sq_diff D (ζ := s + e₁) hNodeNormBound (p := (0, 1)) (by simp)
  have hDivisorDegreeNonneg : 0 ≤ D.divisorFiltration.degreeDefect := D.divisorFiltration.degree_defect_nonneg
  have hInflatedNormSq : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * profileL2NormSq + E := by
    have := mul_le_mul_of_nonneg_left hInflatedProfileSq hCastUpper
    linarith only [this, three_le_node_count]
  have hFiltrationNormNonneg := radial_norm_nonneg (D.divisorFiltration.evaluationFiber (0, 1))
  have hScaledProfileNormNonneg : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have hBaseNodeNormLe : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self hScaledProfileNormNonneg hc
    nlinarith only [h1, hDiagonalOrDecayFormula, hDivisorDegreeNonneg]
  have hTripleBaseNormLeError : 3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ E := by
    have hScaledNormLeCapWithError : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (exclSet * sc.T + e₁) := by
      have : s + e₁ ≤ exclSet * sc.T + e₁ := by linarith only [hProfileNormLeCap]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (exclSet * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * exclSet * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hSecondaryComparison (by positivity : (0 : ℝ) ≤ exclSet * sc.T), hSampleSqCapNonneg]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * exclSet * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right hSecondaryComparison hPrimeDistErrNonneg
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (exclSet * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, hOneLeCapScale]
      nlinarith only [h3, h4, hPrimeDistErrNonneg, hSampleSqCapNonneg]
    have hTerminalRelation : 100 * ((k : ℝ) ^ 2 * exclSet * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * exclSet * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * exclSet * sc.T := by ring
    have h7 : 0 ≤ 10 * exclSet ^ 2 * sc.T + 1 := by positivity
    nlinarith only [hBaseNodeNormLe, hScaledNormLeCapWithError, h1, h2, hTerminalRelation, h7, hRequiredEstimate]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) hCastUpper
    linarith only [this, hInflatedNormSq, hLowerComparison]
  · linarith only [hInterpolationDegreeEstimate, hLowerComparison]
  · linarith only [hDiagonalOrDecayFormula, hInflatedNormSq, hInterpolationDegreeEstimate, hLowerComparison, hLeadingTermCondition]
  · linarith only [hTripleBaseNormLeError, hLowerComparison]
  · have : exclSet * sc.T = g.β * sc.T ^ 3 := by rw [hProfileCapDef]; ring
    linarith only [hProfileNormLeCap, this]
  · exact hLowerComparison

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

private theorem level_slice_opposite_block_eq (W : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (uniformDigitBlock : DigitBlock) :
    (W.core P).levelSliceRel (uniformDigitBlock.negateInput (W.core P).W') = uniformDigitBlock.negateInput (W.A.res P) := by
  unfold DigitBlock.negateInput digitSupportComplement
  rw [Core.core_map_action]
  congr 1
  exact (W.core P).F _ (digit_complement_input_admissible _)

/-- The negative sum of digit valuations bounds the pairing of a digit filtration with the opposite block filtration in the prime fiber. -/
private theorem neg_valuation_le_digit_block_pairing (W : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i))
    {E : ν → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o i => E i o) (uniformDigitBlock : DigitBlock) :
    -(∑ i, Cone.totalValuation P n (a i)) ≤ conePairing (W.assembleDigitBox P n a E) (uniformDigitBlock.negateInput (W.A.res P)) := by
  rw [W.multidigit_assembly_eq_core_image P h7, ← level_slice_opposite_block_eq W P uniformDigitBlock, ((W.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.neg_total_valuation_le_family_pairing (W.sys P h7) ha hE uniformDigitBlock

private theorem is_uniform_shear_modular_samples {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → DigitSampleSpace → ZMod m} (hE : IsLocallyUniform fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    IsLocallyUniform fun o α => shearResidueTuple E i j' s α o := by
  have h := Shukta.PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears.joint_uniform_add_left hE hij (isUnit_one (M := ZMod m)) s
  simpa only [shearResidueTuple, one_mul] using h

private theorem radial_norm_opposite_block_eq_top {K : Type} [Field K] (W : FilteredSubspaceSystem K) (uniformDigitBlock : DigitBlock) :
    radialNorm (uniformDigitBlock.negateInput W) = radialNorm (uniformDigitBlock.top W) := by
  have hnt : uniformDigitBlock.negateInput W ⊞₂ uniformDigitBlock.top W = 0 := FiniteDigitModels.block_complement_box_top_zero (W := W) uniformDigitBlock
  have hsq : radialNorm (uniformDigitBlock.negateInput W) ^ 2 + radialNorm (uniformDigitBlock.top W) ^ 2 + 2 * conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W) = 0 := by
    rw [← radial_norm_sq_box, hnt, radial_norm_zero]; ring
  have hip := abs_cone_pairing_le_mul_norm (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W)
  have hDepthLeOutside : -(radialNorm (uniformDigitBlock.negateInput W) * radialNorm (uniformDigitBlock.top W)) ≤ conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W) := by
    linarith [neg_abs_le (conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W))]
  have h1 : (radialNorm (uniformDigitBlock.negateInput W) - radialNorm (uniformDigitBlock.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : radialNorm (uniformDigitBlock.negateInput W) - radialNorm (uniformDigitBlock.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

/-- The field filtration estimates give data satisfying a projective derivative lower bound. -/
private theorem exists_field_projective_deriv_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L}
    {y : w.W.M.F} {r : ℕ} (hy : IsBoundedIntegralFiltration y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    IsBoundedGridFiltration y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have hLocalDivisibility : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [hLocalDivisibility]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have hRoutedReadoutLiterals : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast hRoutedReadoutLiterals) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

/-- The combined grid cost is at most two million times the eighth power of the scale. -/
private theorem grid_cost_le_polynomial_scale {X S B T c hGridDegreeLe hFirstGridDistanceLe m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : hGridDegreeLe ≤ B) (hNormSqUpper : hFirstGridDistanceLe ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    hGridDegreeLe + hFirstGridDistanceLe + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have hQuantityNonneg : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have log_node_abs_le_sq : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have hScaleCubeLower : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [hScaleCubeLower]
    nlinarith only [h1, hm1]
  have hDegreeCoefficientBound : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right hDegreeCoefficientBound hS0.le
    exact mul_le_mul this log_node_abs_le_sq hLogArgumentGeOne (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have hTargetNonzero : 0 ≤ T := hc0.trans hc
  have h3 : hFirstGridDistanceLe ≤ X * (X + 1) := hNormSqUpper.trans (mul_le_mul hDegreeCoefficientBound (by linarith only [hT]) (by linarith only [hTargetNonzero]) hQuantityNonneg)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have val_table_size_le_pow : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have two_mul_denom_lt_pow : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left val_table_size_le_pow hQuantityNonneg
      nlinarith only [this]
    nlinarith only [a1, val_table_size_le_pow, two_mul_denom_lt_pow, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg hQuantityNonneg 8]

private theorem grid_cost_quotient_le_half {X S gridCost T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hSummationOrLowerBound : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (hEntropyEstimate : gridCost ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * gridCost / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hQuantityNonneg : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hPenaltyNonneg : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hTargetNonzero : 0 < T := by linarith only [hSummationOrLowerBound]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * gridCost ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * gridCost ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left hEntropyEstimate hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos hQuantityNonneg 11]
  have h5 : c * gridCost * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, hTargetNonzero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

/-- Each interpolation node pairs with a bounded opposite block filtration above the negative profile mass minus a uniform error. -/
theorem neg_mass_sub_error_le_node_pairing (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sumLogTotalValuation n b - 10 * (e₁ + 3) * T ≤ conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro uniformDigitBlock htop v
  have hT := hI.hT
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith only [hT]
  have three_le_node_count : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hEpsilonLeTenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [three_le_node_count]) hε0.le
      linarith only [h5, hI.hε]
  have hProfileCapGeOne : 1 ≤ exclSet := by linarith only [hI.hundred_le_max_bound]
  have hR1 : 1 ≤ R := by linarith only [hI.cutoff_sq_le_R, show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hOptionalIndexCardGeOne : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have hBasisCardLeScale : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, hOptionalIndexCardGeOne]
  have hCardGalEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have hGaloisProfileCardLeScale : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, hCardGalEqCardD]; push_cast; linarith only [hI.hcard]
  have hnN : radialNorm (uniformDigitBlock.negateInput w.W) = radialNorm (uniformDigitBlock.top w.W) := radial_norm_opposite_block_eq_top _ uniformDigitBlock
  have hMagnitudeNonneg : 0 ≤ radialNorm (uniformDigitBlock.negateInput w.W) := radial_norm_nonneg _
  have hOppositeBlockNormSqLe : radialNorm (uniformDigitBlock.negateInput w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hOppositeBlockNormLeScale : radialNorm (uniformDigitBlock.negateInput w.W) ≤ T := by
    have hTripleTimeExpBound : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hMagnitudeNonneg (by linarith only [hT]) two_ne_zero).1 (hOppositeBlockNormSqLe.trans hTripleTimeExpBound)
  have hCapScaleGeOne : 1 ≤ exclSet * T := by nlinarith only [hProfileCapGeOne, hSummationOrLowerBound]
  have hCapScaleLeRadius : exclSet * T ≤ R := by
    have : exclSet * T ≤ (exclSet * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hCapScaleGeOne]) hCapScaleGeOne
    linarith only [this, hI.cutoff_sq_le_R, show (exclSet * T) ^ 2 = exclSet ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with hGrowthVariableDef
  have hB0 : 0 ≤ B := le_trans (w.number_field_filtration_degree_nonneg (hI.hfin v)) (hI.hD v)
  have hHundredLeX : 100 ≤ X := by linarith only [hGrowthVariableDef, hR1, hB0, hT]
  have hQuantityNonneg : 0 < X := by linarith only [hHundredLeX]
  have hImageOrSizeBound : T ≤ X := by linarith only [hGrowthVariableDef, hR1, hB0]
  have hBX : B ≤ X := by linarith only [hGrowthVariableDef, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with hGridToleranceDef
  have he'0 : 0 < e' := by positivity
  have hTotalErrorLeOne : e' ≤ 1 := by
    rw [hGridToleranceDef, div_le_one (by positivity)]; linarith only [hHundredLeX]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have hGridDenomGeSixteenScale : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have hGridDenomLeSeventeenScale : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, hHundredLeX]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [hGridDenomGeSixteenScale, hHundredLeX])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with hScaleLowerBoundDef
  have total_error_nonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) hGridDenomGeSixteenScale
  set S : ℝ := 200 * X ^ 3 with hScaleSumDef
  have hS0 : 0 < S := by positivity
  have hScaleCubeLower : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hHundredLeX])
    nlinarith only [this, hQuantityNonneg]
  have hBaseWeightsAdmissible := dist_scaled_comparison_le_of_error w uniformDigitBlock hSummationOrLowerBound he'0 hTotalErrorLeOne hOppositeBlockNormLeScale
  obtain ⟨y, hLeftFiltrationGenerated, hUniformLowerOrUpper, hNormSqUpper, hdy, -⟩ := w.exists_grid_approx_of_nearby_rat hBaseWeightsAdmissible total_error_nonneg
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [hGridToleranceDef]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hImageOrSizeBound 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    rw [h1, hScaleSumDef]
    nlinarith only [h2, h3, h4, hQuantityNonneg]
  have hTestFiltrationOnGrid : IsBoundedGridFiltration y δ S := bounded_grid_mono_range hUniformLowerOrUpper hyS
  have hGridLoadBound : IsBoundedGridFiltration (D.z v) δ S := by
    rw [hScaleLowerBoundDef]
    refine exists_field_projective_deriv_bound (D.int v) hm1 ?_
    linarith only [hI.hR v, hGrowthVariableDef, hB0, hT, hScaleCubeLower, hScaleSumDef]
  have hOneLeToleranceMulScale : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    linarith only [h3, h4, hScaleSumDef]
  obtain ⟨-, hCompatiblePrimeLifts, -⟩ := w.grid_box_degree_and_reduction_bounds total_error_nonneg hOneLeToleranceMulScale (hI.hfin v) hLeftFiltrationGenerated hGridLoadBound hTestFiltrationOnGrid
  have hK0 : 0 < T / (4 * S) := by positivity
  have hClassOrNormalizationEq := w.exceptional_weight_of_local_weight_sum hI.hω (fun q => w.gridBoxReductionDefect q (D.z v) y S)
    (fun q => (RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w q (hI.hfin v) hLeftFiltrationGenerated hS0).1) hCompatiblePrimeLifts hK0
  have hEntropyEstimate : w.numberFieldFiltrationDegree (D.z v) + w.numberFieldFiltrationDegree y + w.fieldConstant * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have hUniformConstantNonneg : 0 ≤ w.fieldConstant := le_trans (by linarith only [hD1]) w.card_basis_index_le_field_constant
    exact grid_cost_le_polynomial_scale (m := (m : ℝ)) hHundredLeX hScaleSumDef hBX hImageOrSizeBound hI.data_const_le_T hUniformConstantNonneg (hI.hD v)
      (hNormSqUpper.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) hGridDenomLeSeventeenScale
  have hPrimeComparisonBound : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hQuantityNonneg.le ?_ 90) hI.hΛ
    nlinarith only [hQuantityNonneg, three_le_node_count]
  have hSampleOrCouplingBound := grid_cost_quotient_le_half hHundredLeX hScaleSumDef hSummationOrLowerBound hBasisCardLeScale (by linarith only [hD1]) hPrimeComparisonBound hEntropyEstimate
  obtain ⟨P, hSelectedWitnessCondition, hPrimeDistApprox, hPrimeCollisionBound⟩ :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (hI.node_prime_approx v) hClassOrNormalizationEq) (by linarith only [hSampleOrCouplingBound, hEpsilonLeTenth])
  have hPrimeInCoordinates : P ∈ w.CoordinateSubspace := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have h7 := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have hd := hPrimeDistApprox E hE
  have hPrimeDistErrNonneg : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hSideCondition : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
  have hU : IsLocallyUniform fun o i =>
      shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert is_uniform_shear_modular_samples hE.1 hSideCondition ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨embeddedTransferKernel, hLc⟩ : ∃ embeddedTransferKernel : (w.A.res P).M.F, embeddedTransferKernel = w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have hSupportOrDimensionBound : dist (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel ≤ e₁ := by rw [hLc]; exact hd
  have hTotalValuationComparison : ∑ i, Cone.totalValuation P n (b i) = sumLogTotalValuation n b :=
    (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.supp_cut_le_prime P hSelectedWitnessCondition)⟩)).2
  have hFiberPairingGeNegMass : -sumLogTotalValuation n b ≤ conePairing embeddedTransferKernel (uniformDigitBlock.negateInput (w.A.res P)) := by
    rw [hLc, ← hTotalValuationComparison]; exact neg_valuation_le_digit_block_pairing w.toRationalShuktaData P h7 hI.hb hU uniformDigitBlock
  have hLatBound : radialNorm embeddedTransferKernel ≤ exclSet * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have hPositiveLimitOrScale : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hProductEstimate : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hGaloisProfileCardLeScale (hI.hn P hSelectedWitnessCondition) hPositiveLimitOrScale (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hProductEstimate
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.toRationalShuktaData.radial_norm_digit_box_le P h7 hI.hb (ϱ := exclSet.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.profile_le_max_bound i 0 μ)) hU
    have hCoeProfileCapToNNReal : ((exclSet.toNNReal : ℝ≥0) : ℝ) = exclSet := Real.coe_toNNReal _ (by linarith only [hProfileCapGeOne])
    rw [hCoeProfileCapToNNReal] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hProfileCapGeOne]))
  have hNodeReductionNormEq : radialNorm (w.reducedSubspaceHom P (D.z v)) = radialNorm (D.z v) := (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates (D.z v)).2
  have hNodeApproxBound : radialNorm (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel 0
    have e1 : radialNorm (w.reducedSubspaceHom P (D.z v)) = dist (w.reducedSubspaceHom P (D.z v)) 0 := rfl
    have e2 : radialNorm embeddedTransferKernel = dist embeddedTransferKernel 0 := rfl
    have profile_le_max_bound : exclSet ≤ exclSet * T := le_mul_of_one_le_right (by linarith only [hProfileCapGeOne]) hSummationOrLowerBound
    linarith only [h1, e1, e2, hSupportOrDimensionBound, hLatBound, hNodeReductionNormEq, hI.he₁, hCapScaleLeRadius, profile_le_max_bound, hGrowthVariableDef, hB0, hT]
  have hReduceOppositeBlock : w.reducedSubspaceHom P (uniformDigitBlock.negateInput w.W) = uniformDigitBlock.negateInput (w.A.res P) := by
    unfold DigitBlock.negateInput
    rw [w.reduced_subspace_hom_renaming hPrimeInCoordinates, w.reduced_subspace_hom_support_compl hPrimeInCoordinates]
  have hOppositeBlockReductionNorm : radialNorm (uniformDigitBlock.negateInput (w.A.res P)) = radialNorm (uniformDigitBlock.negateInput w.W) := by
    rw [← hReduceOppositeBlock]; exact (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates _).2
  have hComparisonUpperBound := RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w (w.selectedPair P hPrimeInCoordinates) (hI.hfin v) hLeftFiltrationGenerated hS0
  have hBetaCubeAtLeastOne : dist (D.z v) y ^ 2 ≤ dist (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) ^ 2 +
      8 * S * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S := by
    rw [w.reduced_subspace_hom_eq_reduce hPrimeInCoordinates, w.reduced_subspace_hom_eq_reduce hPrimeInCoordinates]; exact hComparisonUpperBound.2.2
  have hcol : w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S < T / (4 * S) := hPrimeCollisionBound hPrimeInCoordinates
  have hC : 4 * S * w.gridBoxReductionDefect (w.selectedPair P hPrimeInCoordinates) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have hWeightDecompositionIdentity := dist_sq_eq_norm_sq_sub_pairing (D.z v) y
  have hComplementFiltrationIdentity := dist_sq_eq_norm_sq_sub_pairing (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y)
  rw [hNodeReductionNormEq, (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates y).2] at hComplementFiltrationIdentity
  have hReducedPairingLePairingAddScale : conePairing (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) ≤ conePairing (D.z v) y + T := by
    linarith only [hBetaCubeAtLeastOne, hWeightDecompositionIdentity, hComplementFiltrationIdentity, hC]
  have hdist : dist y (uniformDigitBlock.negateInput w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, hGridToleranceDef]
  have hdr : dist (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P)) ≤ dist y (uniformDigitBlock.negateInput w.W) := by
    rw [← hReduceOppositeBlock]; exact w.dist_reduced_subspace_hom_le_dist P _ _
  have hA : radialNorm (D.z v) * dist y (uniformDigitBlock.negateInput w.W) ≤ 3 / 8 := by
    have := mul_le_mul hNodeApproxBound hdist dist_nonneg (by linarith only [hQuantityNonneg])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : radialNorm (w.reducedSubspaceHom P (D.z v)) * dist (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P)) ≤ 3 / 8 := by
    rw [hNodeReductionNormEq]; exact (mul_le_mul_of_nonneg_left hdr (radial_norm_nonneg _)).trans hA
  have hNormTimesGridDistance : radialNorm (D.z v) * dist (uniformDigitBlock.negateInput w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : radialNorm (uniformDigitBlock.negateInput (w.A.res P)) * dist (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel ≤ e₁ * T := by
    rw [hOppositeBlockReductionNorm, mul_comm]; exact mul_le_mul hSupportOrDimensionBound hOppositeBlockNormLeScale hMagnitudeNonneg hPrimeDistErrNonneg
  have h2 := abs_pairing_sub_le_norm_mul_dist (uniformDigitBlock.negateInput (w.A.res P)) (w.reducedSubspaceHom P (D.z v)) embeddedTransferKernel
  rw [cone_pairing_comm (uniformDigitBlock.negateInput (w.A.res P)) (w.reducedSubspaceHom P (D.z v)), cone_pairing_comm (uniformDigitBlock.negateInput (w.A.res P)) embeddedTransferKernel] at h2
  have h4 := abs_pairing_sub_le_norm_mul_dist (w.reducedSubspaceHom P (D.z v)) (w.reducedSubspaceHom P y) (uniformDigitBlock.negateInput (w.A.res P))
  have h5 := abs_pairing_sub_le_norm_mul_dist (D.z v) (uniformDigitBlock.negateInput w.W) y
  have h2' := (abs_le.1 h2).1
  have hLocalOperationComplexity := (abs_le.1 h4).1
  have hFiveScoreLeThreeOmega := (abs_le.1 h5).1
  have hScaleErrorComparison : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hPrimeDistErrNonneg, hSummationOrLowerBound]
  linarith only [hFiberPairingGeNegMass, h2', hLocalOperationComplexity, hFiveScoreLeThreeOmega, hReducedPairingLePairingAddScale, hA', hNormTimesGridDistance, hB', hScaleErrorComparison]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

theorem accumulated_pairing_error_le_budget {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hStrictNondegeneracy : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have hTimeErrorComparison : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)) he0
      _ = β := h1
  have hSPow60Bound : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ hSummationOrLowerBound
  have hCastUpper : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have hOffDirectionBound : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have hTPow61Prop : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have hHundredLeScalePow28 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right hCastUpper hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

theorem beta_and_profile_floor_of_capacity {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hIntermediateComparison : sc.T ^ c ≤ g.β := hScaleIntegralRegime.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := hScaleIntegralRegime.1.2.2.2.2.1
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hOffDirectionBound : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ hSummationOrLowerBound hSixtyTwoLeC).trans hIntermediateComparison
  have hOneLeScale : (1 : ℝ) ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hOffDirectionBound
  have hBetaMulScaleGeOne : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hOffDirectionBound, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := hBetaMulScaleGeOne
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
/-- The summed interpolation node pairing against a bounded opposite block is bounded below by the negative total profile mass minus the scaled error budget. -/
theorem neg_total_mass_le_sum_node_pairings {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sumLogTotalValuation sc.n shearProfileData.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  intro uniformDigitBlock hUniformDigitBlock
  have h1 := neg_mass_sub_error_le_node_pairing hI uniformDigitBlock hUniformDigitBlock
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.hundred_le_scale
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hRequiredEstimate := accumulated_pairing_error_le_budget hT hk' (beta_and_profile_floor_of_capacity hc hScaleIntegralRegime).1
  nlinarith

open Classical in
/-- Every nonzero projective direction has divisor evaluation with absolute mean at most the sample count times beta divided by T to the hundredth. -/
theorem abs_node_mean_le_scaled_error {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [PolynomialFiltrations.DivisorFiltrationData.generated_fiber_mean_eq_sum D hq]
  have hT := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hStrictNondegeneracy : 0 ≤ g.β := g.base_scale_pos.le
  have statusFlagWeight : ∀ v, |(D.z v).slopeMoment| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists _ (hI.node_prime_approx v) hε
    obtain ⟨E, hE⟩ := hI.exists_mod_approx P hP
    have hd := hQ E hE
    have hSelectedWitnessCondition : P ∈ w.CoordinateSubspace := hI.hω hP
    have hm := (w.reduced_subspace_hom_mean_norm hSelectedWitnessCondition (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.supp_cut_le_prime P hP
      have h2 := (beta_and_profile_floor_of_capacity hc hScaleIntegralRegime).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have hRealTermsNonneg : IsLocallyUniform fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := uniform_sheared_coords (i := ((none : Option (σ₀ ⊕ σ₁)), shearProfileData.τ)) (j := (some (.inr shearProfileData.j), shearProfileData.τ))
      (by simp) hRealTermsNonneg ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have hDigitAssemblyIdentity := ShuktaAnalyticData.multidigit_assembly_mean_zero w.toRationalShuktaData P h7 (fun α => hI.hb α) hU
    have hab := (ValuedFiltration.abs_slope_moment_sub_le_dist (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).slopeMoment| = |(D.z v).slopeMoment - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ hDigitAssemblyIdentity
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hSummationOrLowerBound (by norm_num))) hStrictNondegeneracy
  calc |∑ v, (D.z v).slopeMoment| ≤ ∑ v, |(D.z v).slopeMoment| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => statusFlagWeight v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Interleaved digit profiles and separated residues yield the prime fiber Fourier comparison for a sheared interpolation direction. -/
theorem fiber_fourier_shear_interpolation (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T exclSet e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hProfileCapGeOne : 1 ≤ exclSet)
    (profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
      b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ) {k : ℕ} (hk : 3 ≤ k)
    (profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (node_prime_approx : ∀ v, dist (w.reducedSubspaceHom P (z v))
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.reducedSubspaceHom P x)
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (integerNodeProjectiveConv (P : ℕ) c (fun v => w.reducedSubspaceHom P (z v)) s) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * exclSet * T + k * e := by
  classical
  have := (w.core P).dense
  have hIndexPos : 0 < k := by omega
  have hij : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
  set x' : ℤ → (w.core P).W'.M.F := shearedDigitFiltration (w.sys P h7) n b E (none, indexedStep) (some (.inr j), indexedStep) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hInftyNotMemN : OnePoint.infty ∉ N := by
    simp [hN]
  have hTermLowerNonneg : 0 < exclSet := by linarith
  have hw := shear_family_fourier_norm_bounds (w.sys P h7) b N w.explicit_digit_interval_criteria hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN (hNcard ▸ hk)
    (fun m μ hd => ⟨(profile_gap_bounds m μ hd).1, by rw [hNcard]; exact (profile_gap_bounds m μ hd).2.1, (profile_gap_bounds m μ hd).2.2⟩) hTermLowerNonneg E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hWitnessNodeCondition⟩ := hw
  have hResidueEmbeddingInjective : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have hDigitAssemblyIdentity : ∀ t : ℤ, w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).levelSliceRel (x' t) := by
    intro t
    rw [ShuktaAnalysis.ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice w.toRationalShuktaData P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (node_prime_approx ⟨0, hIndexPos⟩)
  have e1 : dist (integerNodeProjectiveConv (P : ℕ) c (fun v => w.reducedSubspaceHom P (z v)) s)
      (integerNodeProjectiveConv (P : ℕ) c (fun v => (w.core P).levelSliceRel (x' (c v))) s) ≤ k * e₁ := by
    unfold integerNodeProjectiveConv
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v statusFlagWeight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← hDigitAssemblyIdentity]
          exact node_prime_approx _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (integerNodeProjectiveConv (P : ℕ) c (fun v => (w.core P).levelSliceRel (x' (c v))) s)
      ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) ≤ 2 * exclSet * T := by
    rw [← level_slice_integer_node_conv (w.core P) c hResidueEmbeddingInjective, (w.core P).isometry_core_filtration_map.dist_eq,
      node_conv_eq_fourier_kernel c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := hWitnessNodeCondition s
    rwa [hNcard] at h
  have hFirstDerivedBound : dist ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).levelSliceRel ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).levelSliceRel (x' s) := by
      simp only [Core.levelSliceRel]
      exact RankedSubspaceSystem.map_filtration_smul _ _ _ _
    rw [hi, ShuktaAnalyticData.reduced_subspace_hom_smul, MetricCone.dist_scale_cone_points, dist_comm, ← hDigitAssemblyIdentity]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (integerNodeProjectiveConv (P : ℕ) c (fun v => w.reducedSubspaceHom P (z v)) s) (integerNodeProjectiveConv (P : ℕ) c (fun v => (w.core P).levelSliceRel (x' (c v))) s) +
        dist (integerNodeProjectiveConv (P : ℕ) c (fun v => (w.core P).levelSliceRel (x' (c v))) s) ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).levelSliceRel ((k : ℝ≥0) • x' s)) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * exclSet * T + k * e := by linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
