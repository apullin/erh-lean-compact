module

public import Amplification.Windows.ModulusBootstrap
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ThetaWitnesses

/-! Provides the degree budget used for the three-node Galois bump construction. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ThreeNodeBudget

open Classical PolynomialFiltrations ThreeNodeBump Finset ShuktaAnalyticData Real ZMod OnePoint in
theorem dist_three_node_bump_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (hSupportedPrimeAtLeastSeven : 7 ≤ (P : ℕ)) {l : ℝ} (hLowerEstimate : 2 ≤ l)
    {U : ℝ → ℝ≥0} (hMeasurableCells : Measurable U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hFLeThree : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hSupportHomIdentity : ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
      integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ))
               (fun v ↦ l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω)))
    {E₆ E' : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform (commonRefinement E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.reducedSubspaceHom P (y v)) (w.toRationalShuktaData.assembleDigitBox P 1 (fun (_ : Unit) ↦ singleLevelDigitProfile U)
      (fun (_ : Unit) ω ↦ E₆ ω - ((6 - standardTripleLabels v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {convFiltration : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) ((negShearIntMatrix (standardTripleLabels v)).map (Int.cast : ℤ → 𝓞 L)) (toRealCoordinates (nd v)) = 0) →
      ∀ s : OnePoint (primeFieldAlgClosure P), s ∉ Set.range nd →
      (toRealCoordinates s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : primeFieldAlgClosure P) = (toRealCoordinates s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : primeFieldAlgClosure P) →
      ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
        dist (w.reducedSubspaceHom P convFiltration) (projectiveConv (P : ℕ) (univ.image nd) z s) ≤
          ∑ v, dist (w.reducedSubspaceHom P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).slopeMoment|) :
    dist (w.reducedSubspaceHom P (l⁻¹.toNNReal • convFiltration))
        (w.toRationalShuktaData.assembleDigitBox P 1 (Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile f) (fun (_ : Unit) ↦ singleLevelDigitProfile g))
          (Sum.elim (fun (_ : Unit) ↦ E₆) (fun (_ : Unit) ω ↦ E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have hl := zero_lt_two.trans_le hLowerEstimate
  set χ := ringEquivCongr (pow_one P.1)
  have hc x : zmodBaseDigit P 0 x = χ x := by
    rw [← natCast_zmod_val (χ x), ringEquivCongr_val]; simp [zmodBaseDigit]
  set a := fun ω ↦ χ (E₆ ω + -6 * E' ω)
  set b := χ ∘ E'
  have hu c : IsLocallyUniform fun ω ↦ E₆ ω - c * E' ω := by
    simpa [sub_eq_add_neg] using uniform_add_const_mul hE (-c)
  have hL v : w.toRationalShuktaData.assembleDigitBox P 1 (fun _ : Unit ↦ singleLevelDigitProfile U)
      (fun _ ω ↦ E₆ ω - (6 - standardTripleLabels v : ℕ) * E' ω) =
        w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ a ω + standardTripleLabels v * b ω := by
    fin_cases v <;> simp [multi_channel_digit_unit, special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hMeasurableCells ⟨1, hSecondDigitUniform⟩ (hu _), Function.comp_def, hc, a, b, standardTripleLabels, map_ofNat] <;> ring_nf
  have hinj := coe_injective.comp (standard_triple_labels_injective hSupportedPrimeAtLeastSeven)
  have h1 ω : χ (E₆ ω) = a ω + 6 * b ω := by simp [a, b, map_ofNat]
  have h2 ω : χ (E₆ ω - 4 * E' ω) = a ω + 2 * b ω := by simp [a, b, map_ofNat]; ring
  simp only [multi_channel_digit_sum_unit, Sum.elim, special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hfm ⟨3, by exact_mod_cast hFLeThree⟩ hE.joint_uniform_fst,
    special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hgm ⟨3, by exact_mod_cast hg3⟩ (hu 4), Function.comp_def, hc, h1, h2]
  erw [← inv_smul_smul₀ (toNNReal_pos.2 hl).ne' (_ ⊞₂ _),
    ← hSupportHomIdentity a b (DigitProbabilityLemmas.locally_uniform_comp_equiv (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE (-6)) (χ.toEquiv.prodCongr χ.toEquiv)),
    ← projective_conv_three_nodes_eq P _ _ (hinj.extend_apply _ 0), toNNReal_inv, reduced_subspace_hom_smul, dist_scale_cone_points, NNReal.coe_inv, coe_toNNReal _ hl.le, inv_mul_le_iff₀ hl]
  refine (hF _ hinj (by simp [mappedFirstRowForm, negShearIntMatrix, toRealCoordinates]) _ ?_ (by simp [toRealCoordinates]) _).trans ?_
  · rintro ⟨v, h⟩
    have := Int.le_of_dvd (by fin_cases v <;> decide) ((CharP.intCast_eq_intCast _ P).1 (coe_injective h)).dvd
    omega
  simp only [hinj.extend_apply, ← hL, reduced_subspace_hom_smul]
  erw [sum_congr rfl fun v _ ↦ dist_scale_cone_points .., sum_congr rfl fun v _ ↦ ValuedFiltration.slope_moment_smul _ _]
  simp [multidigit_assembly_mean_zero _ _ hSupportedPrimeAtLeastSeven (fun _ ↦ is_bounded_decreasing_single_level hMeasurableCells ⟨1, hSecondDigitUniform⟩) (partition_norm_bound_of_entropy (hu _)), coe_toNNReal _ hl.le, ← mul_sum, mul_add, mul_div_cancel₀ _ hl.ne']
  nlinarith [sum_le_sum fun x (_ : x ∈ univ) ↦ hy x]

end ThreeNodeBudget

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
