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
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hPositiveLimitOrScale : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ringEquivCongr (pow_one (P : ℕ)) with hχ
  have hShiftNonnegative : ∀ x : ZMod ((P : ℕ) ^ 1), zmodBaseDigit (P : ℕ) 0 x = χ x := by
    intro x
    rw [_root_.Shukta.DigitFiltrations.zero_digit_eq_cast_hom (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : DigitSampleSpace → ZMod (P : ℕ) := fun ω ↦ χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : DigitSampleSpace → ZMod (P : ℕ) := fun ω ↦ χ (E' ω) with he₂
  have hSlopeFamilyProperties : IsLocallyUniform (commonRefinement e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x ↦ (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x ↦ (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp }
    exact hE.comp (equal_fiber_sizes_of_equiv g)
  have hFirstLimitComparison : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      zmodBaseDigit (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [hShiftNonnegative]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have hDigitE6Eq : ∀ ω, zmodBaseDigit (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [hShiftNonnegative]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, zmodBaseDigit (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [hShiftNonnegative]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have hUnifE6SubMul : ∀ c : ZMod ((P : ℕ) ^ 1), IsLocallyUniform fun ω ↦ E₆ ω - c * E' ω := by
    intro c
    have h := uniform_add_const_mul hE (-c)
    have e : (fun ω ↦ E₆ ω - c * E' ω) = fun ω ↦ E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, standardTripleLabels v ≤ 6 := by
    intro v; fin_cases v <;> simp [standardTripleLabels]
  have hLineActionTransport : ∀ v : Fin 3, w.toRationalShuktaData.assembleDigitBox P 1 (fun (_ : Unit) ↦ singleLevelDigitProfile U)
      (fun (_ : Unit) ω ↦ E₆ ω - ((6 - standardTripleLabels v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.toRationalShuktaData.specialFiberSingleDigitFiltration P U (fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [multi_channel_digit_unit, special_fiber_digit_level_one w.toRationalShuktaData hSupportedPrimeAtLeastSeven hMeasurableCells ⟨1, hSecondDigitUniform⟩ (hUnifE6SubMul _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact hFirstLimitComparison _ (hn3 v) ω
  have hFLeThreeNN := fun μ ↦ by exact_mod_cast hFLeThree μ
  have hGLeThreeNN := fun μ ↦ by exact_mod_cast hg3 μ
  have hT : w.toRationalShuktaData.assembleDigitBox P 1 (Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile f) (fun (_ : Unit) ↦ singleLevelDigitProfile g))
        (Sum.elim (fun (_ : Unit) ↦ E₆) (fun (_ : Unit) ω ↦ E₆ ω - 4 * E' ω)) =
      w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω) := by
    rw [multi_channel_digit_sum_unit]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [special_fiber_digit_level_one w.toRationalShuktaData hSupportedPrimeAtLeastSeven hfm ⟨3, hFLeThreeNN⟩ (IsLocallyUniform.joint_uniform_fst hE),
      special_fiber_digit_level_one w.toRationalShuktaData hSupportedPrimeAtLeastSeven hgm ⟨3, hGLeThreeNN⟩ (hUnifE6SubMul 4)]
    have hInvSixthPowLeOne : (zmodBaseDigit (P : ℕ) 0 ∘ E₆) = fun ω ↦ e₁ ω + 6 * e₂ ω := funext hDigitE6Eq
    have hSecondaryRatePos : (zmodBaseDigit (P : ℕ) 0 ∘ fun ω ↦ E₆ ω - 4 * E' ω) = fun ω ↦ e₁ ω + 2 * e₂ ω := funext htwo
    rw [hInvSixthPowLeOne, hSecondaryRatePos]
  set nd : Fin 3 → OnePoint (primeFieldAlgClosure P) := fun v ↦ ((((standardTripleLabels v : ℕ) : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) with hnd
  set indexedStep : Fin 3 → (w.A.res P).M.F :=
    fun v ↦ l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω with node_prime_approx
  have hinj : Function.Injective nd := coe_injective.comp (standard_triple_labels_injective hSupportedPrimeAtLeastSeven)
  set z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun x ↦ indexedStep (Function.invFun nd x) with hConstructedFiltrationDef
  have hExtensionAtNodes : ∀ v, z (nd v) = indexedStep v := by
    intro v
    show indexedStep (Function.invFun nd (nd v)) = indexedStep v
    rw [Function.leftInverse_invFun hinj v]
  have hCoordinateFormula : ∀ v, mappedFirstRowForm (w.ι P hP) ((negShearIntMatrix (standardTripleLabels v)).map (Int.cast : ℤ → 𝓞 L)) (toRealCoordinates (nd v)) = 0 := by
    intro v
    simp [mappedFirstRowForm, negShearIntMatrix, toRealCoordinates, hnd, Matrix.map_apply]
  have hSixNotMemNodeRange : (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) ∉ Set.range nd := by
    rintro ⟨v, statusFlagWeight⟩
    have h1 := coe_injective statusFlagWeight
    have h3 : (((6 - ((standardTripleLabels v : ℕ) : ℤ)) : ℤ) : primeFieldAlgClosure P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ)] at h3
    have hFirstComplementApprox : standardTripleLabels v ≤ 3 := by fin_cases v <;> simp [standardTripleLabels]
    have hpos : (0 : ℤ) < 6 - ((standardTripleLabels v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast hSupportedPrimeAtLeastSeven
    omega
  have hPointwiseRewrite : (toRealCoordinates (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : primeFieldAlgClosure P) =
      (toRealCoordinates (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : primeFieldAlgClosure P) := by
    simp [toRealCoordinates]
  have hRestrictedWeightUpperBound := hF nd hinj hCoordinateFormula _ hSixNotMemNodeRange hPointwiseRewrite z
  have hinf : projectiveConv (P : ℕ) (univ.image nd) z (((6 : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) =
      l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, projective_conv_three_nodes_eq P indexedStep z hExtensionAtNodes]
    exact hSupportHomIdentity e₁ e₂ hSlopeFamilyProperties
  rw [hinf] at hRestrictedWeightUpperBound
  have hsum : ∑ v, dist (w.reducedSubspaceHom P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [mul_sum]
    refine sum_le_sum fun v _ ↦ ?_
    rw [hExtensionAtNodes]
    simp only [node_prime_approx]
    rw [← hLineActionTransport v, w.reduced_subspace_hom_smul]
    erw [dist_scale_cone_points]
    rw [coe_toNNReal _ hPositiveLimitOrScale.le]
    exact mul_le_mul_of_nonneg_left (hy v) hPositiveLimitOrScale.le
  have hIntegratedFormula : ∑ v, (z (nd v)).slopeMoment = 0 := by
    refine sum_eq_zero fun v _ ↦ ?_
    rw [hExtensionAtNodes]
    simp only [node_prime_approx]
    rw [← hLineActionTransport v]
    erw [ValuedFiltration.slope_moment_smul]
    erw [w.toRationalShuktaData.multidigit_assembly_mean_zero P hSupportedPrimeAtLeastSeven (fun _ ↦ is_bounded_decreasing_single_level hMeasurableCells ⟨1, hSecondDigitUniform⟩) (partition_norm_bound_of_entropy (hUnifE6SubMul _)), mul_zero]
  rw [hIntegratedFormula, abs_zero, add_zero] at hRestrictedWeightUpperBound
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← toNNReal_mul (inv_nonneg.mpr hPositiveLimitOrScale.le), inv_mul_cancel₀ hPositiveLimitOrScale.ne', toNNReal_one]
  have hChangeOfBasisEq : w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂
        w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, hChangeOfBasisEq, w.reduced_subspace_hom_smul]
  erw [dist_scale_cone_points]
  rw [toNNReal_inv, NNReal.coe_inv,
    coe_toNNReal _ hPositiveLimitOrScale.le]
  have key : dist (w.reducedSubspaceHom P convFiltration) (l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂
      w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have hTerminalRelation : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.reducedSubspaceHom P convFiltration) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hPositiveLimitOrScale.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end ThreeNodeBudget

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
