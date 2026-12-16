module

public import Amplification.Galois.TiledProfileAssembly
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import NumberFieldTransfer.Nodes.GaloisAssembly
public import Amplification.Galois.TwistedCarryCoupling
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Nodes.RandomTupleMixing
public import DigitFiltration.Projective.IndexedConvolution
public import DigitFiltration.Windows.AnalyticSetup
public import Filtration.Partition.GaussianPairLaws
public import Amplification.Windows.InterpolationScales
public import Filtration.Partition.QuantileGeometry
public import DigitFiltration.Projective.SectionSplitting
public import NumberFieldTransfer.Nodes.FiniteAndInfinitePairings
public import DigitFiltration.Fourier.ShiftEnergy
public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import NumberFieldTransfer.Nodes.DivisorReduction
public import Amplification.Projective.InsertedNodesPart3
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Lifts.CenteredComparisons
public import Amplification.Lifts.ShiftedStepProfiles

/-! Constructs divisor interpolation data and transfers finite and infinite shear evaluation bounds while controlling height, degree, and integrated reduction order. -/

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
/-- Prime weighted digit comparisons control the distance between the global divisor evaluation at a finite shear direction and the target filtration. -/
theorem dist_shear_eval_le_of_local_lifts (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hProfileCapGeOne : 1 ≤ exclSet)
    (profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < suppCut)
    (supp_cut_le_prime : ∀ P ∈ ω.S, suppCut ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
      b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ) {k : ℕ} (hk : 3 ≤ k)
    (profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.HasFiniteSupportBound ω) (data_const_le_T : w.fieldConstant ≤ T)
    (exists_mod_approx : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (u : 𝓞 L) (hu : ∀ v, indexedStep • u ≠ ((cN v : ℤ) : 𝓞 L)) (hLogShearHouseLe : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (nodes_inj_mod_most_primes : ω.HasSmallExceptionalPrimeWeight ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.readIndexedCoordinate P 1 (indexedStep • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k) (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B)
    (node_prime_approx : ∀ v, ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n τ E V → dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
        (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : DigitSampleSpace → 𝓞 L} {τ₀ τ' exceptionalPrimeWeight : ℝ} (hOpenNeighborhood : Loc V₀)
    (hShearMismatchProb : uniformEventProb (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.slopeMoment = 0) (hxA : w.HasNearbyRationalFiltration x R B e)
    (hx : ω.HasSmallExceptionalPrimeWeight exceptionalPrimeWeight fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.assembleDigitBox P n b E') ≤ e)
    (hε : exceptionalPrimeWeight + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hSmallProbParam : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (((indexedStep • u : 𝓞 L) : L), 1)).centerBySlopeMoment) x ≤ 3 * (e₁ + e) + 2 * exclSet * T / k + 10 := open GaloisShearLifts Finset Function OnePoint NumberField Real PrimeWeightDistribution.HasSmallExceptionalPrimeWeight in by
  have hIndexPos : 0 < k := by omega
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast hIndexPos
  have hScaleProductBound := zero_lt_one.trans_le hCastLower
  let v0 := Fin.mk 0 hIndexPos
  have hB0 := (w.number_field_filtration_degree_nonneg (hfin v0)).trans (hD v0)
  let a := indexedStep • u
  let integralNodeMatrices v := upperUnipotentShearMatrix (cN v : 𝓞 L)
  let radius := univ.sup D.R
  have hNodeRadiusLeSup v : D.R v ≤ radius := le_sup (mem_univ v)
  let nd v : OnePoint L := (cN v : L)
  let nodeValue := extend nd D.z 0
  have hNodeValue v : nodeValue (nd v) = D.z v :=
    Injective.extend_apply (fun _ _ h ↦ hc (by exact_mod_cast coe_injective h)) _ _ v
  let F := specializedLineFiltration nd nodeValue radius (a : L)
  rw [← show F = D.divisorFiltration.evaluationFiber ((a : L), 1) from
    rounded_conv_eq_of_enumeration D _ _ _ nd (by simp) (fun v ↦ by
      simp [DivisorFiltrationData.windowLogLinearForm, hg, toF, upperUnipotentShearMatrix, nd, toRealCoordinates])
      (fun v ↦ (hNodeValue v).symm) hNodeRadiusLeSup (a : L)]
  have hMatrixDetNeZero v : (integralNodeMatrices v).det = 1 := by
    simp [integralNodeMatrices, Matrix.det_fin_two, upperUnipotentShearMatrix]
  have hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0 := by
    intro v v' h
    simpa [integralNodeMatrices, upperUnipotentShearMatrix, neg_add_eq_sub, sub_eq_zero] using fun e : cN v = cN v' ↦ h (hc e)
  let Hc := univ.sup (fun v ↦ (cN v).natAbs) + 1
  let roundedHouseSucc := ⌈house (a : L)⌉₊ + 1
  let Hn := Hc * roundedHouseSucc
  have hOneLeHouseBound : 0 < Hn := by positivity
  have hH (v i l) : house (integralNodeMatrices v i l : L) ≤ Hn := by
    obtain ⟨y, hy, h⟩ := int_node_matrix_entry_bound (L := L) (cN v) i l
    dsimp [integralNodeMatrices]
    rw [hy, house_int_cast_natAbs]
    exact_mod_cast h.trans ((Nat.succ_le_succ (le_sup (f := fun v ↦ (cN v).natAbs) (mem_univ v))).trans
      (Nat.le_mul_of_pos_right Hc (Nat.succ_pos _)))
  have hShearHouseNonneg := house_nonneg (a : L)
  have hp₁ : house (a : L) ≤ Hn := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.le_succ _).trans (Nat.le_mul_of_pos_left roundedHouseSucc (Nat.succ_pos _))
  have hoff v : integralNodeMatrices v 0 0 * a + integralNodeMatrices v 0 1 * 1 ≠ 0 := by
    simpa [integralNodeMatrices, upperUnipotentShearMatrix, ← sub_eq_add_neg, sub_eq_zero] using hu v
  have hNodeMatricesAnnihilate v :=
    shear_matrix_annihilates_affine_node (algebraMap (𝓞 L) L) (cN v)
  have hNodeFiltrationsFinitelyGenerated v : w.IsFinitelyGeneratedFiltration (nodeValue (nd v)) :=
    (hNodeValue v).symm ▸ hfin v
  have hNodeFiltrationsIntegral v : IsBoundedIntegralFiltration (nodeValue (nd v)) radius :=
    (hNodeValue v).symm ▸ (D.int v).mono (hNodeRadiusLeSup v)
  obtain ⟨hFf, hRange, -, squaredNormExcess, hLocalDefectNonneg, hDivisorLocalDefectBudget, hGoodRedDistBound⟩ :=
    rounded_conv_local_defect_bounds w integralNodeMatrices hMatrixDetNeZero hap hOneLeHouseBound hH (p := (a, 1))
      isCoprime_one_right hp₁ (by
        simpa [TransitionCoefficientHeights.field_house_one_eq] using (show (1 : ℝ) ≤ Hn by exact_mod_cast hOneLeHouseBound)) hoff nd hNodeMatricesAnnihilate nodeValue hNodeFiltrationsFinitelyGenerated hNodeFiltrationsIntegral (a : L) (by simp [toRealCoordinates])
  have hPointwiseDomination := rounded_conv_degree_le_at_affine_point w _ hMatrixDetNeZero hap hOneLeHouseBound hH a
    (by simpa only [mul_one] using hoff) nd hNodeMatricesAnnihilate nodeValue hNodeFiltrationsFinitelyGenerated
    hNodeFiltrationsIntegral (a : L) (by simp [toRealCoordinates])
  have hMaxNodeRadiusLe : (radius : ℝ) ≤ R := by
    obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ ⟨v0, mem_univ _⟩ D.R
    simpa [radius, hv] using hR v
  have hLogCombinedHeightLe : log Hn ≤ 2 * T + 1 := by
    simp only [Hn, Nat.cast_mul]
    rw [log_mul (by positivity) (by positivity)]
    linarith only [log_sup_int_abs_add_one_le hIndexPos cN log_node_abs_le_sq,
      log_ceil_add_one_le_add_one (T := T) hShearHouseNonneg (by rwa [FinitePointPairing.house_smul_ringOfIntegers])]
  generalize hS : ((k : ℝ) + 2) * (R + B + T + 100) = S at hΛ
  obtain ⟨hOneLeKernelSum, hRadiusBudget, hDegreeSumBudget, hNodeComparisonBudget, hFieldBudget, hRS, hBasisCardLeBudget, hL, hFirstLogBudget, hL2, hSecondLogBudget⟩ :=
    exists_scale_budget (by exact_mod_cast hk) (by exact_mod_cast Nat.eq_zero_or_pos radius) hMaxNodeRadiusLe hB0 hT data_const_le_T
      (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos) hcard
      (by exact_mod_cast hOneLeHouseBound) hLogCombinedHeightLe hShearHouseNonneg hp₁ hS.symm
  have hS1 : 1 ≤ S := by linarith
  have hTotalPositive : 0 < S := zero_lt_one.trans_le hS1
  have hSumNodeDegLe : ∑ v, w.numberFieldFiltrationDegree (nodeValue (nd v)) ≤ k * B := by
    simpa [hNodeValue, nsmul_eq_mul] using sum_le_sum (s := univ) (fun v _ ↦ hD v)
  have hBudget {X} := mul_sq_mul_le_scale_pow_four (X := X) hFieldBudget (by positivity) hRadiusBudget
  set κ := (k : ℝ≥0)⁻¹ with hκ
  have hKappaFormula : (κ : ℝ) = (k : ℝ)⁻¹ := rfl
  have hCentered := ((Ext.IsRat.centerBySlopeMoment hFf hRange).smul κ).mono
    (R' := 2 * radius) (B' := 2 * S ^ 4) (by
      rw [hKappaFormula, inv_mul_le_iff₀ hScaleProductBound]
      linarith only [(hRange.radial_norm_le_support_radius (RationalFiltrations.total_valuation_eq_one w.toExt)).2]) (by
      rw [hKappaFormula]
      refine (mul_le_of_le_one_left (w.number_field_filtration_degree_nonneg hFf) (inv_le_one_of_one_le₀ hCastLower)).trans ?_
      linarith only [hPointwiseDomination, hSumNodeDegLe, hBudget hSecondLogBudget hL2, hDegreeSumBudget, le_self_pow₀ (n := 4) hS1 (by decide)])
  generalize hK : (1 : ℝ) / (8 * S) = K
  have hDefectThresholdPos : 0 < K := by rw [← hK]; positivity
  have hSK : 8 * S * K = 1 := by rw [← hK]; field_simp
  have hRatio {N} := subgrad_le_of_step_shift_bound (N := N) hOneLeKernelSum hΛ
  have hGridSumRangeUpper i (hi : i ≤ 6 := by decide) := pow_le_pow_right₀ hS1 hi
  have hSmallDefect := mono ω
    (w.exceptional_weight_of_local_weight_sum hω squaredNormExcess hLocalDefectNonneg
      (B := 2 * S * (S + S ^ 4)) (fun T' ↦ by
        refine (hDivisorLocalDefectBudget T').trans
          ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
        · linarith only [hBudget hFirstLogBudget hL, hSumNodeDegLe, hDegreeSumBudget]
        · linarith) hDefectThresholdPos)
    (ε' := 1 / 8) (by
      rw [← hK]
      apply hRatio
      calc
        _ ≤ S * (2 * S * (S + S ^ 4)) := by gcongr
        _ ≤ _ := by linarith only [hGridSumRangeUpper 3, pow_nonneg hTotalPositive.le 6]) (fun _ _ ↦ id)
  have hGoodPrimes := exceptional_bound_of_comparison ω
    (exceptional_bound_of_comparison ω (exceptional_bound_of_comparison ω hx
      (ω.exceptional_weight_finset_forall univ _ _ (fun v _ ↦ node_prime_approx v))) nodes_inj_mod_most_primes) hSmallDefect
  have hc0 := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  have hdist := w.dist_le_of_most_reductions_close (η := e₁ + e + 2 * exclSet * T / k + 1)
    (S := S) (K := K) (δ := 1 / 4) hxA ⟨_, hCentered, (dist_self _).le⟩ (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) radius]) (by linarith) hDefectThresholdPos ω hω
    (mono ω hGoodPrimes le_rfl (by
      rintro P hP ⟨⟨⟨hxP, hNodeApprox⟩, hInj, hOffNode⟩, hDefect⟩
      have hCoordinate := hω hP
      have h7 := ω.seven_le_supported_prime P hP
      obtain ⟨E, hE⟩ := exists_mod_approx P hP
      obtain ⟨E', hCoupled, hShearEval⟩ := exists_shear_coupled_digit_samples w P hCoordinate h7 j indexedStep b hb heq V E hE u hShearMismatchProb hτ' hτ
      obtain ⟨s, hsn, hsK⟩ := exists_int_digit_and_residue_lift w hCoordinate n a
      have hcP : Injective fun v ↦ (cN v : primeFieldAlgClosure P) := fun _ _ h ↦
        hInj ((algebraMap (ZMod P) (primeFieldAlgClosure P)).injective (by simpa using h))
      let targetNodes v : OnePoint (primeFieldAlgClosure P) := (cN v : primeFieldAlgClosure P)
      let z' (t : OnePoint (primeFieldAlgClosure P)) :=
        if h : ∃ v, targetNodes v = t then w.reducedSubspaceHom P (D.z h.choose) else 0
      have hz v : z' (targetNodes v) = w.reducedSubspaceHom P (D.z v) := by
        simpa only [z', extend_def, Pi.zero_apply] using
          Injective.extend_apply (fun _ _ h ↦ hcP (coe_injective h)) (fun v ↦ w.reducedSubspaceHom P (D.z v)) 0 v
      let sp : OnePoint (primeFieldAlgClosure P) := (s : primeFieldAlgClosure P)
      let reducedConv := integerNodeProjectiveConv (P : ℕ) cN (fun v ↦ w.reducedSubspaceHom P (D.z v)) s
      have hf : specializedLineFiltration targetNodes z' radius sp = reducedConv := by
        unfold specializedLineFiltration reducedConv integerNodeProjectiveConv
        refine (projective_conv_eq_rounded (P : ℕ) (univ.image targetNodes) z' sp ?_).symm
        intro t ht
        obtain ⟨v, -, rfl⟩ := mem_image.1 ht
        rw [hz]
        exact w.reduced_subspace_hom_preserves_level hCoordinate ((D.int v).mono (hNodeRadiusLeSup v))
      have hd : dist (w.reducedSubspaceHom P F) reducedConv ≤ 1 := by
        refine le_one_of_sq_le_half ?_ le_rfl dist_nonneg
        rw [w.reduced_subspace_hom_eq_reduce hCoordinate, ← hf]
        refine (hGoodRedDistBound _ ?_ ?_ _ ?_ _ ?_ _ ?_).trans ?_
        · intro v v' h
          change w.ι P hCoordinate _ ≠ 0
          simpa [integralNodeMatrices, upperUnipotentShearMatrix, map_sub, neg_add_eq_sub, sub_eq_zero] using fun e ↦ h (hcP e)
        · intro v h
          change w.ι P hCoordinate _ = 0 at h
          have h0 := (w.residue_embedding_eq_zero_iff_level_one hCoordinate (a - (cN v : 𝓞 L))).1 (by
            simpa [integralNodeMatrices, upperUnipotentShearMatrix, sub_eq_add_neg] using h)
          rw [map_sub, w.prime_power_residue_intCast hCoordinate] at h0
          exact hOffNode v (sub_eq_zero.mp h0)
        · exact fun v ↦ shear_matrix_annihilates_affine_node _ (cN v)
        · intro v
          rw [hz, hNodeValue, w.reduced_subspace_hom_eq_reduce hCoordinate]
        · change (s : primeFieldAlgClosure P) * w.ι P hCoordinate 1 = 1 * w.ι P hCoordinate a
          simpa using hsK
        · linarith only [hSK, mul_le_mul hRadiusBudget (hDefect hCoordinate).le (hLocalDefectNonneg _) hTotalPositive.le]
      have hpr := fiber_fourier_shear_interpolation w P hCoordinate h7 (e := e) hT (hn P hP) j indexedStep (by
            simpa only [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L),
              IsGalois.card_aut_eq_finrank ℚ L, ← w.card_basis_index_eq_finrank, mul_comm] using hcard) b hb hProfileCapGeOne profile_le_max_bound
        (fun i m μ h ↦ And.imp_right (·.trans_le (supp_cut_le_prime P hP)) (hsupp i m μ h)) hint hk profile_gap_bounds
        E (by convert hE.1) cN hInj D.z (fun v ↦ hNodeApprox v (mem_univ v) E hE) s x (by
          rw [hsn, ← hShearEval]
          exact hxP E' hCoupled)
      have hc1 := (centered_dist_le_dist (by simpa using subspace_lattice_rank_eq_card_mul (ρ := Unit) (w.A.res P).mass)
        (w.reducedSubspaceHom P F) (by simpa [ValuedFiltration.slope_moment_smul, hx₀] using
          (w.reduced_subspace_hom_mean_norm hCoordinate ((k : ℝ≥0) • x)).1)).1.trans
        ((dist_triangle _ _ _).trans (add_le_add hd hpr))
      have hxk := inv_smul_smul₀ (show (k : ℝ≥0) ≠ 0 by positivity) (w.reducedSubspaceHom P x)
      rw [← w.reduced_subspace_hom_smul, ← hκ] at hxk
      rw [dist_comm, w.reduced_subspace_hom_smul, w.reduced_subspace_hom_centered, ← hxk, dist_scale_cone_points, hKappaFormula,
        inv_mul_le_iff₀ hScaleProductBound]
      linarith only [hc1, hCastLower, div_mul_cancel₀ (2 * exclSet * T) hScaleProductBound.ne'])) (by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hK]
      refine lt_of_le_of_lt (add_le_add le_rfl (hRatio ?_)) ?_
      · calc
          _ ≤ S * (S + 2 * S ^ 4 + S * S * (2 * S / (1 / 4))) := by gcongr
          _ ≤ _ := by linarith only [hGridSumRangeUpper 2, hGridSumRangeUpper 4,
            hGridSumRangeUpper 5, pow_nonneg hTotalPositive.le 6]
      · linarith)
  have hnneg {d Q} (h : ω.HasSmallExceptionalPrimeWeight d Q) : 0 ≤ d :=
    (sum_nonneg fun P _ ↦ ω.nonneg P).trans h
  obtain ⟨P, hP, hQ⟩ := (node_prime_approx v0).exists (ω := ω) (by
    linarith only [hε, hnneg hx, mul_nonneg hScaleProductBound.le (hnneg nodes_inj_mod_most_primes)])
  obtain ⟨E, hE⟩ := exists_mod_approx P hP
  rw [hSK, sqrt_one, dist_comm] at hdist
  linarith only [hdist, dist_nonneg.trans (hQ E hE)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiberFourierInterpolation
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- At infinity, projective convolution of the extended node values equals the real place Fourier kernel of the periodic function. -/
theorem projective_conv_infty_eq_fourier_kernel {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') :
    projectiveConv p (Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (fun s => if h : ∃ v, ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = s then x (c h.choose) else 0) OnePoint.infty =
      realPlaceFourierKernel p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendFamilyToOnePoint x) OnePoint.infty := by
  have hResidueEmbeddingInjective : Function.Injective (algebraMap (ZMod p) (PrimeFieldClosure p)) := (algebraMap (ZMod p) (PrimeFieldClosure p)).injective
  have hcast : ∀ n : ℤ, primePointEmbedding (K := PrimeFieldClosure p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    intro n
    simp [primePointEmbedding, map_intCast]
  have hinf : primePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl
  unfold realPlaceFourierKernel
  rw [hinf]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (primePointEmbedding (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply projective_conv_congr_nodes
  intro v statusFlagWeight
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
  have hex : ∃ i', ((c i' : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : PrimeFieldClosure p)) = (c i : PrimeFieldClosure p) := OnePoint.coe_injective hex.choose_spec
    apply hResidueEmbeddingInjective
    simpa [map_intCast] using h2
  rw [hi]
  have hinv : Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective _
  simp only [hinv, extendFamilyToOnePoint, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem digit_filtration_reindex_equiv {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsBoundedDecreasingDigitProfile n (a k)) {F : DigitSampleSpace → κ → ZMod (p ^ n)} (hF : IsLocallyUniform F) :
    Cone.assembleDigitBox S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.assembleDigitBox S n a F := by
  have hU := (locally_uniform_pi_iff (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family hU.2 (x := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.prime_power_digit_replication_family S (ha k)).replication_bound _ (hU.1 k), (Cone.prime_power_digit_replication_family S (ha k)).eqv.idempotent_fixes_image (hU.1 k)⟩
  have h := hCone.finset_box_map_embedding e.toEmbedding (t := Finset.univ) (u := fun k => assemblePrimePowerDigitFiltration S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

open Classical in
/-- For interleaved digit profiles with separated nodes, the projective interpolation comparison holds in the prime fiber. -/
theorem fiber_projective_shear_comparison (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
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
    (x : w.W.M.F)
    (hx : dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.assembleDigitBox P n (b ∘ Equiv.swap (none, indexedStep) (some (.inr j), indexedStep)) E) ≤ e) :
    dist (projectiveConv (P : ℕ) (Finset.univ.image fun v => ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)))
        (fun s => if h : ∃ v, ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = s then w.reducedSubspaceHom P (z h.choose) else 0)
        OnePoint.infty)
      (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * exclSet * T + k * e := by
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
  have three_le_node_count : 3 ≤ N.card := hNcard ▸ hk
  have hInverseTransformScore : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / N.card ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ := by
    intro m μ hd
    rw [hNcard]
    exact profile_gap_bounds m μ hd
  have hTermLowerNonneg : 0 < exclSet := by linarith
  have hw := shear_family_fourier_norm_bounds (w.sys P h7) b N w.explicit_digit_interval_criteria hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN three_le_node_count hInverseTransformScore hTermLowerNonneg E hE
  have hinf := dist_fourier_infty_swap_le (w.sys P h7) b N w.explicit_digit_interval_criteria hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN three_le_node_count hInverseTransformScore
    hTermLowerNonneg E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, -⟩ := hw
  rw [hNcard] at hinf
  have hDigitAssemblyIdentity : ∀ s : ℤ, w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).levelSliceRel (x' s) := by
    intro s
    rw [ShuktaAnalysis.ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice w.toRationalShuktaData P h7]
    rfl
  set N' : Finset (OnePoint (primeFieldAlgClosure P)) := Finset.univ.image fun v => ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) with hN'
  set y : OnePoint (primeFieldAlgClosure P) → (w.core P).W'.M.F :=
    fun s => if h : ∃ v, ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = s then x' (c h.choose) else 0 with hy
  set M₀ : (w.core P).W'.M.F := Cone.assembleDigitBox (w.sys P h7) n b
    (fun ω α => E (Equiv.swap (none, indexedStep) (some (.inr j), indexedStep) α) ω) with hBoundOrExpansion
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (node_prime_approx ⟨0, hIndexPos⟩)
  have e1 : dist (projectiveConv (P : ℕ) N'
      (fun s => if h : ∃ v, ((c v : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = s then w.reducedSubspaceHom P (z h.choose) else 0)
      OnePoint.infty) (projectiveConv (P : ℕ) N' (fun s => (w.core P).levelSliceRel (y s)) OnePoint.infty) ≤ k * e₁ := by
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ N', e₁ := by
          apply Finset.sum_le_sum
          intro v statusFlagWeight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
          have hex : ∃ i', ((c i' : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = ((c i : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := ⟨i, rfl⟩
          simp only [hy]
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          rw [← hDigitAssemblyIdentity]
          exact node_prime_approx _
      _ = N'.card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (projectiveConv (P : ℕ) N' (fun s => (w.core P).levelSliceRel (y s)) OnePoint.infty)
      ((w.core P).levelSliceRel ((k : ℝ≥0) • M₀)) ≤ 2 * exclSet * T := by
    have hh : projectiveConv (P : ℕ) N' (fun s => (w.core P).levelSliceRel (y s)) OnePoint.infty =
        (w.core P).levelSliceRel (projectiveConv (P : ℕ) N' y OnePoint.infty) :=
      projective_conv_map_hom (P : ℕ) N' y OnePoint.infty (w.core P).φ ((w.core P).subspaceRank Unit)
    have hR' : projectiveConv (P : ℕ) N' y OnePoint.infty = realPlaceFourierKernel (P : ℕ) N (extendFamilyToOnePoint x') OnePoint.infty :=
      projective_conv_infty_eq_fourier_kernel c hc x' hcong
    rw [hh, (w.core P).isometry_core_filtration_map.dist_eq, hR']
    exact hinf
  have hFirstDerivedBound : dist ((w.core P).levelSliceRel ((k : ℝ≥0) • M₀)) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).levelSliceRel ((k : ℝ≥0) • M₀) = (k : ℝ≥0) • (w.core P).levelSliceRel M₀ := by
      simp only [Core.levelSliceRel]
      exact RankedSubspaceSystem.map_filtration_smul _ _ _ _
    have hRealPartFormula := digit_filtration_reindex_equiv (w.sys P h7) (Equiv.swap (none, indexedStep) (some (.inr j), indexedStep))
      (a := b ∘ Equiv.swap (none, indexedStep) (some (.inr j), indexedStep)) (fun _ => hb _) hE
    simp only [Function.comp_apply, Equiv.swap_apply_self] at hRealPartFormula
    have hM : (w.core P).levelSliceRel M₀ = w.toRationalShuktaData.assembleDigitBox P n (b ∘ Equiv.swap (none, indexedStep) (some (.inr j), indexedStep)) E := by
      rw [ShuktaAnalysis.ShuktaAnalyticData.specialFiberMultiDigit_eq_core_levelSlice w.toRationalShuktaData P h7, hBoundOrExpansion, hRealPartFormula]
      rfl
    rw [hi, w.reduced_subspace_hom_smul P, MetricCone.dist_scale_cone_points, dist_comm, hM]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ _ := dist_triangle4 _ (projectiveConv (P : ℕ) N' (fun s => (w.core P).levelSliceRel (y s)) OnePoint.infty)
        ((w.core P).levelSliceRel ((k : ℝ≥0) • M₀)) _
    _ ≤ k * e₁ + 2 * exclSet * T + k * e := by linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FiberFourierInterpolation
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

theorem subgrad_le_of_large_step_shift {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hQuantityNonneg : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have hScalePowSevenNonneg : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have hPullbackComparison : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right hPullbackComparison hScalePowSevenNonneg
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have hPenaltyNonneg : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem house_shear_entry_le (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((upperUnipotentShearMatrix ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [upperUnipotentShearMatrix, h0, h1, ha] <;> linarith

theorem int_shear_first_row_det (a a' : ℤ) :
    upperUnipotentShearMatrix ((a : ℤ) : 𝓞 L) 0 0 * upperUnipotentShearMatrix ((a' : ℤ) : 𝓞 L) 0 1 - upperUnipotentShearMatrix ((a : ℤ) : 𝓞 L) 0 1 * upperUnipotentShearMatrix ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [upperUnipotentShearMatrix]
  ring

/-- The chosen scale budget bounds the sample count, radius, degree cost, and the products needed for interpolation. -/
theorem interpolation_scale_budget_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem dist_le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

/-- The logarithms of the two height and sample radius products are bounded by the interpolation scale budget and twice that budget, respectively. -/
theorem log_interpolation_products_le_budget {Hn k rowKernel : ℕ} {T R B BucketPayloadArray : ℝ} (hCombinedHeightPos : (0 : ℝ) < Hn) (hScaleProductBound : (0 : ℝ) < k) (hTotalPositive : 0 < BucketPayloadArray)
    (hLogCombinedHeightLe : Real.log Hn ≤ T) (hMaxNodeRadiusLe : (rowKernel : ℝ) ≤ R) (hWeightedIntegrandEstimate : (k : ℝ) + T + R + B + 1 ≤ BucketPayloadArray) (hB0 : 0 ≤ B)
    (hSampleRadiusProductLe : (k : ℝ) * rowKernel ≤ BucketPayloadArray) (hCastLower : (1 : ℝ) ≤ k) (hZeroCondition : 0 ≤ R) :
    Real.log (2 * Hn * k * rowKernel) ≤ BucketPayloadArray ∧ Real.log (2 * Hn * ((k : ℝ) * rowKernel + 1)) ≤ 2 * BucketPayloadArray := by
  have scaled_q_le_row_capacity : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * rowKernel) ≤ BucketPayloadArray := by
    rcases Nat.eq_zero_or_pos rowKernel with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact hTotalPositive.le
    · have hOneLeNormRoot : (1 : ℝ) ≤ rowKernel := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos hCombinedHeightPos) hScaleProductBound).ne' (lt_of_lt_of_le one_pos hOneLeNormRoot).ne',
        Real.log_mul (mul_pos two_pos         hCombinedHeightPos).ne' hScaleProductBound.ne', Real.log_mul two_ne_zero hCombinedHeightPos.ne']
      have hReverseComparison := Real.log_le_sub_one_of_pos hScaleProductBound
      have hLogLeSubOne := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeNormRoot)
      linarith only [scaled_q_le_row_capacity, hReverseComparison, hLogLeSubOne, hLogCombinedHeightLe, hMaxNodeRadiusLe, hWeightedIntegrandEstimate, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * rowKernel + 1)) ≤ 2 * BucketPayloadArray := by
    have hp1 : (0 : ℝ) < (k : ℝ) * rowKernel + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos hCombinedHeightPos).ne' hp1.ne', Real.log_mul two_ne_zero hCombinedHeightPos.ne']
    have code_count_le_two_pow_time := Real.log_le_sub_one_of_pos hp1
    linarith only [scaled_q_le_row_capacity, code_count_le_two_pow_time, hLogCombinedHeightLe, hSampleRadiusProductLe, hWeightedIntegrandEstimate, hCastLower, hZeroCondition, hB0]
  exact ⟨hL, hL2⟩

/-- The normalized interpolation subgradient bound is at most one eighth when the prime weight scale dominates the tenth power of the budget. -/
theorem subgrad_le_of_interpolation_budget {D c B BucketPayloadArray K Λ k T R : ℝ} (hK : K = 1 / (8 * BucketPayloadArray)) (hOneLeKernelSum : 300 ≤ BucketPayloadArray) (hΛ : BucketPayloadArray ^ 10 ≤ Λ)
    (hComplexityLeBudget : c ≤ BucketPayloadArray) (hWeightedIntegrandEstimate : k + T + R + B + 1 ≤ BucketPayloadArray) (hCastLower : 1 ≤ k) (hZeroCondition : 0 ≤ R) (hTargetNonzero : 0 ≤ T) (hS1 : 1 ≤ BucketPayloadArray)
    (hCubicGrowthBound : BucketPayloadArray ≤ BucketPayloadArray ^ 4) (hChosenConstantNonneg : 0 ≤ D) (hBasisCardLeBudget : D ≤ BucketPayloadArray) (hTotalPositive : 0 < BucketPayloadArray) :
    D * (B + 4 * BucketPayloadArray ^ 4 + c * BucketPayloadArray * (2 * BucketPayloadArray / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine subgrad_le_of_large_step_shift hOneLeKernelSum hΛ ?_
  have e : c * BucketPayloadArray * (2 * BucketPayloadArray / (1 / 4)) = c * (8 * BucketPayloadArray ^ 2) := by ring
  have hPositiveMargin : c * (8 * BucketPayloadArray ^ 2) ≤ BucketPayloadArray * (8 * BucketPayloadArray ^ 2) := mul_le_mul_of_nonneg_right hComplexityLeBudget (by positivity)
  have hDegreeCostLeScaleBudget : B ≤ BucketPayloadArray := by linarith only [hWeightedIntegrandEstimate, hCastLower, hZeroCondition, hTargetNonzero]
  have hThreeQuarterBound : BucketPayloadArray ^ 3 ≤ BucketPayloadArray ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hFirstDerivedBound : BucketPayloadArray * (8 * BucketPayloadArray ^ 2) = 8 * BucketPayloadArray ^ 3 := by ring
  have hTorsionOrPointwiseSum : B + 4 * BucketPayloadArray ^ 4 + c * BucketPayloadArray * (2 * BucketPayloadArray / (1 / 4)) ≤ 13 * BucketPayloadArray ^ 4 := by
    linarith only [e, hPositiveMargin, hFirstDerivedBound, hThreeQuarterBound, hDegreeCostLeScaleBudget, hCubicGrowthBound]
  have h1 := mul_le_mul_of_nonneg_left hTorsionOrPointwiseSum hChosenConstantNonneg
  have h2 : D * (13 * BucketPayloadArray ^ 4) ≤ BucketPayloadArray * (13 * BucketPayloadArray ^ 4) := mul_le_mul_of_nonneg_right hBasisCardLeBudget (by positivity)
  have hOutputRelation : BucketPayloadArray * (13 * BucketPayloadArray ^ 4) = 13 * BucketPayloadArray ^ 5 := by ring
  have hPowLowerBound : BucketPayloadArray ^ 5 ≤ BucketPayloadArray ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, hOutputRelation, hPowLowerBound, pow_nonneg hTotalPositive.le 6]

theorem pairing_budget_le_scale_quintic {k r s c l S B : ℝ} (hComplexityLeBudget : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (hTotalPositive : 0 < S)
    (hRequiredLowerEstimate : 1 ≤ c) (hL : l ≤ S) (hSumNodeDegLe : s ≤ k * B) (hBS : k * B ≤ S) (hSampleRadiusProductLe : k * r ≤ S) (hs0 : 0 ≤ s)
    (hPositiveLimitOrScale : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul hComplexityLeBudget hsq (sq_nonneg _) hTotalPositive.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [hRequiredLowerEstimate]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb hTotalPositive.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have hTorsionOrPointwiseSum : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, hSumNodeDegLe, hBS]
  have hDyadicGrowthLower : 2 * k * r ≤ 2 * S := by linarith only [hSampleRadiusProductLe]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right hDyadicGrowthLower (by linarith only [hs0, hPositiveLimitOrScale])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left hTorsionOrPointwiseSum (by linarith only [hTotalPositive])

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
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
set_option maxHeartbeats 800000 in
/-- Prime weighted digit comparisons control the distance between the global divisor evaluation at infinity and the target with swapped digit profiles. -/
theorem dist_infty_eval_le_of_local_lifts (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hProfileCapGeOne : 1 ≤ exclSet)
    (profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < suppCut)
    (supp_cut_le_prime : ∀ P ∈ ω.S, suppCut ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
      b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ) {k : ℕ} (hk : 3 ≤ k)
    (profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ indexedStep → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.HasFiniteSupportBound ω) (data_const_le_T : w.fieldConstant ≤ T)
    (exists_mod_approx : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (nodes_inj_mod_most_primes : ω.HasSmallExceptionalPrimeWeight ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k) (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B)
    (node_prime_approx : ∀ v, ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n τ E V → dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
        (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {exceptionalPrimeWeight : ℝ} {x : w.W.M.F} (hx₀ : x.slopeMoment = 0) (hxA : w.HasNearbyRationalFiltration x R B e)
    (hx : ω.HasSmallExceptionalPrimeWeight exceptionalPrimeWeight fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n),
      w.IsApproximateGaloisResidueFamily P n τ E' V →
      dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.assembleDigitBox P n (b ∘ Equiv.swap (none, indexedStep) (some (.inr j), indexedStep)) E') ≤ e)
    (hε : exceptionalPrimeWeight + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hSmallProbParam : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.divisorFiltration.evaluationFiber (1, 0)).centerBySlopeMoment) x ≤ 3 * (e₁ + e) + 2 * exclSet * T / k + 10 := by
  classical
  have hLiftedPrimeScaleBound : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have hIndexPos : 0 < k := by omega
  have hScaleProductBound : (0 : ℝ) < k := by exact_mod_cast hIndexPos
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.number_field_filtration_degree_nonneg (hfin ⟨0, hIndexPos⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hZeroCondition : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hIndexPos⟩)
  have hTargetNonzero : 0 ≤ T := by linarith only [hT]
  have hOptionalDigitCardGeOne : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hBasisCardLeScale : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, hOptionalDigitCardGeOne, hD1]
  have hRequiredLowerEstimate : 1 ≤ w.fieldConstant := hD1.trans w.card_basis_index_le_field_constant
  have hCardinalityLowerBoundOrEq : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.card_basis_index_eq_finrank]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => upperUnipotentShearMatrix (((cN v : ℤ)) : 𝓞 L) with hZeroComparison
  set rowKernel : ℕ := Finset.univ.sup D.R with hStructuralCompatibility
  have hNodeRadiusLeSup : ∀ v, D.R v ≤ rowKernel := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have hProjectiveNodesInjective : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set queryKeyOf : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with hNodeExtensionDef
  have hGeodesicDistSymm : ∀ v, queryKeyOf (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [hNodeExtensionDef, dif_pos hex]
    rw [hProjectiveNodesInjective hex.choose_spec]
  have hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1 := by
    intro v
    simp [hZeroComparison, upperUnipotentShearMatrix, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0 := by
    intro v v' hChannelOrSizeRelation
    simp only [hZeroComparison]
    rw [int_shear_first_row_det]
    intro h
    apply hChannelOrSizeRelation
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with hScaledSizeComparison
  have hOneLeHouseBound : 1 ≤ Hn := by omega
  have hCoeffAbsAddOneLeHeight : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [hScaledSizeComparison]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((integralNodeMatrices v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (house_shear_entry_le (cN v) i i').trans (hCoeffAbsAddOneLeHeight v)
  have hCombinedHeightRealGeOne : (1 : ℝ) ≤ Hn := by exact_mod_cast hOneLeHouseBound
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact hCombinedHeightRealGeOne
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, integralNodeMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + integralNodeMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [hZeroComparison, upperUnipotentShearMatrix]
  have hNodeMatricesAnnihilate : ∀ v, mappedFirstRowForm (algebraMap (𝓞 L) L) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0 := by
    intro v
    simp [mappedFirstRowForm, hZeroComparison, upperUnipotentShearMatrix, hnd, PolynomialFiltrations.toRealCoordinates]
  have hNodeFiltrationsFinitelyGenerated : ∀ v, w.IsFinitelyGeneratedFiltration (queryKeyOf (nd v)) := fun v => by rw [hGeodesicDistSymm]; exact hfin v
  have hNodeFiltrationsIntegral : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (queryKeyOf (nd v)) rowKernel := fun v => by rw [hGeodesicDistSymm]; exact (D.int v).mono (hNodeRadiusLeSup v)
  obtain ⟨hFf, hOtherCoordsUniform, hThresholdSetsMeasurable, squaredNormExcess, hLocalDefectNonneg, hDivisorLocalDefectBudget, hGoodRedDistBound⟩ := rounded_conv_local_defect_bounds w integralNodeMatrices hMatrixDetNeZero hap hOneLeHouseBound hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd hNodeMatricesAnnihilate queryKeyOf hNodeFiltrationsFinitelyGenerated hNodeFiltrationsIntegral OnePoint.infty (by simp [PolynomialFiltrations.toRealCoordinates])
  have hPointwiseDomination := rounded_conv_degree_le_of_int_pair w integralNodeMatrices hMatrixDetNeZero hap hOneLeHouseBound hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd hNodeMatricesAnnihilate queryKeyOf hNodeFiltrationsFinitelyGenerated hNodeFiltrationsIntegral OnePoint.infty (by simp [PolynomialFiltrations.toRealCoordinates])
  set F := specializedLineFiltration nd queryKeyOf rowKernel OnePoint.infty with hTransformedFunctionDef
  have hDivisorEvalAtTarget : D.divisorFiltration.evaluationFiber (1, 0) = F := by
    rw [hTransformedFunctionDef]
    unfold specializedLineFiltration
    rw [rounded_conv_eq_of_enumeration D (Finset.univ.image nd) queryKeyOf rowKernel nd (by simp)
      (fun v => by rw [frame_node_form_eq_mapped_row D (algebraMap (𝓞 L) L) (integralNodeMatrices := integralNodeMatrices) (fun v => hg v) v]; exact hNodeMatricesAnnihilate v)
      (fun v => (hGeodesicDistSymm v).symm) hNodeRadiusLeSup]
    rfl
  rw [hDivisorEvalAtTarget]
  have hMaxNodeRadiusLe : (rowKernel : ℝ) ≤ R := by
    obtain ⟨v, -, statusFlagWeight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hIndexPos⟩, Finset.mem_univ _⟩ D.R
    have e : (rowKernel : ℝ) = D.R v := by rw [hStructuralCompatibility, statusFlagWeight]
    rw [e]
    exact hR v
  have hLogCombinedHeightLe : Real.log Hn ≤ T := by
    obtain ⟨v, -, statusFlagWeight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hIndexPos⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [hScaledSizeComparison, statusFlagWeight]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact log_node_abs_le_sq v
  set BucketPayloadArray : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with hBucketPayloadArrayEq
  have hLambdaComparison : PLift (BucketPayloadArray ^ 10 ≤ ω.Λ) := hLiftedPrimeScaleBound
  have hNormRootPos : (0 : ℝ) ≤ rowKernel := Nat.cast_nonneg _
  obtain ⟨hOneLeKernelSum, hWeightedIntegrandEstimate, hBS, hSampleRadiusProductLe, hDoubleRadiusAddOneLeBudget⟩ : 300 ≤ BucketPayloadArray ∧ (k : ℝ) + T + R + B + 1 ≤ BucketPayloadArray ∧ (k : ℝ) * B ≤ BucketPayloadArray ∧
      (k : ℝ) * rowKernel ≤ BucketPayloadArray ∧ 2 * R + 1 ≤ BucketPayloadArray := interpolation_scale_budget_bounds (by exact_mod_cast hk) hZeroCondition hB0 hT hMaxNodeRadiusLe
  clear_value BucketPayloadArray
  clear hBucketPayloadArrayEq
  have hTotalPositive : 0 < BucketPayloadArray := lt_of_lt_of_le (by norm_num) hOneLeKernelSum
  have hS1 : (1 : ℝ) ≤ BucketPayloadArray := by linarith only [hOneLeKernelSum]
  have hTS : T ≤ BucketPayloadArray := by linarith only [hWeightedIntegrandEstimate, hCastLower, hZeroCondition, hB0]
  have hComplexityLeBudget : w.fieldConstant ≤ BucketPayloadArray := data_const_le_T.trans hTS
  have hBasisCardLeBudget : (Fintype.card w.D : ℝ) ≤ BucketPayloadArray := hBasisCardLeScale.trans hTS
  have hSumNodeDegLe : ∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) ≤ k * B := by
    calc ∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hGeodesicDistSymm]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCombinedHeightPos : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hCombinedHeightRealGeOne
  obtain ⟨hL, hL2⟩ := log_interpolation_products_le_budget hCombinedHeightPos hScaleProductBound hTotalPositive hLogCombinedHeightLe hMaxNodeRadiusLe hWeightedIntegrandEstimate hB0 hSampleRadiusProductLe hCastLower hZeroCondition
  have hProjectiveHeightEstimate : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * rowKernel) ^ 2 ≤ BucketPayloadArray ^ 2 := pow_le_pow_left₀ (mul_nonneg hScaleProductBound.le hNormRootPos) hSampleRadiusProductLe 2
  have hCubicGrowthBound : BucketPayloadArray ≤ BucketPayloadArray ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.numberFieldFiltrationDegree F ≤ 4 * BucketPayloadArray ^ 4 := by
    have h1 : w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * rowKernel + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        BucketPayloadArray * BucketPayloadArray ^ 2 * (2 * BucketPayloadArray) := by
      rw [hProjectiveHeightEstimate, add_zero]
      have hLogArgumentGeOne : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * rowKernel + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [hCombinedHeightRealGeOne])
          (by linarith only [mul_nonneg hScaleProductBound.le hNormRootPos]))
      have ha : w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 ≤ BucketPayloadArray * BucketPayloadArray ^ 2 :=
        mul_le_mul hComplexityLeBudget hsq (sq_nonneg _) hTotalPositive.le
      exact mul_le_mul ha hL2 hLogArgumentGeOne (by positivity)
    have e : BucketPayloadArray * BucketPayloadArray ^ 2 * (2 * BucketPayloadArray) = 2 * BucketPayloadArray ^ 4 := by ring
    have h4 : 0 ≤ BucketPayloadArray ^ 4 := by positivity
    have hF' := hPointwiseDomination
    linarith only [hF', hSumNodeDegLe, hBS, h1, e, hCubicGrowthBound, h4]
  have hUnitTotalValuation : totalValuation (w.W.M.Sub Unit) = 1 := by
    rw [RankedSubspaceSystem.total_valuation_eq_total_mass]
    exact w.W.mass
  have hMeanEqNodeSum : |F.slopeMoment| ≤ k * rowKernel := (hOtherCoordsUniform.radial_norm_le_support_radius hUnitTotalValuation).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hKappaFormula : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hScaledCenterRational : w.IsRat (κ • F.centerBySlopeMoment) (2 * rowKernel) (4 * BucketPayloadArray ^ 4) := by
    have h := (Ext.IsRat.centerBySlopeMoment hFf hOtherCoordsUniform).smul κ
    refine h.mono ?_ ?_
    · rw [hKappaFormula, inv_mul_le_iff₀ hScaleProductBound]
      linarith only [hMeanEqNodeSum]
    · rw [hKappaFormula]
      have hInfinityFiltrationDegreeNonneg : 0 ≤ w.numberFieldFiltrationDegree F := w.number_field_filtration_degree_nonneg hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hCastLower) hInfinityFiltrationDegreeNonneg
      linarith only [this, hDF]
  have hCenteredEvalExactApprox : w.HasNearbyRationalFiltration (κ • F.centerBySlopeMoment) (2 * rowKernel) (4 * BucketPayloadArray ^ 4) 0 := ⟨_, hScaledCenterRational, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * BucketPayloadArray) with hK
  have hDefectThresholdPos : 0 < K := by positivity
  have hDivisorExceptionalPrimeWeight := w.exceptional_weight_of_local_weight_sum hω squaredNormExcess hLocalDefectNonneg hDivisorLocalDefectBudget hDefectThresholdPos
  have hClassOrNormalizationEq : ω.HasSmallExceptionalPrimeWeight (1 / 8) fun P => ∀ hP : P ∈ w.CoordinateSubspace, squaredNormExcess (w.selectedPair P hP) < K := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono (ω := ω) hDivisorExceptionalPrimeWeight ?_ (fun P _ h => h)
    refine subgrad_le_of_large_step_shift hOneLeKernelSum hLambdaComparison.down ?_
    have hs0 : 0 ≤ ∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) := Finset.sum_nonneg fun v _ => w.number_field_filtration_degree_nonneg (hNodeFiltrationsFinitelyGenerated v)
    have hPositiveLimitOrScale : 0 ≤ w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 * Real.log (2 * Hn * k * rowKernel) := by
      rcases Nat.eq_zero_or_pos rowKernel with h0 | hpos
      · rw [h0]; simp
      · have hOneLeNormRoot : (1 : ℝ) ≤ rowKernel := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [hRequiredLowerEstimate]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [hCombinedHeightRealGeOne]) hCastLower) hOneLeNormRoot
    have hX : 2 * (k : ℝ) * rowKernel * (∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) + w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 *
        Real.log (2 * Hn * k * rowKernel)) ≤ 2 * BucketPayloadArray * (BucketPayloadArray + BucketPayloadArray ^ 4) :=
      pairing_budget_le_scale_quintic hComplexityLeBudget hsq hTotalPositive hRequiredLowerEstimate hL hSumNodeDegLe hBS hSampleRadiusProductLe hs0 hPositiveLimitOrScale
    have hBudgetCubeLeSixth : BucketPayloadArray ^ 3 ≤ BucketPayloadArray ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have hQuantityNonneg : 0 ≤ 2 * (k : ℝ) * rowKernel * (∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) + w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 *
        Real.log (2 * Hn * k * rowKernel)) := by
      have := hDivisorLocalDefectBudget ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * rowKernel * (∑ v, w.numberFieldFiltrationDegree (queryKeyOf (nd v)) + w.fieldConstant * ((k : ℝ) * rowKernel) ^ 2 *
          Real.log (2 * Hn * k * rowKernel))) ≤ BucketPayloadArray * (2 * BucketPayloadArray * (BucketPayloadArray + BucketPayloadArray ^ 4)) :=
          mul_le_mul hBasisCardLeBudget hX hQuantityNonneg hTotalPositive.le
      _ = 2 * BucketPayloadArray ^ 3 + 2 * BucketPayloadArray ^ 6 := by ring
      _ ≤ 20000 * BucketPayloadArray ^ 6 := by linarith only [hBudgetCubeLeSixth, pow_nonneg hTotalPositive.le 6]
  have hNodeExceptionalUnion := PrimeWeightDistribution.exceptional_weight_finset_forall (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V →
      dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
        (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => node_prime_approx v)
  have hPointwiseSquaredBound := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := ω) (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison (ω := ω) hx hNodeExceptionalUnion) nodes_inj_mod_most_primes) hClassOrNormalizationEq
  have hReductionComparison : ω.HasSmallExceptionalPrimeWeight (exceptionalPrimeWeight + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P (κ • F.centerBySlopeMoment)) ≤ e₁ + e + 2 * exclSet * T / k + 1 := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono (ω := ω) hPointwiseSquaredBound le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, hSelectedPrimeReducedNodeDistLe⟩, hResidueScaleCompatibility⟩, hInterpolationLevel⟩
    have hSelectedWitnessCondition : P ∈ w.CoordinateSubspace := hω hP
    have h7 := ω.seven_le_supported_prime P hP
    obtain ⟨E, hE⟩ := exists_mod_approx P hP
    have hProfileSuppLtPrime : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (supp_cut_le_prime P hP)⟩
    have hFiberNodeDigitApprox : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
        (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ v) E hE
    have hSwappedFiberTargetApprox : dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.assembleDigitBox P n (b ∘ Equiv.swap (none, indexedStep) (some (.inr j), indexedStep)) E) ≤ e :=
      hxP E hE
    have hJointUniformResidues : IsLocallyUniform fun o i => E i o := by convert hE.1
    have hpr := FiberFourierInterpolation.fiber_projective_shear_comparison w P hSelectedWitnessCondition h7 hT (hn P hP) j indexedStep hCardinalityLowerBoundOrEq b hb hProfileCapGeOne profile_le_max_bound
      hProfileSuppLtPrime hint hk profile_gap_bounds E hJointUniformResidues cN hResidueScaleCompatibility D.z hFiberNodeDigitApprox x hSwappedFiberTargetApprox
    have hResidueMapIntCast : ∀ a : ℤ, w.ι P hSelectedWitnessCondition (a : 𝓞 L) = (a : primeFieldAlgClosure P) := fun a => map_intCast _ a
    have hResidueEmbeddingInjective : Function.Injective fun v => ((cN v : ℤ) : primeFieldAlgClosure P) := by
      intro a a' h
      apply hResidueScaleCompatibility
      apply (algebraMap (ZMod P) (primeFieldAlgClosure P)).injective
      simpa [map_intCast] using h
    set targetNodes : Fin k → OnePoint (primeFieldAlgClosure P) := fun v => (((cN v : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) with hTargetNodeRepresentation
    have hFiberNodesInjective : Function.Injective targetNodes := fun a a' h => hResidueEmbeddingInjective (OnePoint.coe_injective h)
    set z' : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = s then w.reducedSubspaceHom P (D.z h.choose) else 0
      with hReducedNodeFunctionDef
    have hFiberNodeExtensionAtNodes : ∀ v, z' (targetNodes v) = w.reducedSubspaceHom P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = targetNodes v := ⟨v, rfl⟩
      simp only [hReducedNodeFunctionDef, dif_pos hex]
      rw [hFiberNodesInjective hex.choose_spec]
    have hz' : ∀ v, z' (targetNodes v) = w.reduceFiltration (w.selectedPair P hSelectedWitnessCondition) (queryKeyOf (nd v)) := by
      intro v
      rw [hFiberNodeExtensionAtNodes, hGeodesicDistSymm, w.reduced_subspace_hom_eq_reduce hSelectedWitnessCondition]
    have hQHeightPos : Pairwise fun v v' => (w.selectedPair P hSelectedWitnessCondition).1.ι (integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0) ≠ 0 := by
      intro v v' hChannelOrSizeRelation
      show w.ι P hSelectedWitnessCondition (integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0) ≠ 0
      simp only [hZeroComparison]
      rw [int_shear_first_row_det, hResidueMapIntCast]
      intro h
      apply hChannelOrSizeRelation
      apply hResidueEmbeddingInjective
      have h2 : ((cN v : ℤ) : primeFieldAlgClosure P) - ((cN v' : ℤ) : primeFieldAlgClosure P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have hAlphabetOrCoordinateCondition : ∀ v, (w.selectedPair P hSelectedWitnessCondition).1.ι (integralNodeMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        integralNodeMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P hSelectedWitnessCondition (integralNodeMatrices v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + integralNodeMatrices v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [hZeroComparison, upperUnipotentShearMatrix]
    have hReducedNodeMatricesAnnihilate : ∀ v, mappedFirstRowForm (w.selectedPair P hSelectedWitnessCondition).1.ι (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (targetNodes v)) = 0 := by
      intro v
      have e0 : integralNodeMatrices v 0 0 = 1 := by simp [hZeroComparison, upperUnipotentShearMatrix]
      have e1 : integralNodeMatrices v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [hZeroComparison, upperUnipotentShearMatrix]
      show w.ι P hSelectedWitnessCondition (integralNodeMatrices v 0 0) * ((cN v : ℤ) : primeFieldAlgClosure P) + w.ι P hSelectedWitnessCondition (integralNodeMatrices v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, hResidueMapIntCast]
      ring
    have hInfinityFiberDistSqLe : dist (w.reduceFiltration (w.selectedPair P hSelectedWitnessCondition) F) (specializedLineFiltration targetNodes z' rowKernel OnePoint.infty) ^ 2 ≤
        4 * k * rowKernel * squaredNormExcess (w.selectedPair P hSelectedWitnessCondition) :=
      hGoodRedDistBound (w.selectedPair P hSelectedWitnessCondition) hQHeightPos hAlphabetOrCoordinateCondition targetNodes hReducedNodeMatricesAnnihilate z' hz' OnePoint.infty
        (by show (PolynomialFiltrations.toRealCoordinates (OnePoint.infty : OnePoint (primeFieldAlgClosure P))).1 * w.ι P hSelectedWitnessCondition 0 =
          (PolynomialFiltrations.toRealCoordinates (OnePoint.infty : OnePoint (primeFieldAlgClosure P))).2 * w.ι P hSelectedWitnessCondition 1; simp [PolynomialFiltrations.toRealCoordinates])
    have hint' : ∀ s ∈ Finset.univ.image targetNodes, PolynomialFiltrations.IsBoundedIntegralFiltration (z' s) rowKernel := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hFiberNodeExtensionAtNodes]
      exact w.reduced_subspace_hom_preserves_level hSelectedWitnessCondition ((D.int v).mono (hNodeRadiusLeSup v))
    have hfz : specializedLineFiltration targetNodes z' rowKernel OnePoint.infty = projectiveConv (P : ℕ) (Finset.univ.image targetNodes) z' OnePoint.infty := by
      unfold specializedLineFiltration
      rw [← projective_conv_eq_rounded (P : ℕ) _ z' _ hint']
    have hDerivedBoundOrVanishing : dist (w.reducedSubspaceHom P F) (projectiveConv (P : ℕ) (Finset.univ.image targetNodes) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * rowKernel * squaredNormExcess (w.selectedPair P hSelectedWitnessCondition) ≤ 1 / 2 := by
        have h1 := mul_le_mul hSampleRadiusProductLe (hInterpolationLevel hSelectedWitnessCondition).le (hLocalDefectNonneg (w.selectedPair P hSelectedWitnessCondition)) hTotalPositive.le
        have e : BucketPayloadArray * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * rowKernel * squaredNormExcess (w.selectedPair P hSelectedWitnessCondition) = 4 * ((k : ℝ) * rowKernel * squaredNormExcess (w.selectedPair P hSelectedWitnessCondition)) := by ring
        linarith only [h1, e, e2]
      have hReducedNodeDistLe := dist_le_one_of_sq_le_half hInfinityFiberDistSqLe h4 dist_nonneg
      rw [w.reduced_subspace_hom_eq_reduce hSelectedWitnessCondition, ← hfz]
      exact hReducedNodeDistLe
    have hFiberEvalDistLe : dist (w.reducedSubspaceHom P F) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * exclSet * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hDerivedBoundOrVanishing hpr)
    have hFiberUnitValuation : totalValuation ((w.A.res P).M.Sub Unit) = 1 := by simpa using subspace_lattice_rank_eq_card_mul (ρ := Unit) (w.A.res P).mass
    have hScaledCenteredFiltration : ((k : ℝ≥0) • x).centerBySlopeMoment = (k : ℝ≥0) • x := by
      unfold ValuedFiltration.centerBySlopeMoment
      rw [ValuedFiltration.slope_moment_smul, hx₀, mul_zero, neg_zero, ValuedFiltration.translate_levels_zero]
    have hc1 : dist (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) (w.reducedSubspaceHom P F).centerBySlopeMoment ≤ 1 + (k * e₁ + 2 * exclSet * T + k * e) := by
      rw [← hScaledCenteredFiltration, w.reduced_subspace_hom_centered]
      exact (ValuedFiltration.centered_dist_le_dist hFiberUnitValuation _ _).trans (by rw [dist_comm]; exact hFiberEvalDistLe)
    have hxk : w.reducedSubspaceHom P x = κ • w.reducedSubspaceHom P ((k : ℝ≥0) • x) := by
      rw [w.reduced_subspace_hom_smul, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast hIndexPos.ne'), one_smul]
    rw [w.reduced_subspace_hom_smul, w.reduced_subspace_hom_centered, hxk, MetricCone.dist_scale_cone_points, hKappaFormula]
    have hInvCardLeOne : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCastLower
    calc (k : ℝ)⁻¹ * dist (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) (w.reducedSubspaceHom P F).centerBySlopeMoment
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * exclSet * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * exclSet * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * exclSet * T / k + 1 := by linarith only [hInvCardLeOne]
  have hExceptionalWeightNonneg : 0 ≤ exceptionalPrimeWeight := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) nodes_inj_mod_most_primes
  have hSampleErrorExpand : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have hNormalizationArithmeticBound : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, hExceptionalWeightNonneg, hSampleErrorExpand]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hNormalizationArithmeticBound, hε0, hScaleProductBound]
    obtain ⟨P, hP, hQ⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists (ω := ω) (node_prime_approx ⟨0, hIndexPos⟩) hlt
    obtain ⟨E, hE⟩ := exists_mod_approx P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : BucketPayloadArray * K = 1 / 8 := by rw [hK]; field_simp
  have hChosenConstantNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hPrimeDefectRatioLeEighth : (Fintype.card w.D : ℝ) * (B + 4 * BucketPayloadArray ^ 4 + w.fieldConstant * BucketPayloadArray * (2 * BucketPayloadArray / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    subgrad_le_of_interpolation_budget hK hOneLeKernelSum hLambdaComparison.down hComplexityLeBudget hWeightedIntegrandEstimate hCastLower hZeroCondition hTargetNonzero hS1 hCubicGrowthBound hChosenConstantNonneg hBasisCardLeBudget hTotalPositive
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : exceptionalPrimeWeight + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * BucketPayloadArray ^ 4 + w.fieldConstant * BucketPayloadArray * (2 * BucketPayloadArray / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hPrimeDefectRatioLeEighth, hε, hSampleErrorExpand]
  have hQuantitativeConclusion := w.dist_le_of_most_reductions_close (S := BucketPayloadArray) (K := K) (δ := 1 / 4) hxA hCenteredEvalExactApprox (by norm_num)
    (by linarith only [hDoubleRadiusAddOneLeBudget, hZeroCondition]) (by linarith only [hDoubleRadiusAddOneLeBudget, hMaxNodeRadiusLe, hZeroCondition]) hDefectThresholdPos ω hω hReductionComparison hε'
  have hSquaredBoundIneq : Real.sqrt (8 * BucketPayloadArray * K) = 1 := by
    have e : 8 * BucketPayloadArray * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [hSquaredBoundIneq] at hQuantitativeConclusion
  rw [dist_comm]
  linarith only [hQuantitativeConclusion, he₁, he0]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearInterpolationBudgets
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

theorem norm_sq_placed_le_target_mass_add {X Y Λ G M : ℝ} (hQuantityNonneg : 0 ≤ X) (hYStrict : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (hAdjustedScaleComparison : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have hPenaltyNonneg : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) hPenaltyNonneg
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero hPenaltyNonneg h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

/-- The scale and sample count bounds make the combined shear approximation error at most beta divided by the ninth power of T. -/
theorem shear_approx_error_le_beta_div_pow {T β MatchesOrbitActivity e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (hNormScaleNonneg : 0 ≤ MatchesOrbitActivity)
    (hScaleLeBetaTSq : MatchesOrbitActivity ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + MatchesOrbitActivity * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, hFactorSupportOrRestriction, -, hε, -, -, h1, -⟩ :=
    _root_.ShuktaAnalysis.ScaleParamBounds.scale_param_budget_bounds (hi := β * T ^ 2) hc hT hβ hNormScaleNonneg hScaleLeBetaTSq he0 he le_rfl hk
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hStrictNondegeneracy : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hIndexPos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ hIndexPos (by positivity)]
    have hBPow4LeBPow6 : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ hSummationOrLowerBound (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (hBPow4LeBPow6.trans hk) hStrictNondegeneracy.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical in
/-- Interpolation data satisfy the positivity, exceptional prime weight, scale domination, and approximation error bounds needed for the shear comparisons. -/
theorem shear_interpolation_budget_bounds {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    0 ≤ shearProfileData.MatchesOrbitActivity ∧ 0 ≤ shearProfileData.MatchesOrbitActivity * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + shearProfileData.MatchesOrbitActivity * sc.G + (B + shearProfileData.MatchesOrbitActivity * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + shearProfileData.MatchesOrbitActivity * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, hScalePowLeBeta, -, hScalePowLeLambda, -⟩, -⟩ := hScaleIntegralRegime
  have hT := hI.hT
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hTwoHundredLeC : 200 ≤ c := by omega
  have hOneLeScale : 1 ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hNormScaleNonneg : 0 ≤ shearProfileData.MatchesOrbitActivity := g.base_scale_pos.le.trans shearProfileData.beta_le_scale
  have hG : sc.T ≤ sc.G := sc.scale_le_size_bound
  have hRequiredSideCondition : 0 ≤ sc.G := by linarith
  have hScaledComplexityNonneg : 0 ≤ shearProfileData.MatchesOrbitActivity * sc.G := mul_nonneg hNormScaleNonneg hRequiredSideCondition
  have hZeroCondition : 0 ≤ R := le_trans (by positivity) hI.cutoff_sq_le_R
  have three_le_node_count := hI.hk
  have hB0 : 0 ≤ B := (w.number_field_filtration_degree_nonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have hTPow60LeK : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have hKLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hSummationOrLowerBound
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hSublatticeLe : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans hScalePowLeLambda
  have hMatrixOrScaleLowerRelation : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
  have hScalePow187LeLambda : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hTargetNonzero.le hMatrixOrScaleLowerRelation 187).trans (hSublatticeLe 187 (by omega))
  have he0 := sc.entropy_drop_pos
  have he1 : sc.e ≤ 1 := sc.error_le_scale_bound.trans ((div_le_one hTargetNonzero).mpr hSummationOrLowerBound)
  refine ⟨hNormScaleNonneg, hScaledComplexityNonneg, hZeroCondition, hB0, hTPow60LeK, _root_.ShuktaAnalysis.ScaleParamBounds.exceptional_weight_sum_le_half hT (Nat.cast_nonneg k) hKLeTPow61 hScalePow187LeLambda, ?_,
    shear_approx_error_le_beta_div_pow hTwoHundredLeC hT hScalePowLeBeta hNormScaleNonneg shearProfileData.scale_le_beta_mul_sq he0 he hTPow60LeK⟩
  have hCorrespondenceTransfer : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hQuantityNonneg : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have hErrTermNonneg : 0 ≤ 2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have hYStrict : 0 ≤ ((k : ℝ) + 2) * (2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) hErrTermNonneg
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (hSublatticeLe 10 (by omega))
  have hGPowThousandLePrimeScale : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ hRequiredSideCondition (le_div_self hRequiredSideCondition he0 he1) 20).trans sc.weight_normalizer_ge_error_ratio
  have hAdjustedScaleComparison : 2 * (((k : ℝ) + 2) * (2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have hCastUpper : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hSummationOrLowerBound
      linarith
    have hTorsionOrPointwiseSum : 2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : shearProfileData.MatchesOrbitActivity * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right shearProfileData.scale_le_beta_mul_sq hRequiredSideCondition
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le hOneLeScale (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have hAuxiliaryScaleRel : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ hOneLeScale (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos hTargetNonzero 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hCastUpper hTorsionOrPointwiseSum hErrTermNonneg (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left hAuxiliaryScaleRel hRequiredSideCondition
  have hTotalValuationComparison := norm_sq_placed_le_target_mass_add hQuantityNonneg hYStrict hI.hΛ h4 hGPowThousandLePrimeScale (hSublatticeLe 1280 (by omega)) hAdjustedScaleComparison
  have hsum : ((k : ℝ) + 2) * (R + shearProfileData.MatchesOrbitActivity * sc.G + (B + shearProfileData.MatchesOrbitActivity * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (shearProfileData.MatchesOrbitActivity * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact hTotalValuationComparison

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearInterpolationBudgets

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical in
/-- At each admissible shear direction, the normalized centered divisor evaluation approximates the scaled near minimizer within beta divided by T to the ninth. -/
theorem dist_shear_eval_le_of_near_minimizer {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ u : 𝓞 L, (∀ v, shearProfileData.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : DigitSampleSpace → 𝓞 L, Loc V₀ → uniformEventProb (fun o => V₀ o ≠ shearProfileData.V none o + u * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α => α.elim V₀ fun γ => w.liftBasisVariable 1 (shearProfileData.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber ((((shearProfileData.τ • u : 𝓞 L)) : L), 1)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu hLogShearHouseLe V₀ hOpenNeighborhood hShearMismatchProb x hx
  obtain ⟨hNormScaleNonneg, hScaledComplexityNonneg, hZeroCondition, hB0, hTPow60LeK, hSampleOrCouplingBound, hΛ, hnum⟩ := ShearInterpolationBudgets.shear_interpolation_budget_bounds hc hScaleIntegralRegime shearProfileData hk hI
  have hT := hI.hT
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hCorrespondenceTransfer : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hPenaltyNonneg : 0 < sc.ω.Λ := sc.ω.prime_weight_normalizer_pos
  obtain ⟨hx0, hxA, hInputFiltrationBound⟩ := ShuktaAnalyticData.rescaled_filtration_prime_approx w sc shearProfileData.prefixAggregate hx hNormScaleNonneg
  have hScaledProfileRelation : (shearProfileData.MatchesOrbitActivity.toNNReal • shearProfileData.a) = shearProfileData.b := by
    funext i m μ
    rfl
  have hTargetPrimeApproximation : sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => shearProfileData.V (some γ)) →
      dist (w.reducedSubspaceHom P (shearProfileData.MatchesOrbitActivity.toNNReal • x)) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b E') ≤ shearProfileData.MatchesOrbitActivity * sc.e := by
    rw [← hScaledProfileRelation]
    exact hInputFiltrationBound
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have hDenominatorCondition : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 hDenominatorCondition
    linarith only [h2, h3, h4, hTPow60LeK]
  have statusFlagWeight : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.HasSmallExceptionalPrimeWeight (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.readIndexedCoordinate P 1 (shearProfileData.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have hSideCondition : shearProfileData.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((shearProfileData.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((shearProfileData.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((shearProfileData.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((shearProfileData.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, FinitePointPairing.house_smul_ringOfIntegers, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have hFiltrationNormNonneg := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((shearProfileData.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((shearProfileData.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, hFiltrationNormNonneg, ha0, mul_nonneg hFiltrationNormNonneg ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [hFiltrationNormNonneg] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add hLogShearHouseLe (hI.log_node_abs_le_sq v)
        _ = 2 * sc.T ^ 2 := by ring
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (small_exceptional_weight_mod_prime_nz w hI.hω hSideCondition (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.prime_power_residue_intCast (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have hPointwiseSquaredBound := PrimeWeightDistribution.exceptional_weight_finset_forall sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.readIndexedCoordinate P 1 (shearProfileData.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) statusFlagWeight
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hPointwiseSquaredBound
  have hRestrictedRowCondition : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hPenaltyNonneg.le
    have hIndexPos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, hIndexPos, mul_nonneg hIndexPos (sq_nonneg sc.T), sq_nonneg sc.T]
  have hEnlargedPrimeError : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hPenaltyNonneg.le)
  have nodes_inj_mod_most_primes : sc.ω.HasSmallExceptionalPrimeWeight ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.readIndexedCoordinate P 1 (shearProfileData.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison _ hI.nodes_inj_mod_most_primes hPointwiseSquaredBound) (by linarith only [hRestrictedRowCondition]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have node_prime_approx := fun v => PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (hI.node_prime_approx v) hEnlargedPrimeError fun P _ hP => hP
  have hFiberCardOrComparison := dist_shear_eval_le_of_local_lifts w (T := sc.T ^ 2) (exclSet := g.β * sc.T ^ 2)
    (e := shearProfileData.MatchesOrbitActivity * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + shearProfileData.MatchesOrbitActivity * sc.G) (B := B + shearProfileData.MatchesOrbitActivity * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (exceptionalPrimeWeight := 1 / 10) (one_le_pow₀ hSummationOrLowerBound) (fun P hP => (hI.hn P hP).trans hCorrespondenceTransfer)
    shearProfileData.j shearProfileData.τ (hI.hcard.trans hCorrespondenceTransfer) shearProfileData.b hI.hb (le_trans (by norm_num) hI.hundred_le_max_bound) hI.profile_le_max_bound hI.hsupp hI.supp_cut_le_prime hI.hint
    hI.hk hI.profile_gap_bounds hI.heq shearProfileData.V hI.hV hI.hω (hI.data_const_le_T.trans hCorrespondenceTransfer) hI.exists_mod_approx cN hI.hc hI.log_node_abs_le_sq u hu hLogShearHouseLe nodes_inj_mod_most_primes D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) hScaledComplexityNonneg) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) hScaledComplexityNonneg) node_prime_approx hOpenNeighborhood hShearMismatchProb (by linarith only [sc.mismatch_tolerance_pos]) hx0
    (ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hxA (le_add_of_nonneg_left hZeroCondition) (le_add_of_nonneg_left hB0) le_rfl) hTargetPrimeApproximation hSampleOrCouplingBound
    (by linarith only [sc.mismatch_tolerance_pos]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le_tau_cap (by positivity)) hI.tau_cap_small) hΛ
  exact hFiberCardOrComparison.trans hnum

open Classical in
/-- The normalized centered divisor evaluation at infinity approximates the scaled near minimizer for the swapped profiles within beta divided by T to the ninth. -/
theorem dist_infty_eval_le_of_swapped_profiles {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ x : w.W.M.F,
    w.HasCenteredDigitBoxLift sc (shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ)) shearProfileData.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.divisorFiltration.evaluationFiber (1, 0)).centerBySlopeMoment) (shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨hNormScaleNonneg, hScaledComplexityNonneg, hZeroCondition, hB0, -, hSampleOrCouplingBound, hΛ, hnum⟩ := ShearInterpolationBudgets.shear_interpolation_budget_bounds hc hScaleIntegralRegime shearProfileData hk hI
  have hT := hI.hT
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hCorrespondenceTransfer : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
  have hPenaltyNonneg : 0 < sc.ω.Λ := sc.ω.prime_weight_normalizer_pos
  obtain ⟨hx0, hxA, hInputFiltrationBound⟩ := ShuktaAnalyticData.rescaled_filtration_prime_approx w sc (fun i => shearProfileData.prefixAggregate _) hx hNormScaleNonneg
  have hScaledProfileRelation : (shearProfileData.MatchesOrbitActivity.toNNReal •
      (shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ))) =
      shearProfileData.b ∘ Equiv.swap (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ) := by
    have hNormSqLePairing : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, shearProfileData.τ)
        (some (Sum.inr shearProfileData.j), shearProfileData.τ) = Equiv.swap (none, shearProfileData.τ) (some (Sum.inr shearProfileData.j), shearProfileData.τ) := by
      convert rfl
    rw [hNormSqLePairing]
    funext i m μ
    rfl
  have hTargetPrimeApproximation : sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E' shearProfileData.V →
      dist (w.reducedSubspaceHom P (shearProfileData.MatchesOrbitActivity.toNNReal • x))
        (w.toRationalShuktaData.assembleDigitBox P sc.n (shearProfileData.b ∘ Equiv.swap (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ)) E') ≤ shearProfileData.MatchesOrbitActivity * sc.e := by
    rw [← hScaledProfileRelation]
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ hInputFiltrationBound le_rfl fun P _ hP E' hPointwiseCompatibility => hP E' ⟨hPointwiseCompatibility.1, fun α τ' => ?_⟩
    exact (hPointwiseCompatibility.2 α τ').trans (by linarith only [sc.mismatch_tolerance_pos])
  have hEnlargedPrimeError : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) hPenaltyNonneg.le)
  have nodes_inj_mod_most_primes := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ hI.nodes_inj_mod_most_primes hEnlargedPrimeError fun P _ hP => hP
  have node_prime_approx := fun v => PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (hI.node_prime_approx v) hEnlargedPrimeError fun P _ hP => hP
  have hFiberCardOrComparison := dist_infty_eval_le_of_local_lifts w (T := sc.T ^ 2) (exclSet := g.β * sc.T ^ 2)
    (e := shearProfileData.MatchesOrbitActivity * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + shearProfileData.MatchesOrbitActivity * sc.G) (B := B + shearProfileData.MatchesOrbitActivity * sc.G)
    (exceptionalPrimeWeight := 1 / 10) (one_le_pow₀ hSummationOrLowerBound) (fun P hP => (hI.hn P hP).trans hCorrespondenceTransfer)
    shearProfileData.j shearProfileData.τ (hI.hcard.trans hCorrespondenceTransfer) shearProfileData.b hI.hb (le_trans (by norm_num) hI.hundred_le_max_bound) hI.profile_le_max_bound hI.hsupp hI.supp_cut_le_prime hI.hint
    hI.hk hI.profile_gap_bounds hI.heq shearProfileData.V hI.hV hI.hω (hI.data_const_le_T.trans hCorrespondenceTransfer) hI.exists_mod_approx cN hI.hc hI.log_node_abs_le_sq nodes_inj_mod_most_primes D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) hScaledComplexityNonneg) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) hScaledComplexityNonneg) node_prime_approx hx0
    (ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hxA (le_add_of_nonneg_left hZeroCondition) (le_add_of_nonneg_left hB0) le_rfl) hTargetPrimeApproximation hSampleOrCouplingBound
    (by linarith only [sc.mismatch_tolerance_pos]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le_tau_cap (by positivity)) hI.tau_cap_small) hΛ
  exact hFiberCardOrComparison.trans hnum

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

/-- Constructs divisor-interpolation data avoiding a finite set F of size at most 2. -/
theorem exists_divisor_interpolation_data (hH : HasStepDigitPatternLifts L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (ProjectiveNodePackage shearProfileData F) := by
  classical
  obtain ⟨c', hInterpolationExponentGeOne, hL⟩ := exists_finitelyGenerated_sheared_node hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g hScaleIntegralRegime σ₀ σ₁ _ _ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ coordinateModuli _ shearProfileData F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.HasFiniteSupportBound sc.ω := hScaleIntegralRegime.2.2.1.prime_support_in_coordinates
  have data_const_le_T : w.fieldConstant ≤ sc.T := by
    rcases le_or_gt w.fieldConstant 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hScaleIntegralRegime.2.2.2
  obtain ⟨k, hkDef⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have hKLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos hTargetNonzero 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hSummationOrLowerBound
    rw [hkDef]; linarith only [h1, h2, h3]
  obtain ⟨cN, hCodeInjective, hcb⟩ := exists_neg_int_nodes_disjoint k F hF
  have hCapacityAtLiftExponent : w.HasAccurateFieldWindow c' sc g := ShuktaAnalyticData.HasAccurateFieldWindow.mono w (by omega) hScaleIntegralRegime
  have hOneLeScale : 1 ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hScaleIntegralRegime.1.2.2.2.1
  have hBetaMulScaleGeOne : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hYStrict : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := PrimeWeightDistribution.sum_prime_weights_eq_one_of_superset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.has_bounded_filtration_support P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let restrictedInterpolationData : SingleShearTransferDatum w sc g c' σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli :=
    { shearProfileData with
      coord_modulus_bounds := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBetaMulScaleGeOne (by omega))
          (by positivity)) (shearProfileData.coord_modulus_bounds γ).1, (shearProfileData.coord_modulus_bounds γ).2⟩
      base_modulus_N_bounds := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSummationOrLowerBound (by omega)) (Nat.cast_nonneg _))
          shearProfileData.base_modulus_N_bounds.1, shearProfileData.base_modulus_N_bounds.2⟩ }
  have node_prime_approx := fun v : Fin k => hL w sc g hCapacityAtLiftExponent hω data_const_le_T σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli restrictedInterpolationData k hKLeTPow61 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z hGridFiltrationsFG hzint hDivisorNodeValues hLiftedNodePrimeApprox using node_prime_approx
  let D : PolynomialFiltrations.DivisorFiltrationData w.W.M k :=
    { g := fun v => toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
      pairwise_distinct_directions := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply hCodeInjective
        simp [upperUnipotentShearMatrix] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => shearProfileData.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = shearProfileData.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := GaloisNodeAssembly.mk_galois_node_pairing_hypotheses hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef cN hCodeInjective
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR hGridFiltrationsFG hDivisorNodeValues hLiftedNodePrimeApprox
  obtain ⟨hnz, hEvaluationControl, hDiagonalOrDecayFormula, hfl, hsq, hRequiredEstimate⟩ := GaloisNodeAssembly.profile_shift_identity hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef hI
  have hneg := GaloisNodeAssembly.neg_total_mass_le_sum_node_pairings hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef hI
  have hIntegratedFormula := GaloisNodeAssembly.abs_node_mean_le_scaled_error hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef hI
  have hfp := GaloisNodeAssembly.dist_shear_eval_le_of_near_minimizer hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef hI
  have hfi := GaloisNodeAssembly.dist_infty_eval_le_of_swapped_profiles hInterpolationExponentGeOne le_rfl hScaleIntegralRegime shearProfileData hkDef hI
  have he0 := sc.entropy_drop_pos
  have hOneLeScalePow900 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ hSummationOrLowerBound
  have hScaleErrorLeInvPow900 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    hScaleIntegralRegime.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hSummationOrLowerBound (by omega)))
  have he1 : sc.e ≤ 1 := hScaleErrorLeInvPow900.trans (inv_le_one_of_one_le₀ hOneLeScalePow900)
  have hMismatchToleranceLeError : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hSummationOrLowerBound
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.mismatch_le_error_ratio_pow.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.mismatch_tolerance_pos]
  have hCouplingErrorThirdBudget : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := hkDef
    cN := cN
    nodes_injective := hCodeInjective
    nodes_in_neg_interval := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    nodes_disjoint_forbidden := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    err_nonneg := by positivity
    card_mul_inv_T_pow_five_le := le_rfl
    node_norm_sq_le := hnz
    origin_norm_sq_ge := hEvaluationControl
    degree_le_of_approximation_transfer := hDiagonalOrDecayFormula
    three_mul_origin_norm_le_err := hfl
    sqrt_profile_l2_le := hsq
    neg := hneg
    pairing_lower_at_finite_point := by
      intro u hu hTimeScaleRelation t hAlmostEverywhereCondition ht Θ _ _ hΘ Z integerNodeProjectiveConv κ hκ A₀ hjNotMemActive hA
      obtain ⟨y, hy1, hy2, hApproximationDegreeBound⟩ := exists_finite_node_pairing_lower_bound hI h3 u hu hTimeScaleRelation hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ κ (hκ.trans hCouplingErrorThirdBudget) A₀ hjNotMemActive
        (fun γ hγ o o' h => congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) (hA γ hγ o o' h))
      have hG : shearProfileData.divisorConstrainedLevel t A₀ = galoisPairingTarget sc.n shearProfileData.b shearProfileData.j shearProfileData.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show scaleRankCutoff sc g = filtrationRankCutoff (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hRequiredEstimate]⟩
    pairing_lower_at_infty := by
      intro t hAlmostEverywhereCondition ht Θ _ _ hΘ Z integerNodeProjectiveConv κ hκ A₀ hjNotMemActive hA
      obtain ⟨y, hy1, hy2, hApproximationDegreeBound⟩ := exists_infty_node_pairing_lower_bound hI h3 hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ κ (hκ.trans hCouplingErrorThirdBudget) A₀ hjNotMemActive
        (fun γ hγ o o' h => congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) (hA γ hγ o o' h))
      have hG : shearProfileData.divisorConstrainedLevel t A₀ = galoisPairingTarget sc.n shearProfileData.b shearProfileData.j shearProfileData.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show scaleRankCutoff sc g = filtrationRankCutoff (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hRequiredEstimate]⟩
    approx_at_finite_point := hfp
    approx_at_infty := hfi
    mean := hIntegratedFormula }⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearPairingBounds
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- There is a bounded opposite block pair whose reduction realizes the box sum of the auxiliary partition with every sheared sample partition. -/
theorem exists_block_for_shear_family (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {T : ℝ} {N : ℕ} [NeZero N] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType]
    [Fintype SecondLabelType] (X : DigitSampleSpace → modularBasisCoordinates w.D N) (T₀ : DigitSampleSpace → FirstLabelType) (T₁ : DigitSampleSpace → SecondLabelType) (hXCoordRelation : IsLocallyUniform fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (hOtherLabelsCardLeExp : (Fintype.card FirstLabelType : ℝ) ≤ Real.exp T)
    (hFocusLabelsCardLeExp : (Fintype.card SecondLabelType : ℝ) ≤ Real.exp T) (U : DigitSampleSpace → 𝓞 L) (hU : IsDeterminedBy U T₁) :
    ∃ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).reduceFiltration (uniformDigitBlock.top w.W) ⊞₂ (w.res p).reduceFiltration (uniformDigitBlock.negateInput w.W) = 0 ∧
      ∀ u : 𝓞 L, IsLocallyUniform (fun o => (w.translateBasisVariable 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).reduceFiltration (kernelPartitionFiltration w.W T₁) ⊞₂ (w.res p).reduceFiltration (kernelPartitionFiltration w.W fun o => (w.translateBasisVariable 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).reduceFiltration (uniformDigitBlock.top w.W) := by
  classical
  obtain ⟨uniformDigitBlock, hUniformDigitBlock, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hXCoordRelation (DigitProbability.indep_const_of_local hXCoordRelation.1)
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hTargetNonzero : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨uniformDigitBlock, ?_, ?_, ?_⟩
  · rw [DigitBlock.Is.top hUniformDigitBlock, norm_sq_partitionFiltration hXCoordRelation.1]
    refine (ShuktaAnalysis.entropy_le_log_fintype_card hXCoordRelation.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (modularBasisCoordinates w.D N × FirstLabelType × SecondLabelType)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hTargetNonzero]
    · have hConstructionEq : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos hPositiveNormOrScale _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (modularBasisCoordinates w.D N × FirstLabelType × SecondLabelType) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_modular_basis_coordinates]
        push_cast
        have hFirstDerivedBound : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hFirstDerivedBound]
        have hNormalizationStep : (0 : ℝ) ≤ (Fintype.card SecondLabelType : ℝ) := by positivity
        exact mul_le_mul hConstructionEq (mul_le_mul hOtherLabelsCardLeExp hFocusLabelsCardLeExp hNormalizationStep (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (modularBasisCoordinates w.D N × FirstLabelType × SecondLabelType)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toNumberFieldLocalShuktaData.reduceFiltration p (uniformDigitBlock.top w.W) ⊞₂ w.toNumberFieldLocalShuktaData.reduceFiltration p (uniformDigitBlock.negateInput w.W) = 0
    rw [FrobeniusPairingEstimates.reduce_block_top_eq, FrobeniusPairingEstimates.reduce_block_opposite_eq, MetricCone.cone_box_comm]
    exact FiniteDigitModels.block_complement_box_top_zero uniformDigitBlock
  · intro u
    have hE : IsLocallyUniform (commonRefinement (fun o => (X o, T₀ o)) T₁) :=
      DigitProbabilityLemmas.locally_uniform_comp_equiv hXCoordRelation (Equiv.prodAssoc (modularBasisCoordinates w.D N) FirstLabelType SecondLabelType).symm
    obtain ⟨hLeadingTermCondition, hSummationOrLowerBound, hind⟩ := locally_uniform_pair_iff.1 hE
    let f : SecondLabelType → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : SecondLabelType → (modularBasisCoordinates w.D N × FirstLabelType) ≃ (modularBasisCoordinates w.D N × FirstLabelType) := fun t =>
      (Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) N (u * f t))).prodCongr (Equiv.refl FirstLabelType)
    obtain ⟨hScaledWindowGeOne, hShearedSampleIndependent⟩ := Indep.shearTransform hLeadingTermCondition hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.translateBasisVariable 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, ShuktaAnalyticData.translateBasisVariable, translateModularCoords, hf o]
    rw [hY] at hScaledWindowGeOne hShearedSampleIndependent
    refine ⟨hScaledWindowGeOne, ?_⟩
    show w.toNumberFieldLocalShuktaData.reduceFiltration p (kernelPartitionFiltration w.W T₁) ⊞₂ w.toNumberFieldLocalShuktaData.reduceFiltration p (kernelPartitionFiltration w.W fun o => (w.translateBasisVariable 1 X (fun o => u * U o) o, T₀ o)) =
      w.toNumberFieldLocalShuktaData.reduceFiltration p (uniformDigitBlock.top w.W)
    rw [FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hSummationOrLowerBound.1, FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hScaledWindowGeOne.1, DigitBlock.Is.top hUniformDigitBlock, FrobeniusPairingEstimates.rational_filtration_pairing_bound _ p hXCoordRelation.1,
      ← (partition_joint_eq_box_of_indep (W := w.A.res p.1.P) hShearedSampleIndependent.symm).1]
    apply partitionFiltration_eq_of_mutual_factor
    · intro o o' h
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [ShuktaAnalyticData.translateBasisVariable, translateModularCoords, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [ShuktaAnalyticData.translateBasisVariable, translateModularCoords, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearPairingBounds
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearPairingBounds
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProfileIntegrability

/-- Each scaled digit profile divided by its positive scale coordinate is integrable on the positive half line. -/
theorem integrable_on_scaled_profile_div {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
    {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (shearProfileData.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.base_scale_pos
  set C : ℝ := (shearProfileData.MatchesOrbitActivity.toNNReal : ℝ) with hC
  have hGrowthOrNonneg : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (shearProfileData.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((shearProfileData.prefixAggregate i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hScaledDigitValueEq : (shearProfileData.b i m μ : ℝ) = C * shearProfileData.a i m μ := by simp [SingleShearTransferDatum.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hScaledDigitValueEq]
    have hFirstConstraint : (shearProfileData.a i m μ : ℝ) ≤ 1 := by exact_mod_cast shearProfileData.le_one i m μ
    have ha0 : (0 : ℝ) ≤ shearProfileData.a i m μ := NNReal.coe_nonneg _
    have h1 : (shearProfileData.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul hFirstConstraint hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hGrowthOrNonneg]
  · have h0 : shearProfileData.a i m μ = 0 := g.stepProfile_eq_zero_of_notMem_Ioc (shearProfileData.is_step_profile i) m hμ
    rw [hScaledDigitValueEq, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hGrowthOrNonneg hβ.le) _

end ProfileIntegrability

/-- The upper scale times total digit mass is bounded by the two weighted profile sums with the distinguished mass gap subtracted. -/
theorem mul_digit_mass_le_weighted_pairings {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
    {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
    (hWitnessEstimate : 0 < shearProfileData.MatchesOrbitActivity) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hCharacterizingCondition : shearProfileData.HasCompatibleProfile lo hi) :
    hi * sumLogTotalValuation sc.n shearProfileData.b ≤
      shearProfileData.divisorConstrainedLevel hi ((Finset.univ.erase shearProfileData.j).map Function.Embedding.inr) - shearProfileData.D₁ +
        hi / lo * shearProfileData.divisorConstrainedLevel lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have hCandidateIsLUB : ∀ i m μ, (shearProfileData.b i m μ : ℝ) = (shearProfileData.MatchesOrbitActivity.toNNReal : ℝ) * shearProfileData.a i m μ := fun i m μ => by
    simp [SingleShearTransferDatum.b]
  have hd : ∀ m μ, ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine hCharacterizingCondition m μ fun h' => h ?_
    rw [hCandidateIsLUB, hCandidateIsLUB, ← mul_sub, h', mul_zero]
  have hint := fun i m => ProfileIntegrability.integrable_on_scaled_profile_div shearProfileData i m
  have hRightProfileIntegralSum : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) * min hi μ / μ) = shearProfileData.D₁ := by
    unfold SingleShearTransferDatum.D₁ profileDiffIntegralSum
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have hLeftProfileIntegralSum : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) * min lo μ / μ) =
      lo * (logTotalValuation sc.n (shearProfileData.b (none, shearProfileData.τ)) - logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ))) := by
    unfold logTotalValuation
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((shearProfileData.b (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have hUpperWeightedMassSubGap : shearProfileData.divisorConstrainedLevel hi ((Finset.univ.erase shearProfileData.j).map Function.Embedding.inr) - shearProfileData.D₁ =
      hi * ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase shearProfileData.j, ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr b'), τ')) := by
    unfold SingleShearTransferDatum.divisorConstrainedLevel
    rw [hRightProfileIntegralSum, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have hLowerWeightedMassIdentity : hi / lo * shearProfileData.divisorConstrainedLevel lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
        hi * (logTotalValuation sc.n (shearProfileData.b (none, shearProfileData.τ)) - logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ))) +
        hi * ∑ a', ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inl a'), τ')) := by
    unfold SingleShearTransferDatum.divisorConstrainedLevel
    rw [hLeftProfileIntegralSum, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
        (logTotalValuation sc.n (shearProfileData.b (none, shearProfileData.τ)) - logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ))) +
        ∑ a', ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr b'), τ')) =
      ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
        ∑ b' ∈ Finset.univ.erase shearProfileData.j, ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr b'), τ')))
      (Finset.mem_univ shearProfileData.j)).symm
  have hTotalValuationComparison : sumLogTotalValuation sc.n shearProfileData.b =
      ∑ τ', logTotalValuation sc.n (shearProfileData.b (none, τ')) + ∑ a', ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inl a'), τ')) +
        (∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) +
          ∑ b' ∈ Finset.univ.erase shearProfileData.j, ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr b'), τ'))) := by
    unfold sumLogTotalValuation
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have hCountingIdentity : ∑ τ', logTotalValuation sc.n (shearProfileData.b (none, τ')) = logTotalValuation sc.n (shearProfileData.b (none, shearProfileData.τ)) +
      ∑ τ' ∈ Finset.univ.erase shearProfileData.τ, logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => logTotalValuation sc.n (shearProfileData.b (none, τ')))
      (Finset.mem_univ shearProfileData.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := shearProfileData.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : shearProfileData.b (none, τ') = shearProfileData.b (some (.inr shearProfileData.j), τ') := by
      funext m μ
      show shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (none, τ') m μ = shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (some (.inr shearProfileData.j), τ') m μ
      rw [h]
    exact congrArg (logTotalValuation sc.n) hb
  have hDistinguishedProfileMass : ∑ τ', logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) =
      logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), shearProfileData.τ)) +
        ∑ τ' ∈ Finset.univ.erase shearProfileData.τ, logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => logTotalValuation sc.n (shearProfileData.b (some (.inr shearProfileData.j), τ')))
      (Finset.mem_univ shearProfileData.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * hTotalValuationComparison - hUpperWeightedMassSubGap - hLowerWeightedMassIdentity + hi * hCountingIdentity - hi * hDistinguishedProfileMass

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearPairingBounds
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  {shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli} {F : Finset (𝓞 L)}

private theorem log_one_add_le_sq_of_pow62 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ hSummationOrLowerBound
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTargetNonzero
  push_cast at h3
  nlinarith

/-- The scale inequalities bound the accumulated error after amplification. -/
private theorem amplified_error_le_scale_budget {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have hTargetNonzero : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have hPositiveMargin : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

/-- Constructs the complementary and comparison filtrations, integral approximants, and pairing bounds used to control the interpolation divisor orders. -/
private theorem exists_order_bound_filtrations (FrobeniusFamilyFiltration : ProjectiveNodePackage shearProfileData F) (hc : 1000 ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g) (p : LiftedFiltration L)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (shearProfileData.τ • ul v)) (hShearRepsAvoidNodes : ∀ v v', shearProfileData.τ • ul v ≠ ((FrobeniusFamilyFiltration.cN v' : ℤ) : 𝓞 L))
    (hRepresentativeHouseBound : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hCoordinateErrorBound : ∀ v, uniformEventProb (fun o => w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o => ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
      w.liftBasisVariable 1 shearProfileData.X o + ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hScalePowLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hCharacterizingCondition : shearProfileData.HasCompatibleProfile lo hi)
    (hScaledWidthPowerLeLo : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ oppositeAfterReduction F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      (w.res p).reduceFiltration T₀ ⊞₂ (w.res p).reduceFiltration oppositeAfterReduction = 0 ∧
      (∀ v, (w.res p).reduceFiltration F₁ ⊞₂ (w.res p).reduceFiltration (F₂ v) = (w.res p).reduceFiltration T₀) ∧
      IsBoundedIntegralFiltration y (scaleRankCutoff sc g) ∧ (∀ v, IsBoundedIntegralFiltration (x v) (scaleRankCutoff sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ FrobeniusFamilyFiltration.D.divisorFiltration.finiteJetPairing (projectiveChartMatrix OnePoint.infty) y (scaleRankCutoff sc g) - FrobeniusFamilyFiltration.D.divisorFiltration.degreeDefect ∧
      (∀ v, α₂ ≤ FrobeniusFamilyFiltration.D.divisorFiltration.finiteJetPairing (toF !![(1 : 𝓞 L), -(shearProfileData.τ • ul v); 0, 1]) (x v) (scaleRankCutoff sc g)) ∧
      -b ≤ ∑ w', conePairing (FrobeniusFamilyFiltration.D.z w') oppositeAfterReduction ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (FrobeniusFamilyFiltration.err / 3) ≤ (5 + 3 * sc.T) * FrobeniusFamilyFiltration.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hScalePowLeBeta, -⟩ := hScaleIntegralRegime.1.2
  have hOneLeScale : 1 ≤ g.β := le_trans (one_le_pow₀ hSummationOrLowerBound) hScalePowLeBeta
  have hStrictNondegeneracy : (0 : ℝ) < g.β := by linarith
  have hOneLeLowerEndpoint : 1 ≤ lo := le_trans hOneLeScale hScalePowLeLo
  have hPositiveMultiplicity : 0 < lo := by linarith
  have hUpperScaleGeOne : 1 ≤ hi := le_trans hOneLeLowerEndpoint hlh
  have hEndpointUpperComparison : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have hRequiredEstimate := FrobeniusFamilyFiltration.err_nonneg
  obtain ⟨hX, hAuxiliaryJointUniform, -⟩ := locally_uniform_pair_iff.1 shearProfileData.unitIntervalMeasure
  obtain ⟨-, hUpperBlockUniform, -⟩ := locally_uniform_pair_iff.1 hAuxiliaryJointUniform
  have hDistinguishedLiftDependsOnBlock : IsDeterminedBy (w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j))) shearProfileData.T₁ := fun o o' h => by
    simp only [ShuktaAnalyticData.liftBasisVariable]; rw [shearProfileData.inr_factors_through_T1 shearProfileData.j o o' h]
  obtain ⟨uniformDigitBlock, hBlockWitnessBound, hLowerBoundLeFinsetInf, hAllShearsRealizeBlockSum⟩ := ShearPairingBounds.exists_block_for_shear_family w p shearProfileData.X shearProfileData.T₀ shearProfileData.T₁ shearProfileData.unitIntervalMeasure shearProfileData.base_modulus_N_bounds.2 shearProfileData.card_T0_le_exp shearProfileData.card_T1_le_exp
    (w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j))) hDistinguishedLiftDependsOnBlock
  have hPointwiseFormula : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : SecondLabelType → 𝓞 L := fun t => if h : ∃ o, shearProfileData.T₁ o = t then w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) h.choose else 0
  have hf : ∀ o, f (shearProfileData.T₁ o) = w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o := by
    intro o
    have h : ∃ o', shearProfileData.T₁ o' = shearProfileData.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact hDistinguishedLiftDependsOnBlock _ _ h.choose_spec
  have hκ₁ : uniformEventProb (fun o => f (shearProfileData.T₁ o) ≠ shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [DigitProbability.eventProb_eq_zero_of_forall_not (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase shearProfileData.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have hDistinguishedNotInUpperSet : Sum.inr shearProfileData.j ∉ A₁ := by simp [hA₁]
  have hDistinguishedNotInLowerSet : Sum.inr shearProfileData.j ∉ A₂ := by simp [hA₂]
  have hUpperInputsDependOnBlock : ∀ γ ∈ A₁, IsDeterminedBy (shearProfileData.U γ) shearProfileData.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact shearProfileData.inr_factors_through_T1 b'
  obtain ⟨y, hyI, hApproximationIdentity, hyc⟩ := FrobeniusFamilyFiltration.pairing_lower_at_infty hi hUpperScaleGeOne hhi SecondLabelType (shearProfileData.card_T1_le_exp.trans hPointwiseFormula) shearProfileData.T₁ hUpperBlockUniform f hκ₁ A₁ hDistinguishedNotInUpperSet hUpperInputsDependOnBlock
  let topDigitLabel : C → DigitSampleSpace → modularBasisCoordinates w.D N × FirstLabelType := fun v o =>
    (w.translateBasisVariable 1 shearProfileData.X (fun o => ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) o, shearProfileData.T₀ o)
  have hcard : (Fintype.card (modularBasisCoordinates w.D N × FirstLabelType) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have hScalarNeZero : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hConstructionEq : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hScalarNeZero _), Real.log_pow]
      exact Real.exp_le_exp.2 shearProfileData.base_modulus_N_bounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hConstructionEq shearProfileData.card_T0_le_exp (by positivity) (Real.exp_pos _).le
  have hPairingComparison : ∀ v, ∃ outsideEndpoint : w.W.M.F, IsBoundedIntegralFiltration outsideEndpoint (scaleRankCutoff sc g) ∧
      dist outsideEndpoint (lo.toNNReal • kernelPartitionFiltration w.W (topDigitLabel v)) ≤ 3 ∧
      FrobeniusFamilyFiltration.k * shearProfileData.divisorConstrainedLevel lo A₂ - 2 * FrobeniusFamilyFiltration.err ≤
        FrobeniusFamilyFiltration.D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (shearProfileData.τ • ul v))) outsideEndpoint (scaleRankCutoff sc g) := by
    intro v
    have hAuxiliaryInputUniform : IsLocallyUniform (topDigitLabel v) := ((hAllShearsRealizeBlockSum (ul v)).1)
    have log_node_abs_le_sq : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_one_add_le_sq_of_pow62 hT (NumberField.house_nonneg _) (hRepresentativeHouseBound v)
    have hκ₂ : uniformEventProb (fun o => (fun z : modularBasisCoordinates w.D N × FirstLabelType => liftModularBasisVector (w.binaryFormBasisPolynomial 1) z.1) (topDigitLabel v o) ≠
        shearProfileData.V none o + ul v * shearProfileData.V (some (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := hCoordinateErrorBound v
    have hLowerInputsDependOnShear : ∀ γ ∈ A₂, IsDeterminedBy (shearProfileData.U γ) (topDigitLabel v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact shearProfileData.inl_factors_through_T0 a' o o' (congrArg Prod.snd h)
    exact FrobeniusFamilyFiltration.pairing_lower_at_finite_point (ul v) (fun v' => hShearRepsAvoidNodes v v') log_node_abs_le_sq lo hOneLeLowerEndpoint hEndpointUpperComparison (modularBasisCoordinates w.D N × FirstLabelType) hcard (topDigitLabel v) hAuxiliaryInputUniform
      (fun z : modularBasisCoordinates w.D N × FirstLabelType => liftModularBasisVector (w.binaryFormBasisPolynomial 1) z.1) hκ₂ A₂
      hDistinguishedNotInLowerSet hLowerInputsDependOnShear
  choose x hxI hxd hxc using hPairingComparison
  have hneg := FrobeniusFamilyFiltration.neg uniformDigitBlock hBlockWitnessBound
  have hTotalValuationComparison := ShearPairingBounds.mul_digit_mass_le_weighted_pairings shearProfileData (lt_of_lt_of_le hStrictNondegeneracy shearProfileData.beta_le_scale) hPositiveMultiplicity hlh hCharacterizingCondition
  have hDiagonalOrDecayFormula := FrobeniusFamilyFiltration.degree_le_of_approximation_transfer
  have hRhoNonneg : 0 ≤ hi / lo := div_nonneg (by linarith) hPositiveMultiplicity.le
  have hRatioLeOuterScale : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := hScaledWidthPowerLeLo
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have hIndexPos : (0 : ℝ) ≤ FrobeniusFamilyFiltration.k := by positivity
  have hKeyWidthBound : hi * (FrobeniusFamilyFiltration.err / (g.β * sc.T ^ 2)) ≤ FrobeniusFamilyFiltration.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi hRequiredEstimate |>.trans_eq (by ring)
  refine ⟨uniformDigitBlock.top w.W, uniformDigitBlock.negateInput w.W, kernelPartitionFiltration w.W shearProfileData.T₁, fun v => kernelPartitionFiltration w.W (topDigitLabel v), y, x,
    FrobeniusFamilyFiltration.k * shearProfileData.divisorConstrainedLevel hi A₁ - 2 * FrobeniusFamilyFiltration.err - (FrobeniusFamilyFiltration.k * shearProfileData.D₁ + FrobeniusFamilyFiltration.err), FrobeniusFamilyFiltration.k * shearProfileData.divisorConstrainedLevel lo A₂ - 2 * FrobeniusFamilyFiltration.err,
    FrobeniusFamilyFiltration.k * sumLogTotalValuation sc.n shearProfileData.b + FrobeniusFamilyFiltration.err / (g.β * sc.T ^ 2), hLowerBoundLeFinsetInf, fun v => (hAllShearsRealizeBlockSum (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using hApproximationIdentity
  · linarith
  · intro v
    have := hxc v
    simpa [upperUnipotentShearMatrix] using this
  · linarith
  · have hk : FrobeniusFamilyFiltration.k * (hi * sumLogTotalValuation sc.n shearProfileData.b) ≤
        FrobeniusFamilyFiltration.k * (shearProfileData.divisorConstrainedLevel hi A₁ - shearProfileData.D₁ + hi / lo * shearProfileData.divisorConstrainedLevel lo A₂) := mul_le_mul_of_nonneg_left hTotalValuationComparison hIndexPos
    have hFirstDerivedBound : (1 + hi / lo) * 3 * (FrobeniusFamilyFiltration.err / 3) = (1 + hi / lo) * FrobeniusFamilyFiltration.err := by ring
    rw [hFirstDerivedBound]
    have hRatioMulErrorLeScaleMul : hi / lo * FrobeniusFamilyFiltration.err ≤ sc.T * FrobeniusFamilyFiltration.err := mul_le_mul_of_nonneg_right hRatioLeOuterScale hRequiredEstimate
    nlinarith [hk, hKeyWidthBound, hRatioMulErrorLeScaleMul]

/-- The integrated reduction order of the interpolation divisor is at most beta squared times the fortieth power of the scale at each selected residue direction. -/
theorem integrated_order_le_beta_sq_pow40 (FrobeniusFamilyFiltration : ProjectiveNodePackage shearProfileData F) (hc : 1000 ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g) (p : LiftedFiltration L)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (shearProfileData.τ • ul v)) (hShearRepsAvoidNodes : ∀ v v', shearProfileData.τ • ul v ≠ ((FrobeniusFamilyFiltration.cN v' : ℤ) : 𝓞 L))
    (hRepresentativeHouseBound : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hCoordinateErrorBound : ∀ v, uniformEventProb (fun o => w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o => ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
      w.liftBasisVariable 1 shearProfileData.X o + ul v * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hScalePowLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hCharacterizingCondition : shearProfileData.HasCompatibleProfile lo hi)
    (hScaledWidthPowerLeLo : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    (w.res p).integratedReductionOrder FrobeniusFamilyFiltration.D.divisorFiltration (p.1.ι (shearProfileData.τ • ul v) : OnePoint (primeFieldAlgClosure p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hScalePowLeBeta, -⟩ := hScaleIntegralRegime.1.2
  have hStrictNondegeneracy : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos hTargetNonzero _) hScalePowLeBeta
  have hPositiveMultiplicity : 0 < lo := lt_of_lt_of_le hStrictNondegeneracy hScalePowLeLo
  obtain ⟨T₀, oppositeAfterReduction, F₁, F₂, y, x, α₁, α₂, b, hCorrespondenceTransfer, hF, hy, hx, hApproximationIdentity, hxd, h₁, h₂, hb, hE⟩ :=
    exists_order_bound_filtrations FrobeniusFamilyFiltration hc hScaleIntegralRegime p hC ul hul hShearRepsAvoidNodes hRepresentativeHouseBound hCoordinateErrorBound hScalePowLeLo hlh hhi hCharacterizingCondition hScaledWidthPowerLeLo
  have hLowerEndpointDef : 0 < lo.toNNReal := Real.toNNReal_pos.2 hPositiveMultiplicity
  have hOppositeOrEndpointComparison : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hParameterAtMostOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTargetNonzero]; linarith
  have hCoeUpperToNNReal : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have hCoeLowerToNNReal : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hPositiveMultiplicity.le
  have hRatioLeResidueCardMargin : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [hCoeUpperToNNReal, hCoeLowerToNNReal]; exact hScaledWidthPowerLeLo
  have hr : radialNorm (FrobeniusFamilyFiltration.D.divisorFiltration.evaluationFiber (0, 1)) ≤ FrobeniusFamilyFiltration.err / 3 := by linarith [FrobeniusFamilyFiltration.three_mul_origin_norm_le_err]
  set q₁ := max q (2 * scaleRankCutoff sc g) with hq₁
  have hq : 2 * scaleRankCutoff sc g ≤ q₁ := le_max_right _ _
  have key := SubspaceReduction.reduction_order_le_of_ratio_gap (w.res p) FrobeniusFamilyFiltration.D hLowerEndpointDef hOppositeOrEndpointComparison hθ hParameterAtMostOne (fun v => shearProfileData.τ • ul v) hul hRatioLeResidueCardMargin F₂ hCorrespondenceTransfer hF hq
    x hy hx hApproximationIdentity hxd h₁ h₂ hb hr v
  rw [hCoeUpperToNNReal, hCoeLowerToNNReal] at key
  have hmono := SubspaceReduction.integrated_reduction_order_monotone (w.res p) FrobeniusFamilyFiltration.D.divisorFiltration (p.1.ι (shearProfileData.τ • ul v) : OnePoint (primeFieldAlgClosure p.1.P))
    (le_max_left q (2 * scaleRankCutoff sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (FrobeniusFamilyFiltration.err / 3)) 0 ≤ (5 + 3 * sc.T) * FrobeniusFamilyFiltration.err :=
    max_le hE (by have := FrobeniusFamilyFiltration.err_nonneg; positivity)
  have hInvTBound : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * FrobeniusFamilyFiltration.err) := by
      rw [hInvTBound]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := amplified_error_le_scale_budget hT FrobeniusFamilyFiltration.err_nonneg FrobeniusFamilyFiltration.card_mul_inv_T_pow_five_le

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
