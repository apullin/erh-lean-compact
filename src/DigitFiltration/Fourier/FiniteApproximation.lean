module

public import DigitFiltration.Fourier.PartitionedKernels
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Profiles.GapSplitting
public import DigitFiltration.Assembly.AdaptedOverlapPairings
public import DigitFiltration.Fourier.StepRemoval
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Fourier.PiecewiseDecomposition

/-! Constructs finite Fourier kernels with stabilizer-fixed fibers, controlled projective evaluations, and a pairing bound against complementary supports. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

open Real in
/-- With a sufficiently fine partition, the evaluations of the partitioned kernel at the embedded prime points approximate the projective assembly. -/
theorem partitioned_kernel_eval_dist_bound (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((partitionedStepFourierKernel S n N' U A C E₁ E₂).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * limitTowerPairing p n (A - C) (A - C)) + δ := open Finset ShiftProfilePairing ProfileGapEstimates NNReal in by
  obtain ⟨B, hB⟩ := hA.2.1
  let k : ℝ := 2 * p * B + (p : ℝ) ^ 2
  let M := (logDigitMeasure p).real Set.univ
  let L : ℝ := n * k * M + 1
  have hL : 0 < L := by dsimp [L, M, k]; positivity
  refine ⟨min 1 (δ ^ 2 / L), by positivity, ?_⟩
  intro d hd hmesh ι _ U hU s
  obtain ⟨hd1, hdL⟩ := le_min_iff.1 hmesh
  replace hdL := (le_div_iff₀ hL).1 hdL
  obtain ⟨hp, hI, hdepth⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  rcases hU with ⟨hm, hj, hc, -, ho⟩
  unfold partitionedStepFourierKernel
  rw [(assembled_cell_kernel_properties S hW hN' hE hm hj hI _ hdepth
    (residual_lower_profile_bounded_decreasing hC hm hj hp hc hAC)).2.2.1 s]
  simp only [residual_profile_add_tail_eq_lower (n := n) hj hp hc hAC]
  set γ := cellGapInfimum n U A C
  set t := cellWeightedDigitProfile U γ
  set u : ℝ≥0 := (N'.card : ℝ≥0)⁻¹
  have hu : u ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; omega)
  have he (i μ) : C i μ + t i μ - u * t i μ = C i μ + (1 - u) * t i μ := by
    rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu)]
  simp only [he]
  have ht i μ : t i μ ≤ A i μ - C i μ := cell_gap_profile_le_digit_gap hj hp i μ
  have hf (v : ℝ≥0) (hv : v ≤ 1) :=
    bounded_decreasing_lower_add_scaled_gap hA hC hAC
      (measurable_cell_weighted_digit_profile hm γ) ht
      (fun i μ hmem ↦ cell_weighted_profile_eq_zero_outside γ i fun j hj ↦ hmem (hI j hj))
      (fun i hi ↦ by ext μ; simp [cellWeightedDigitProfile, hdepth i hi]) hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [projective_assembly_dist_sq S (hf _ tsub_le_self) (hf _ hu) hA hC hE s]
  unfold submoduleDimensionGap
  rw [← sum_add_distrib]
  have hb {a} (ha : IsBoundedDecreasingDigitProfile n a) i :=
    bounded_measurable_restrict_digit (p := p) (ha.1 i) fun μ _ ↦ ha.2.1.choose_spec i μ
  let a := 2 * (u : ℝ) ^ 2
  have hg i := bounded_measurable_restrict_digit (p := p) ((hA.1 i).sub (hC.1 i))
    fun μ _ ↦ tsub_le_self.trans (hB i μ)
  let F i := let w := restrictToDigitInterval p (A i - C i); digitWeightPairing p w w
  trans ∑ i ∈ range n, (a * F i + M • (d * k))
  · refine sum_le_sum fun i hi ↦ ?_
    have hi := mem_range.1 hi
    have h1 := bounded_measurable_sq ((hb (hf (1 - u) tsub_le_self) i).subtractProfiles (hb hA i))
    have h2 := bounded_measurable_sq ((hb (hf u hu) i).subtractProfiles (hb hC i))
    have h3 := (((hg i).mul (hg i)).const_mul_of_profile_bound a).integrable_of_moment_or_weight (p := p)
    simp only [digitWeightDistSq, F, digitWeightPairing]
    rw [integral_add_eq_integral_digit_add h1 h2,
      ← integral_const_mul, ← integral_const,
      ← integral_add h3 (integrable_const _)]
    refine integral_mono (h1.add h2).integrable_of_moment_or_weight
      (h3.add (integrable_const _)) fun μ ↦ ?_
    by_cases hmem : μ ∈ openDigitInterval p
    · simp only [restrictToDigitInterval, Set.indicator_of_mem hmem]
      obtain ⟨j, h⟩ := Set.mem_iUnion.1 (hc.symm ▸ hmem : μ ∈ ⋃ i, U i)
      have hpos := hp j μ h
      have hCA := (hAC i μ hmem).1
      have he : (A i μ : ℝ) - C i μ - t i μ ≤ d * μ := by
        simp only [t, cell_weighted_profile_apply_of_mem hj _ _ h, NNReal.coe_mul, coe_toNNReal _ hpos.le]
        rw [sub_le_iff_le_add', ← add_mul, ← div_le_iff₀ hpos, ← sub_le_iff_le_add]
        have : Nonempty (U j) := ⟨⟨μ, h⟩⟩
        simp only [γ, cellGapInfimum, hi, ↓reduceIte, coe_iInf]
        refine le_ciInf fun x ↦ ?_
        rw [NNReal.coe_div, NNReal.coe_sub (hAC i x (hI j x.2)).1,
          coe_toNNReal _ (hp j x x.2).le]
        simpa [partitionTestFunctions, hmem, hI j x.2] using sub_le_comm.1 (abs_le.1 (ho (Sum.inl ⟨i, hi⟩) j μ h x x.2)).2
      push_cast [hu, Pi.sub_apply, NNReal.coe_sub hCA]
      convert split_sq_error_le_of_gap
        (coe_nonneg u) (mod_cast hu) (coe_nonneg _)
        (mod_cast ht i μ) he hd.le hd1
        (one_lt_and_lt_prime_of_digit_mem hW hmem).2.le hpos.le
        ((sub_le_self _ (coe_nonneg _)).trans (coe_le_coe.2 (hB i μ))) using 1 <;> ring
    · simp [restrictToDigitInterval, hmem, k]; positivity
  · rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    set T := limitTowerPairing p n (A - C) (A - C)
    change a * T + _ ≤ ((u : ℝ) * √(2 * T) + δ) ^ 2
    have hs := sq_sqrt (by unfold T limitTowerPairing digitWeightPairing; positivity : 0 ≤ 2 * T)
    dsimp only [L, a, smul_eq_mul] at hdL ⊢
    nlinarith only [hdL, hd, congrArg ((u : ℝ) ^ 2 * ·) hs,
      show 0 ≤ (u : ℝ) * √(2 * T) * δ by positivity]

open CompletedFamilyFiltration in
/-- A sufficiently fine partition makes the kernel's pairing with any lifted complementary support filtration at least the negative total profile valuation less the tolerance. -/
theorem partitioned_kernel_negative_pairing (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U →
      ∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (constantLift _ (B.negateInput W)) (partitionedStepFourierKernel S n N' U A C E₁ E₂) := open Finset FiniteGradedFamilyFiltration NNReal in by
  refine ⟨1, one_pos, fun _ _ _ ι _ U hU B ↦ ?_⟩
  obtain ⟨hp, hI, -⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  have hres := residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hp hU.2.2.1 hAC
  unfold partitionedStepFourierKernel cellStepFourierAssembly
  set γ := cellGapInfimum n U A C
  set φ := residualLowerDigitProfile n U A C
  let v := totalValuation p n
  let u := B.negateInput W
  let lift : W.M.F → FrobeniusFamilyFiltration p W.M := constantLift _
  let z := lift u
  let w i := restrictedIdentityWeight (U i)
  let b i j := buildLocalModel j (w i)
  have hnode {a c} (ha : IsBoundedDecreasingDigitProfile n a)
      (hc : IsBoundedDecreasingDigitProfile n c) x :=
    (Fin.sum_univ_two' v a c) ▸
      (projective_assembly_eq_family_assembly S (E₁ := E₁) (E₂ := E₂) a c x).symm ▸
      neg_total_valuation_le_family_pairing S
        (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE x) B
  let mass := digitWeightMass p
  let t := cellWeightedDigitProfile U γ
  let I := range n ×ˢ (univ : Finset ι)
  let P (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * v (b q.2 q.1)
  let H (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * mass (w q.2)
  have hv i m (hm : m < n) : v (b i (m + 1)) = v (b i m) + mass (w i) := by
    unfold v totalValuation
    rw [← sum_ite_eq_of_mem' _ _ (fun _ ↦ mass (w i)) (mem_range.2 hm), ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hw := FractionalStepPairings.restrict_set_digit_weight_of_subset (hI i)
    simp only [b, buildLocalModel]
    split_ifs <;> first | omega | simp [w, mass, hw, ProfileStepRemoval.restrict_digit_interval_zero, digitWeightMass]
  have hmass (a : ℕ → ℝ → ℝ≥0) : limitTowerPairing p n (buildLocalModel n 1) a = v a := by
    refine sum_congr rfl fun j hj ↦ ?_
    simp [buildLocalModel, mem_range.1 hj, digitWeightPairing, digitWeightMass,
      restrictToDigitInterval, ← Set.indicator_mul]
  have hc := lower_profile_pairing_eq_residual_sum hW hA hC hAC hU
    PrimePowerMidpoints.bounded_unit_prefix_profile
  simp_rw [hmass] at hc
  have hx : ∑ q ∈ I, H q = ∑ m ∈ range n, mass (t m) := by
    simp only [I, sum_product, H, mass, digitWeightMass, ← integral_const_mul,
      t, cellWeightedDigitProfile, coe_sum]
    exact sum_congr rfl fun m _ ↦ (integral_finsetSum _ fun i _ ↦
      (integrable_digit_weight (DigitProfileExtraction.is_digit_weight_of_measurable_subset (hU.1 i) (hI i))).const_mul (γ m i : ℝ)).symm
  have ia {a} (ha : IsBoundedDecreasingDigitProfile n a) j :=
    integrable_digit_weight (p := p) (ProfileGapEstimates.is_digit_weight_restrict_profile ha j)
  have ha : v C + ∑ m ∈ range n, mass (t m) ≤ v A := by
    apply le_sub_iff_add_le'.1
    unfold v totalValuation
    rw [← sum_sub_distrib]
    refine sum_le_sum fun m _ ↦ ?_
    simp only [mass, digitWeightMass, ← integral_sub (ia hA m) (ia hC m)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ coe_nonneg _) ((ia hA m).sub (ia hC m))
      (ae_of_all _ fun μ ↦ ?_)
    apply le_sub_iff_add_le'.2
    by_cases hmem : μ ∈ openDigitInterval p
    · simp only [restrictToDigitInterval, Set.indicator_of_mem hmem]
      exact_mod_cast add_le_of_le_tsub_left_of_le (hAC m μ hmem).1 (cell_gap_profile_le_digit_gap hU.2.1 hp m μ)
    · simp [t, restrictToDigitInterval, hmem, cell_weighted_profile_eq_zero_outside γ m fun i hi ↦ hmem (hI i hi)]
  let s : ZMod p := 0
  let y := lift (projectiveDigitPair S n φ φ E₁ E₂ s)
  let G (q : ℕ × ι) := γ q.1 q.2 • normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂
  change -v A - v C - δ ≤ conePairing z (finsetBoxFold I G ⊞₂ y)
  refine le_trans ?_ (pairing_sum_le_pairing_box z _ y)
  have h1 : -(2 * (∑ q ∈ I, P q) + ∑ q ∈ I, H q) ≤ conePairing z (finsetBoxFold I G) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine (sum_le_sum fun q hq ↦ ?_).trans (pairing_finset_box_fold z I G)
    have hm := mem_range.1 (mem_product.1 hq).1
    have hb {j} (hj : j ≤ n) := set_step_profile_of_explicit_interval hW (hU.1 q.2) (hI q.2) hj
    have hs := sum_le_sum (s := N') fun x _ ↦ hnode (hb (Nat.succ_le_of_lt hm)) (hb hm.le) x
    simp only [sum_const, nsmul_eq_mul, cone_pairing_comm _ (B.negateInput W)] at hs
    have h := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N'.card)).2 hs).trans
      (mean_step_pairing_le_kernel_pairing S hW (hU.1 q.2) (hI q.2) hm hN' hE u)
    rw [hv _ _ hm] at h
    simp only [G, cone_pairing_smul_right, P, H]
    linarith only [mul_le_mul_of_nonneg_left h (coe_nonneg (γ q.1 q.2))]
  have h2 := hnode hres hres s
  dsimp only [z, y, lift]
  rw [inner_const_filtration_eq, cone_pairing_comm u]
  rw [hx] at h1
  linarith only [h1, h2, hc, ha, hδ]

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

open PartitionedFourierApproximation Finset CompletedFamilyFiltration Function in
/-- There exists a finite Fourier kernel with stabilizer-fixed fibers, approximate projective evaluations, and the required pairing and defect estimates. -/
theorem exists_fourier_kernel_approximation (hW : HasExplicitDigitIntervalCriteria) {N'} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {δ} (hδ : 0 < δ) (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) :
    ∃ η : FrobeniusFamilyFiltration p W.M, η.HasFiniteFiltrationDegree ∧
      (∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) (η.evaluationFiber s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * limitTowerPairing p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
        IsProjectiveAdaptedBasis E₁ E₂ v L L' →
        limitTowerPairing p n (a + c) C + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (A m - C m)) -
            δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
          conePairing (constantLift _ (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L')) η) ∧
      (∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (constantLift _ u) η) ∧
      (∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (constantLift _ (B.negateInput W)) η) ∧
      η.degreeDefect ≤ ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (nodeTestProfileIndex : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n)), (∀ v ∈ N, IsProjectiveAdaptedBasis E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) C +
            ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) m + ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m))) -
          ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p - N.card * δ ≤
        divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v ↦ assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := partitioned_kernel_eval_dist_bound S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := partitioned_kernel_lift_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  obtain ⟨δ₃, hNegativePairingMeshPos, H₃⟩ := partitioned_kernel_negative_pairing S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  obtain ⟨aggregateSlopeMeshThreshold, hAggregateSlopeMeshPos, H₄⟩ := sum_off_node_slope_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  have base_error_le_comparison_error := lt_min (lt_min hδ₁ hδ₂) (lt_min hNegativePairingMeshPos hAggregateSlopeMeshPos)
  obtain ⟨ι, hι, U, hU⟩ := exists_fine_digit_partition (p := p) hW base_error_le_comparison_error (partitionTestFunctions p n A C ρ) (partition_test_functions_bounded_meas hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ aggregateSlopeMeshThreshold) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ aggregateSlopeMeshThreshold) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ aggregateSlopeMeshThreshold) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ aggregateSlopeMeshThreshold) ≤ aggregateSlopeMeshThreshold := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨partitionedStepFourierKernel S n N' U A C E₁ E₂,
    partitioned_step_kernel_finite S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    partitioned_kernel_fibers_fixed S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    H₁ _ base_error_le_comparison_error h1 ι U hU, H₂ _ base_error_le_comparison_error h2 ι U hU,
    partitioned_kernel_lift_pairing_nonneg S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    H₃ _ base_error_le_comparison_error h3 ι U hU,
    partitioned_kernel_defect_le_gap S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    H₄ _ base_error_le_comparison_error h4 ι U hU⟩

end ShuktaAnalysis.Cone
end
end
