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
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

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
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) η := open Real ShiftProfilePairing ProfileGapEstimates NNReal FiniteGradedFamilyFiltration in by
  classical
  -- Choose one partition for all three mesh-dependent estimates.
  obtain ⟨boundA, hB⟩ := hA.2.1
  let k : ℝ := 2 * p * boundA + (p : ℝ) ^ 2
  let M := (logDigitMeasure p).real Set.univ
  let L : ℝ := n * k * M + 1
  obtain ⟨dPair, hdPair, hPair⟩ := partitioned_kernel_lift_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  obtain ⟨dSlope, hdSlope, hSlope⟩ := sum_off_node_slope_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  let d := min 1 (min (δ ^ 2 / L) (min dPair dSlope))
  have hd : 0 < d := lt_min one_pos (lt_min (by positivity) (lt_min hdPair hdSlope))
  obtain ⟨ι, _, U, hU⟩ := exists_fine_digit_partition (p := p) hW hd (partitionTestFunctions p n A C ρ)
    (partition_test_functions_bounded_meas hW hA hC ρ hρ)
  obtain ⟨hp, hI, hdepth⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  set γ := cellGapInfimum n U A C
  obtain ⟨hm, hj, hc, -, ho⟩ := id hU
  have hres := residual_lower_profile_bounded_decreasing hC hm hj hp hc hAC
  set φ := residualLowerDigitProfile n U A C
  have hkernel := assembled_cell_kernel_properties S hW hN' hE hm hj hI γ hdepth hres
  set t := cellWeightedDigitProfile U γ
  have ht := cell_gap_profile_le_digit_gap (A := A) (C := C) (n := n) hj hp
  have hout i μ (hmem : μ ∉ openDigitInterval p) :=
    cell_weighted_profile_eq_zero_outside γ i (fun j hj ↦ hmem (hI j hj))
  have hb {a} (ha : IsBoundedDecreasingDigitProfile n a) i :=
    bounded_measurable_restrict_digit (p := p) (ha.1 i) fun μ _ ↦ ha.2.1.choose_spec i μ
  refine ⟨partitionedStepFourierKernel S n N' U A C E₁ E₂, hkernel.1, hkernel.2.1, ?_,
    hPair _ hd (by simp [d, min_le_iff]) ι U hU,
    partitioned_kernel_lift_pairing_nonneg S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU, ?_,
    partitioned_kernel_defect_le_gap S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    hSlope _ hd (by simp [d, min_le_iff]) ι U hU⟩
  · -- Compare the two profiles in the kernel evaluation with the targets.
    intro s
    have hd1 : d ≤ 1 := min_le_left ..
    have hdL : d * L ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (by simp [d, min_le_iff])
    unfold partitionedStepFourierKernel
    rw [hkernel.2.2.1 s]
    have htail : ∀ i μ, profileWithDigitWeightTail n U γ φ i μ = C i μ :=
      residual_profile_add_tail_eq_lower hj hp hc hAC
    simp only [htail]
    set u : ℝ≥0 := (N'.card : ℝ≥0)⁻¹
    have hu : u ≤ 1 := by bound
    have he (i μ) : C i μ + t i μ - u * t i μ = C i μ + (1 - u) * t i μ := by
      rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu)]
    simp only [he]
    have hf (v : ℝ≥0) (hv : v ≤ 1) :=
      bounded_decreasing_lower_add_scaled_gap hA hC hAC
        (measurable_cell_weighted_digit_profile hm γ) ht hout
        (fun i hi ↦ by
          ext μ
          simp [cellWeightedDigitProfile, hdepth i hi]) hv
    apply le_of_sq_le_sq _ (by positivity)
    rw [PartitionedFourierApproximation.projective_assembly_dist_sq S (hf _ tsub_le_self) (hf _ hu) hA hC hE s]
    unfold submoduleDimensionGap
    rw [← sum_add_distrib]
    have hs {a c} (ha : IsBoundedDecreasingDigitProfile n a)
        (hc : IsBoundedDecreasingDigitProfile n c) i :=
      bounded_measurable_sq ((hb ha i).subtractProfiles (hb hc i))
    let a := 2 * (u : ℝ) ^ 2
    have hg i := bounded_measurable_restrict_digit (p := p) ((hA.1 i).sub (hC.1 i))
      fun μ _ ↦ tsub_le_self.trans (hB i μ)
    let F i := let w := restrictToDigitInterval p (A i - C i); digitWeightPairing p w w
    trans ∑ i ∈ range n, (a * F i + M • (d * k))
    · refine sum_le_sum fun i hi ↦ ?_
      have hi := mem_range.1 hi
      have h1 := hs (hf (1 - u) tsub_le_self) hA i
      have h2 := hs (hf u hu) hC i
      have h3 := ((hg i).mul (hg i)).integrable_of_moment_or_weight.const_mul (μ := logDigitMeasure p) a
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
      · simp [restrictToDigitInterval, hmem]
        positivity
    · rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      set T := limitTowerPairing p n (A - C) (A - C)
      change a * T + _ ≤ ((u : ℝ) * √(2 * T) + δ) ^ 2
      dsimp only [L, smul_eq_mul] at hdL ⊢
      nlinarith only [hdL, hd, congrArg ((u : ℝ) ^ 2 * ·) (sq_sqrt (by unfold T limitTowerPairing digitWeightPairing
                                                                       positivity : 0 ≤ 2 * T)),
        show 0 ≤ (u : ℝ) * √(2 * T) * δ by positivity]
  · -- Sum the residual and step valuations to bound the complementary pairing.
    intro B
    unfold partitionedStepFourierKernel cellStepFourierAssembly
    let v := totalValuation p n
    let u := B.negateInput W
    let w i := restrictedIdentityWeight (U i)
    let b i j := buildLocalModel j (w i)
    have hnode {a c} (ha : IsBoundedDecreasingDigitProfile n a)
        (hc : IsBoundedDecreasingDigitProfile n c) x :=
      (Fin.sum_univ_two' v a c) ▸
        (projective_assembly_eq_family_assembly S (E₁ := E₁) (E₂ := E₂) a c x).symm ▸
        neg_total_valuation_le_family_pairing S
          (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE x) B
    let mass := digitWeightMass p
    let I := range n ×ˢ (univ : Finset ι)
    let P (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * v (b q.2 q.1)
    let H (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * mass (w q.2)
    have hv i m (hm : m < n) : v (b i (m + 1)) = v (b i m) + mass (w i) := by
      unfold v totalValuation
      rw [← sum_ite_eq_of_mem' _ _ (fun _ ↦ mass (w i)) (mem_range.2 hm), ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [b, buildLocalModel]
      split_ifs <;> first | omega | simp [w, mass, (FractionalStepPairings.restrict_set_digit_weight_of_subset (hI i)), ProfileStepRemoval.restrict_digit_interval_zero, digitWeightMass]
    have hmass (a : ℕ → ℝ → ℝ≥0) : limitTowerPairing p n (buildLocalModel n 1) a = v a :=
      sum_congr rfl fun j hj ↦ by
        simp [buildLocalModel, mem_range.1 hj, digitWeightPairing, digitWeightMass,
          restrictToDigitInterval, ← Set.indicator_mul]
    have hc := lower_profile_pairing_eq_residual_sum hW hA hC hAC hU
      PrimePowerMidpoints.bounded_unit_prefix_profile
    simp_rw [hmass] at hc
    have hx : ∑ q ∈ I, H q = ∑ m ∈ range n, mass (t m) := by
      simp only [I, sum_product, H, mass, digitWeightMass, ← integral_const_mul,
        t, cellWeightedDigitProfile, NNReal.coe_sum]
      exact sum_congr rfl fun m _ ↦ (integral_finsetSum _ fun i _ ↦
        (integrable_digit_weight (DigitProfileExtraction.is_digit_weight_of_measurable_subset (hm i) (hI i))).const_mul (γ m i : ℝ)).symm
    have ha : v C + ∑ m ∈ range n, mass (t m) ≤ v A := by
      apply le_sub_iff_add_le'.1
      unfold v totalValuation
      rw [← sum_sub_distrib]
      refine sum_le_sum fun m _ ↦ ?_
      have hAi := (hb hA m).integrable_of_moment_or_weight (p := p)
      have hCi := (hb hC m).integrable_of_moment_or_weight (p := p)
      simp [mass, digitWeightMass, ← integral_sub hAi hCi]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ coe_nonneg _) (hAi.sub hCi)
        (ae_of_all _ fun μ ↦ ?_)
      by_cases hmem : μ ∈ openDigitInterval p
      · simpa [t, restrictToDigitInterval, hmem, ← NNReal.coe_sub (hAC m μ hmem).1]
          using NNReal.coe_le_coe.2 (ht m μ)
      · simp [t, restrictToDigitInterval, hmem, hout m μ hmem]
    grw [← MetricCone.pairing_sum_le_pairing_box, ← pairing_finset_box_fold, inner_const_filtration_eq]
    trans -(2 * (∑ q ∈ I, P q) + ∑ q ∈ I, H q) + -(v φ + v φ)
    · linarith
    refine add_le_add ?_ (by rw [MetricCone.cone_pairing_comm]; exact hnode hres hres (0 : ZMod p))
    rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hi := mem_range.1 (mem_product.1 hq).1
    have hb {j} (hj : j ≤ n) := set_step_profile_of_explicit_interval hW (hm q.2) (hI q.2) hj
    have hs := sum_le_sum (s := N') fun x _ ↦ hnode (hb (Nat.succ_le_of_lt hi)) (hb hi.le) x
    simp only [sum_const, nsmul_eq_mul, cone_pairing_comm _ (B.negateInput W)] at hs
    have h := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N'.card)).2 hs).trans
      (mean_step_pairing_le_kernel_pairing S hW (hm q.2) (hI q.2) hi hN' hE u)
    rw [hv _ _ hi] at h
    simp only [MetricCone.cone_pairing_smul_right]
    nlinarith

end ShuktaAnalysis.Cone
end
end
