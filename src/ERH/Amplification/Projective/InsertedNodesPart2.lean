module

public import Shukta.DigitFiltration.Fourier.ExactShiftedPairings
public import ERH.Amplification.Lifts.CenteredComparisons
public import ERH.Amplification.Lifts.ResidueTowerPairings
public import ERH.Amplification.Lifts.ShiftedStepProfiles
public import ERH.Amplification.Projective.DerivativeLowerBounds
public import ERH.Amplification.Theta.PairedProfileSymmetry
public import ERH.Amplification.Theta.ProfileInterlacing
public import ERH.Amplification.Theta.QuadraticContraction
public import ERH.Amplification.Windows.InterpolationScales
public import ERH.Amplification.Windows.ModulusBootstrap
public import ERH.Amplification.Windows.QuarticTiles
public import ERH.Amplification.Windows.TrimmedWeights
public import ERH.PrimeEstimate.DepthIntegrals
public import ERH.PrimeEstimate.PrimeIntervalMass
public import ERH.PrimeEstimate.QuarticSmoothing
public import ERH.PrimeEstimate.StepBoxEntropy
public import ERH.PrimeEstimate.TiledWindowSums

/-! Bounds the gain from inserting a coupled projective node and controls excess gap integrals and exceptional prime weights. -/

@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical Finset in
/-- Lower-bounds the squared norm of a sheared digit-filtration family after inserting a coupled node. -/
theorem shear_family_fourier_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis (E i) (E j) v L L')
    {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') (A : Finset σ) (hEventualTailBound : i ∉ A) (hSecondPivotNotMem : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (complementVar : DigitSampleSpace → Δ), Indep (E α) complementVar ∧ IsDeterminedBy (commonRefinement L Z') (commonRefinement (E α) complementVar) ∧
      IsDeterminedBy (commonRefinement (E α) complementVar) (commonRefinement L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) r) ^ 2 +
            2 * (t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ b i) fun _ ↦ b j) +
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ b i) - fun _ ↦ b j) m))
                (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, totalValuation p n (b α) -
              3 * t * excessGapTotalValuation p n N (fun _ ↦ b i) (fun _ ↦ b j) / (N.card - 2)) ≤
      radialNorm (realPlaceFourierKernel p (insert v N) (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) v
        (t • kernelPartitionFiltration W (commonRefinement L Z'))) r) ^ 2 := by
  set Q := fun α ↦ α = i ∨ α = j
  have hR := (uniform_coordinate_partition hE Q).snd
  have hu := (locally_uniform_pi_iff.1 hE).1
  have hC := pair_conv_pairing_ge_of_zero_err S hW (fun _ ↦ hb _) (fun _ ↦ hb _)
    (fun _ ↦ hint) (uniform_fourier_profiles_eq_transfers hW (hb _) (hb _) hint hk hd).1 hk (DigitFrameOperations.uniform_pair_of_uniform_frame hE hij)
    (indep_of_disjoint_uniform_coordinates hE Q (fun _ _ h ↦ by simp [commonRefinement, h, Q]) fun _ _ h ↦ funext fun a ↦ h a.1 a.2)
    ⟨(digit_box_replication_family S (hb ·.1)).replication_bound _ hR, digit_box_stabilizer_fixed S (hb ·.1) hR⟩ statusFlagWeight hF t hZ'
  have H := prime_point_complex_kernel_properties N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j))
  rw [shiftedPairProfileConv, ← dist_le_zero.1 ((H.dist_le_of_near_minimizers (prime_point_complex_kernel_properties N _)).trans_eq ?_)] at hC
  · have he := H.eq
    simp only [FourierKernelPairing.radialNorm_fourierKernel_eq_lift]
    refine le_trans ?_ ((prime_point_complex_kernel_properties _ _).two_objective_sub_norm_sq_le H.fin |>.trans (sub_le_self _ (by positivity)))
    simp only [CompletedFamilyFiltration.divisorDegree, sum_map, ProjectiveDigit.invFun_prime_field_point_apply, sum_insert statusFlagWeight, Function.update_self] at he ⊢
    have hip : ∑ α ∈ A, totalValuation p n (b α) ≤ conePairing (kernelPartitionFiltration W (commonRefinement L Z')) (assembleDigitBox S n (fun α : Subtype (¬Q ·) ↦ b α) fun ω α ↦ E α ω) := by
      have hl := hZ'.1.commonRefinement hZ'.2.1
      refine (sum_subtype_of_mem _ ?_).symm.trans_le ((sum_le_sum fun a ha ↦ ?_).trans ((sum_le_univ_sum_of_nonneg fun a ↦ ?_).trans (pairing_finset_box_fold _ univ _)))
      · rintro _ _ (rfl | rfl) <;> contradiction
      · obtain ⟨Δ, c, hc, h1, h2⟩ := hA _ (mem_subtype.1 ha)
        rw [partitionFiltration_eq_of_mutual_factor h1 h2, pairing_joint_partition_eq_valuation S (hb _) (hu _) hc]
      · rw [cone_pairing_comm]
        exact assembled_pairing_nonneg S (hb _) (hu _) ((partitionFiltration_fixed_by_stabilizer hl).fixed_over_finite_digits_of_local hl)
    rw [sum_congr (s₁ := N) rfl fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw statusFlagWeight)]]
    nlinarith [hip, mul_nonneg N.card.cast_nonneg t.coe_nonneg]
  simp [sum_eq_zero_iff_of_nonneg, OnePoint.forall, hInftyNotMemN, extendFamilyToOnePoint, shearedDigitFiltration, assembleDigitBox]
  intro x _
  obtain ⟨ℒ, hL, hmem, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (uniform_sheared_coords hij hE x.cast)
  have hu := fun α ↦ hmem α _ (prime_power_assembly_mem_cone S (hb α))
  rw [hL.finset_box_fold_split_two hij hu, show (univ.erase i).erase j = univ.map (.subtype (¬Q ·)) by ext; simp [Q, and_comm],
    hL.finset_box_map_embedding _ fun α _ ↦ hu _]
  congr 1
  · simp [shearResidueTuple, projectiveDigitPair, indexedStep, projectiveLinearDigit, projectiveComplementDigit, hij.symm]
  · exact finset_box_fold_congr_on fun a _ ↦ by simp [shearResidueTuple, mt Or.inl a.2]

end ShuktaAnalysis
