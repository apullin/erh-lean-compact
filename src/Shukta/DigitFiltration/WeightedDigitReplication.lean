module

public import Shukta.DigitFiltration.ProjectiveModelDecompositions

/-! Constructs weighted line and hyperplane models on uniform digit frames, transports and rescales independent copies, and proves Gaussian moment bounds and preservation of normalized matrix ranks. -/

section
section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space RankedSubspaceSystem ValuedFiltration

theorem nonpos_of_linear_le_sqrt {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have hScalarNeZero := (sq_nonneg _).trans_lt hN
  have e := Real.mul_self_sqrt hScalarNeZero.le
  have := h N (by exact_mod_cast hScalarNeZero)
  nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ hr).1 (lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hScalarNeZero.le]))) (Real.sqrt_pos.2 hScalarNeZero)]
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

variable [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]
/-- An isometric orbit whose successive copies are orthogonal to the preceding convolution witnesses the replication bound. -/
theorem replication_bound_of_orthogonal_copies {x : X} (g : ℕ → DigitRenamingGroup)
    (h : ∀ N, conePairing (iteratedBoxSum (fun i => g i • x) N) (g N • x) = 0) : IsNonpositiveOnFixedPoints x := fun p hp => by
  have hn : ∀ i, radialNorm (g i • x) = radialNorm x := fun i => by
    rw [radialNorm, radialNorm, ← dist_smul (g i) x 0, digit_smul_zero]
  have b (N : ℕ) : radialNorm (iteratedBoxSum (fun i => g i • x) N) = radialNorm x * √N := by
    induction N with
    | zero => simp [iteratedBoxSum]
    | succ n ih =>
      refine (pow_left_inj₀ (radial_norm_nonneg _) (mul_nonneg (radial_norm_nonneg x) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
      rw [iteratedBoxSum, radial_norm_sq_box, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      grind
  have e : ∀ i, conePairing p (g i • x) = conePairing x p := fun i => by rw [cone_pairing_comm, ← pairing_smul_eq (g i) x p, hp]
  refine nonpos_of_linear_le_sqrt (D := radialNorm x * radialNorm p) fun N _ => ?_
  have h₁ := sum_pairing_le_iterated_box_pairing p (fun i => g i • x) N
  have h₂ := abs_cone_pairing_le_mul_norm p (iteratedBoxSum (fun i => g i • x) N)
  rw [b] at h₂
  simp [e, Finset.sum_const, nsmul_eq_mul] at h₁
  grind
/-- The norm of a convolution of disjoint supported renamings of a replication-bounded element grows at most with the square root of their number. -/
theorem norm_renamed_box_fold_le {I σ J} (h : IsDisjointBlockCopySequence ∅ I σ J) {x : X} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOffCoordinates I x) {N : ℕ} (pos : 0 < N) :
    radialNorm (iteratedBoxSum (fun i => σ i • x) N) ≤ radialNorm x * √N := by
  have hm := dist_sq_average_swaps_le h (u := x) (by simp_all) pos
  rw [proj_empty_support_eq_global_proj hx, (nonpositive_on_fixed_iff_proj_eq_zero x).1 hN, ← radialNorm, averageBoxPrefix, radial_norm_smul] at hm
  have hScalarNeZero : (0 : ℝ) < N := by simp_all
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hScalarNeZero] at hm
  rw [← Real.sqrt_sq (radial_norm_nonneg x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {ι : Type} [Fintype ι] {Γ Δ Θ Γ' Δ' : Type}
local notation "𝔽" => W.M.F
local notation "𝕊" => W.M.Sub

theorem IsNonpositiveOnFixedPoints.slopeMoment {x : W.M.F} (h : IsNonpositiveOnFixedPoints x) : x.slopeMoment = 0 := by
  have inv (c : ℝ) : IsGloballyDigitFixed ((0 : 𝔽).translateLevels c) := fun g => by
    rw [W.smul_eq_act_on_filtration, W.filtration_action_shift, W.filtration_action_zero]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  simp [pairing_translate_right] at h₁ h₂
  linarith
theorem supported_realization_of_supported_input {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) : IsFixedOffCoordinates I (W.F x) :=
  realization_supported_of_input_support h
/-- Replication bounds and finite support force nonpositive integrated rank on subspaces generated away from that support. -/
theorem integrated_rank_nonpos_of_away {I : Finset RichIndex} {x : 𝔽} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x) {S : 𝕊 ι}
    (hS : SubspaceSystem.IsGeneratedSubspace (generatorsAwayFrom W I) ι S) : integratedFiltrationRank x S ≤ 0 := by
  obtain ⟨I', hd, hw⟩ : ∃ I', Disjoint I I' ∧ SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU
                exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, by simp, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (generating_steps_mono_support (by simp) hU),
        b.mono fun _ hU => .gen (generating_steps_mono_support (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a
                   exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a
                     exact ⟨I', d, a.comap t⟩
  obtain ⟨σ, J, hc, hJ⟩ := exists_fresh_disjoint_copy_sequence (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := exists_integrated_rank_norm_bound S
  have e (i : ℕ) : integratedFiltrationRank (σ i • x) S = integratedFiltrationRank x S := by
    have k : centeredRankIntegrand (σ i • x) ((W.act.hom (σ i)).app ι S) = centeredRankIntegrand x S := funext fun a => by
      rw [centeredRankIntegrand, centeredRankIntegrand, step_smul_action, ← SubspaceSystem.Hom.subspace_hom_app_pow, ← SubspaceSystem.Hom.subspace_hom_app_inf, W.subspace_action_preserves_rank, W.subspace_action_preserves_rank]
    rw [SubspaceSystem.Hom.subspace_hom_agree_on_generated (W.act.hom (σ i)) (ψ := SubspaceSystem.Hom.identityHom _)
      (fun U hU => action_fixes_steps_of_disjoint_support (hc.is_convergent_basis_average i).renaming.1 (Finset.disjoint_union_left.2 ⟨hd, hJ i⟩) hU) hw] at k
    simp_all [integratedFiltrationRank]
  have h₁ (N : ℕ) : N * integratedFiltrationRank x S ≤ integratedFiltrationRank (iteratedBoxSum (fun i => σ i • x) N) S := by
    induction N with
    | zero =>
      have : integratedFiltrationRank (0 : 𝔽) S = 0 := by
        cases isEmpty_or_nonempty ι
        · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]
        · rw [integrated_rank_eq_card_mul_pairing, radial_norm_eq_zero_iff.1 ((norm_normalizedPowerFiltration ι 0).trans (radial_norm_eq_zero_iff.2 rfl)), cone_pairing_zero_right, mul_zero]
      simp [iteratedBoxSum, this]
    | succ n ih => rw [iteratedBoxSum]
                   push_cast
                   linarith [integrated_rank_add_le_box (iteratedBoxSum (fun i => σ i • x) n) (σ n • x) S, e n]
  refine nonpos_of_linear_le_sqrt (D := C * radialNorm x) fun N hScalarNeZero => ?_
  linarith [h₁ N, hfv (iteratedBoxSum (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (norm_renamed_box_fold_le hc hN hx hScalarNeZero) hC]
/-- For a replication-bounded supported filtration, orthogonality to every away generator forces zero integrated rank on each away generated subspace. -/
theorem inner_eq_zero_of_step_inner_zero {I : Finset RichIndex} {x y : 𝔽} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x)
    (ind : ∀ U ∈ generatorsAwayFrom W I, ∀ a, subspaceRank (U ⊓ x.step a) = subspaceRank U * subspaceRank (x.step a)) (hy : IsGeneratedAwayFiltration W I y) : conePairing x y = 0 :=
  pairing_zero_of_generated_rank_zero hN.slopeMoment (fun _ hS => integrated_rank_zero_of_generators hN.slopeMoment (fun _ _ _ h => integrated_rank_nonpos_of_away hN hx h) (fun U hU => by
    have e : ∀ a, centeredRankIntegrand x U a = subspaceRank U * centeredRankIntegrand x (⊤ : 𝕊 Unit) a := fun a => by
      simp only [centeredRankIntegrand, SubspaceSystem.Sub.subspace_pow_unit_eq, top_inf_eq, rank_top_eq_card_mul_system_rank, Fintype.card_unit, one_mul, W.mass]
      grind
    have e' : integratedFiltrationRank x U = subspaceRank U * integratedFiltrationRank x (⊤ : 𝕊 Unit) := by simp [integratedFiltrationRank, e, integral_const_mul]
    rw [e', integrated_rank_top, hN.slopeMoment]
    simp) hS) hy
section Normal
open ProbabilityTheory

variable {L : Type*} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} {p q r : ℝ}


private theorem integral_sq_linear_gaussian_pair (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = α ^ 2 + β ^ 2 := by
  simpa using (integral_bivariateGaussianLaw α 0 (-β) (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)).symm.trans
    (integral_sub_sq_bivariateGaussian α 0 (-β))

/-- For a Gaussian pair law with zero filtration pairing, the rank of every step intersection factors into the two marginal ranks. -/
theorem gaussian_step_inf_val_eq_mul (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTailProb p q r a b)
    (h0 : conePairing x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hl :=
    joint_slope_measure_eq_of_rectangle x y fun a b => by rw [h, bivariateGaussianLaw_quadrant_eq]
  have e1 : radialNorm x ^ 2 = p ^ 2 := by
    rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, hl, bivariateGaussianLaw, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simpa using integral_sq_linear_gaussian_pair p 0
  have e2 : radialNorm y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_snd_map_eq_slope_measure x y, hl, bivariateGaussianLaw, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    exact integral_sq_linear_gaussian_pair q r
  rw [conePairing, e1, e2, dist_sq_eq_slope_difference_moment, hl, integral_sub_sq_bivariateGaussian] at h0
  rw [← joint_slope_real_Ici_prod_univ x y a, ← joint_slope_real_univ_prod_Ici x y b, ← joint_slope_real_Ici_prod_Ici, hl, bivariateGaussianLaw,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ),
    map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 (by linarith : p * q = 0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [Set.preimage, ha]
  · have e (s t : Set ℝ) : (fun z => (p * z.1, 0 * z.1 + r * z.2)) ⁻¹' (s ×ˢ t) = ((p * ·) ⁻¹' s) ×ˢ ((r * ·) ⁻¹' t) := by aesop
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ, ENNReal.toReal_mul, mul_one, one_mul]

end Normal

/-- Steps of two realizations from disjoint supports have intersection rank equal to the product of their ranks. -/
theorem rank_inf_realization_steps_of_disjoint {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') (a b : ℝ) :
    subspaceRank ((W.F x).step a ⊓ (W.F x').step b) = subspaceRank ((W.F x).step a) * subspaceRank ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact gaussian_step_inf_val_eq_mul (L := 𝕊 Unit) hn (W.realizations_orthogonal_of_disjoint h h' hd) a b

/-- A finitely supported input admits countably many renamings with pairwise disjoint supports. -/
theorem exists_pairwise_disjoint_renamings {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) :
    ∃ (g : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsSupportedFiltration (J i) := by
  obtain ⟨σ, J, hc, -⟩ := exists_fresh_disjoint_copy_sequence (Finset.disjoint_empty_left I) ∅
  refine ⟨σ, J, hc.disjoint_base_supports, fun i => ?_⟩
  obtain ⟨τ, hg, hinv, e, -⟩ := hc.is_convergent_basis_average i
  rw [← e]
  refine h.move ?_ ?_ <;> ext a b <;> simp only [HasSpliceSupportBounds.partition_move_iff, HasSpliceSupportBounds.coordPartition_iff,
    HasSpliceSupportBounds.complCoordPartition_iff, hg, DigitProbabilityLemmas.digit_coordinate_permutation_symm_apply]
  exacts [(Finset.forall_mem_image (p := fun n => a n = b n)).symm, ⟨fun H m hm => hinv m ▸ H (permuteDigitIndex τ m) fun h => hm (Finset.mem_image.2 ⟨_, h, hinv m⟩),
    fun H n hn => H _ ((Function.Involutive.injective hinv).mem_finset_image.not.2 hn)⟩]


theorem admissible_realization_replication_bound {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : IsNonpositiveOnFixedPoints (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJ, hgx⟩ := exists_pairwise_disjoint_renamings hI
  have d (n : ℕ) : Disjoint ((Finset.range n).biUnion J) (J n) := (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => hJ (Finset.mem_range.mp hi).ne
  have hC (i : ℕ) : g i • W.F x = W.F (x.move (g i).1) := W.act_on_realized_test_function (g i) ⟨I, hI⟩
  have hsum (n : ℕ) : ∃ y : IndexedPartitionFiltration RichIndex, y.IsSupportedFiltration ((Finset.range n).biUnion J) ∧
      iteratedBoxSum (fun i => g i • W.F x) n = W.F y := by
    induction n with
    | zero => exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, by rw [W.realization_zero_test_function]
                                                                                                                               rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (x.move (g n).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (d n)
      · rw [W.add _ _ _ _ hy (hgx n) (d n), ← hy', ← hC]
        rfl
  refine replication_bound_of_orthogonal_copies g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', hC]
  exact W.realizations_orthogonal_of_disjoint hy (hgx N) (d N)

theorem partitionFiltration_replication_bound {Z : DigitSampleSpace → Γ} (h : Loc Z) : IsNonpositiveOnFixedPoints (kernelPartitionFiltration W Z) := admissible_realization_replication_bound $ kernel_partition_admissible_of_local h

/-- This records the replication bound for the indicated realization or family. -/
theorem DigitBlock.replication_bound (B : DigitBlock) : IsNonpositiveOnFixedPoints (B.top W) ∧ IsNonpositiveOnFixedPoints (B.negateInput W) := by
  rw [B.partition_filtration_eq_box_complement]
  exact ⟨.g (partitionFiltration_replication_bound $ DigitProbabilityLemmas.local_restrict_digit_coordinates _) _,
    .g (admissible_realization_replication_bound ⟨_, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩) _⟩

/-- Orthogonality to invariant filtrations and the given replication bounds imply that the convolution of the two scaled terms is replication bounded. -/
theorem replication_bound_smul_box {x x' : W.M.F} (h : IsNonpositiveOnFixedPoints x) (h' : IsNonpositiveOnFixedPoints x') (h'' : IsNonpositiveOnFixedPoints (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, IsGloballyDigitFixed p → conePairing x p = 0 ∧ conePairing x' p = 0) (a b : ℝ≥0) :
    IsNonpositiveOnFixedPoints (a • x ⊞₂ b • x') := by
  grind [IsNonpositiveOnFixedPoints, cone_pairing_comm, pairing_zero_on_two_generator_cone]

theorem IsReductionCompatible.replication_bound {Ξ oppositeFiltration x y : W.M.F} (hOppositeFiltrations : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration) (hy : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) (h : IsReductionCompatible Ξ x y)
    (hN : IsNonpositiveOnFixedPoints y) (hk : ∀ p : W.M.F, IsGloballyDigitFixed p → ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration p ∧ conePairing Ξ p = 0) (t : ℝ≥0) :
    IsNonpositiveOnFixedPoints (x ⊞₂ t • Ξ) := by
  have s := hOppositeFiltrations.is_split_along_smul hOppositeFiltrations.is_split_along_opposite_left t
  grind [→ pairing_le_of_ray_equiv hOppositeFiltrations (h' := .reductionChain_refl ..),
    hOppositeFiltrations.is_split_along_box hy s,
    h.slopeMeasure.2.2, cone_pairing_comm, cone_pairing_smul_right, IsNonpositiveOnFixedPoints,
    (hOppositeFiltrations.smul t).pairing_sum_le_pairing_box, hOppositeFiltrations.is_split_along_scale_pair]

/-- A supported realization is orthogonal to every filtration generated away from its support. -/
theorem pairing_realization_zero_of_away {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) {y : 𝔽}
    (hy : IsGeneratedAwayFiltration W I y) : conePairing (W.F x) y = 0 := by
  refine inner_eq_zero_of_step_inner_zero (admissible_realization_replication_bound ⟨I, h⟩) (supported_realization_of_supported_input h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩ a
  rw [inf_comm, mul_comm]
  exact rank_inf_realization_steps_of_disjoint h hx' hd a b

/-- This constructs a unit-subspace indicator filtration shifted by the negative rank of that subspace. -/
def centeredIndicator (U : 𝕊 Unit) : 𝔽 := (ValuedFiltration.unitStep U).translateLevels (-subspaceRank U)

private theorem pairing_indicator_centeredIndicator (U V : 𝕊 Unit) :
    conePairing (ValuedFiltration.unitStep U) (centeredIndicator V) = subspaceRank (U ⊓ V) - subspaceRank U * subspaceRank V := by
  rw [centeredIndicator, pairing_translate_right, pairing_unit_step_unit_step, slope_moment_unit_step]
  change val (U ⊓ V) + -subspaceRank V * val U = val (U ⊓ V) - val U * subspaceRank V
  ring

theorem smul_centeredIndicator (g : DigitRenamingGroup) (U : 𝕊 Unit) : g • centeredIndicator U = centeredIndicator ((W.act.hom g).app Unit U) :=
  ValuedFiltration.ext <| funext fun a => by
    simp [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_step, centeredIndicator, step_unit_step, W.subspace_action_preserves_rank g Unit U]
    aesop

theorem pairing_centeredIndicator_eq_sub (U : 𝕊 Unit) (y : 𝔽) :
    conePairing (centeredIndicator U) y = conePairing (ValuedFiltration.unitStep U) y - subspaceRank U * y.slopeMoment := by
  rw [centeredIndicator, pairing_translate_left]
  ring

theorem centered_indicators_orthogonal_of_rank {U V : 𝕊 Unit} (h : subspaceRank (U ⊓ V) = subspaceRank U * subspaceRank V) :
    conePairing (centeredIndicator U) (centeredIndicator V) = 0 := by
  rw [pairing_centeredIndicator_eq_sub, pairing_indicator_centeredIndicator, h, centeredIndicator, slope_moment_translate, slope_moment_unit_step,
    show Shukta.totalValuation (𝕊 Unit) = 1 from W.mass]
  change subspaceRank U * subspaceRank V - subspaceRank U * subspaceRank V - subspaceRank U * (subspaceRank V + -subspaceRank V * 1) = 0
  ring

theorem supported_centered_step_indicator {I : Finset RichIndex} {y : 𝔽} (h : IsFixedOffCoordinates I y) (a : ℝ) :
    IsFixedOffCoordinates I (centeredIndicator (y.step a)) := by
  intro g I' hg hd
  rw [smul_centeredIndicator, ← step_smul_action, h g I' hg hd]

/-- The distance caused by shearing an independent uniform input is at most the given tolerance after convolution with the reference filtration. -/
def HasApproxShiftInvariance [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (DigitSampleSpace → Γ) → W.M.F) (Z : DigitSampleSpace → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, IsLocallyUniform E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

/-- Shearing the first coordinate by the second of a jointly uniform pair changes their convolved output by at most the prescribed distance. -/
def IsApproxDigitLe [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (DigitSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsLocallyUniform (commonRefinement E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (DigitSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsLocallyUniform (commonRefinement E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

/-- This family is equivariant and sends uniform random variables to replication-bounded filtrations. -/
structure IsEquivariantReplicationFamily [Fintype Γ] (x : (DigitSampleSpace → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  replication_bound : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (x E)

variable [W.IsDense]

theorem replication_bound_centered_step {I : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) (a : ℝ) :
    IsNonpositiveOnFixedPoints (centeredIndicator ((W.F x).step a)) := by
  obtain ⟨g, J, shift_scale_tendsto_atTop, hgx⟩ := exists_pairwise_disjoint_renamings h
  have hz : ∀ i, g i • centeredIndicator ((W.F x).step a) = centeredIndicator ((W.F (x.move (g i))).step a) :=
    fun i => by rw [smul_centeredIndicator, W.realization_step_equivariant (g i) x a ⟨I, h⟩]
  set c := centeredIndicator ((W.F x).step a)
  refine replication_bound_of_orthogonal_copies g fun N => ?_
  rw [cone_pairing_comm]
  suffices ∀ n ≤ N, IsGeneratedAwayFiltration W (J N) (iteratedBoxSum (fun i => g i • c) n) ∧
      conePairing (g N • c) (iteratedBoxSum (fun i => g i • c) n) = 0 from (this N le_rfl).2
  intro n hn
  induction n with
  | zero => exact ⟨(is_closed_cone_generated_away _).1.zero, cone_pairing_zero_right _⟩
  | succ n ih =>
    have o : IsGeneratedAwayFiltration W (J N) (g n • c) := by
      rw [hz]
      exact (supported_centered_step_indicator (realization_supported_of_input_support (hgx _)) a).complCoordPartition (shift_scale_tendsto_atTop (by omega))
    obtain ⟨m, e⟩ := ih (by omega)
    have f := centered_indicators_orthogonal_of_rank (rank_inf_realization_steps_of_disjoint (W := W) (hgx N) (hgx n) (shift_scale_tendsto_atTop (by omega)) a a)
    rw [← hz n, pairing_centeredIndicator_eq_sub] at f
    rw [hz N, pairing_centeredIndicator_eq_sub] at e ⊢
    refine ⟨(is_closed_cone_generated_away _).1.box _ m _ o, ?_⟩
    rw [iteratedBoxSum, slope_moment_box_add, unit_step_pairing_add_of_pairing_add ((pairing_realization_zero_of_away (hgx N) ((is_closed_cone_generated_away _).1.box _ m _ o)).trans
      (by rw [pairing_realization_zero_of_away (hgx N) m, pairing_realization_zero_of_away (hgx N) o, add_zero])) a]
    linarith

theorem unitStep {I : Finset RichIndex} {U : W.M.Sub Unit} (hU : U ∈ supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : IsGeneratedAwaySubspace W I S) :
    RankedSubspaceSystem.subspaceRank (M := W.M) (S ⊓ SubspaceSystem.Sub.pow ι U) = RankedSubspaceSystem.subspaceRank S * RankedSubspaceSystem.subspaceRank U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := SubspaceSystem.Sub.pow ι ((W.F x).step a)
  set l := subspaceRank ((W.F x).step a)
  have word : ∀ B, SubspaceSystem.IsGeneratedSubspace (generatorsAwayFrom W I) ι B → subspaceRank (B ⊓ X) = subspaceRank B * l := fun B hB => by
    have hN := replication_bound_centered_step (W := W) hx a
    have := integrated_rank_zero_of_generators hN.slopeMoment (fun _ _ _ h => integrated_rank_nonpos_of_away hN
      (supported_centered_step_indicator (realization_supported_of_input_support hx) a) h) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [integrated_rank_unit_eq_pairing, pairing_indicator_centeredIndicator, rank_inf_realization_steps_of_disjoint hx' hx hd.symm b a, sub_self]) hB
    rw [centeredIndicator, integrated_rank_shifted_indicator] at this
    linarith
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X)| ≤ _ :=
    (ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans (ContinuousValuedLattice.valuation_distance_inf_inf_le S B X)
  have h2 : |subspaceRank S - subspaceRank B| ≤ _ := ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance S B
  rw [lt_div_iff₀ (by positivity)] at hd
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg l), abs_sub (subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X)) ((subspaceRank S - subspaceRank B) * l), abs_mul (subspaceRank S - subspaceRank B) l,
    congrArg abs (show subspaceRank (S ⊓ X) - subspaceRank S * l = subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X) - (subspaceRank S - subspaceRank B) * l by
      grind)]

theorem pairing_supported_away_eq_zero {I : Finset RichIndex} {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x)
    (hy : IsGeneratedAwayFiltration W I y) : conePairing x y = 0 := by
  refine inner_eq_zero_of_step_inner_zero hN hx (fun U ⟨I', hd, hU⟩ a => ?_) hy
  simpa [SubspaceSystem.Sub.subspace_pow_unit_eq, inf_comm, mul_comm] using unitStep hU (IsFixedOffCoordinates.complCoordPartition hx hd.symm a)

theorem pairing_block_away_eq_zero {B : DigitBlock} {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsOffDivisor W y) : conePairing x y = 0 :=
  pairing_smul_eq _ x y ▸ pairing_supported_away_eq_zero (hN.g _) hx hy

theorem pairing_eq_zero_of_disjoint_support {I I' : Finset RichIndex} (hd : Disjoint I I') {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOffCoordinates I x) (hy : IsFixedOffCoordinates I' y) : conePairing x y = 0 :=
  pairing_supported_away_eq_zero hN hx $ hy.complCoordPartition hd

/-- Filtrations fixed by independent variables are orthogonal if the first is replication bounded. -/
theorem pairing_eq_zero_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOverVariable Z x)
    (hy : IsFixedOverVariable Z' y) : conePairing x y = 0 := by
  grind [h.exists_lift_of_slice_tuple_mem_up, → IsFixedOverVariable.on,
    IsFixedOverVariable.complCoordPartition, pairing_block_away_eq_zero]

theorem IsNonpositiveOnFixedPoints.pairing_invariant_eq_zero {x p : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : HasFiniteRenamingSupport x) (hp : IsGloballyDigitFixed p) : conePairing x p = 0 :=
  pairing_eq_zero_of_disjoint_support disjoint_bot_right hN hx.choose_spec fun g _ _ _ ↦ hp g

theorem box_dist_assoc_of_away {B : DigitBlock} {x y y' : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsOffDivisor W y)
    (hy' : B.IsOffDivisor W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have e : conePairing x (box y y') = conePairing x y + conePairing x y' := by
    grind [pairing_block_away_eq_zero, B.is_closed_cone_away_from_block.1.box _ hy _ hy']
  simpa [cone_box_comm x] using And.intro (model_dist_eq_of_pairing_add _ _ _ e 1)
    (box_ray_shifts_of_pairing_additive _ _ _ e 1 0).symm

/-- Convolving with a replication-bounded element fixed by an independent variable is isometric and associative on filtrations fixed by the other variable. -/
theorem box_dist_assoc_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z' y) (hy' : IsFixedOverVariable Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  grind [h.exists_lift_of_slice_tuple_mem_up, → IsFixedOverVariable.on,
    IsFixedOverVariable.complCoordPartition, box_dist_assoc_of_away]

theorem replication_bound_box_away {B : DigitBlock} {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsOffDivisor W y) (hN' : IsNonpositiveOnFixedPoints y) :
    IsNonpositiveOnFixedPoints (x ⊞₂ y) := fun p hp ↦ by
  have q : B.IsOffDivisor W p :=
    IsFixedOffCoordinates.complCoordPartition (by grind [IsFixedOffCoordinates, IsGloballyDigitFixed]) disjoint_bot_right
  grind [B.is_closed_cone_away_from_block.1.box _ hy _ q, → box_dist_assoc_of_away,
    radial_norm_sq_box, pairing_block_away_eq_zero, IsNonpositiveOnFixedPoints]

/-- Convolution of a supported replication-bounded cone with away filtrations splits squared distances and pairings and commutes with componentwise convolution. -/
theorem box_product_identities_of_cone {B : DigitBlock} {𝒦 : Set W.M.F} (hCone : IsBoxCone 𝒦) (hN : ∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ B.IsFinitelySupportedSubspace x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.IsOffDivisor W y) (hy' : B.IsOffDivisor W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_cone_box_product_formulas hCone B.is_closed_cone_away_from_block.1
    (by grind [pairing_block_away_eq_zero]) hx hx' hy hy'

/-- For independent variables the stated replication bounds yield the squared-distance, pairing, and convolution product identities. -/
theorem box_product_identities_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : IsNonpositiveOnFixedPoints x)
    (hN' : IsNonpositiveOnFixedPoints x') (hBoxReplicationBound : IsNonpositiveOnFixedPoints (x ⊞₂ x')) (hx : IsFixedOverVariable Z x) (hx' : IsFixedOverVariable Z x') (hy : IsFixedOverVariable Z' y)
    (hy' : IsFixedOverVariable Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine orthogonal_cone_box_product_formulas (two_generator_cone_is_additive x x').is_box_cone_of_additive_cone
    (fixed_over_variable_is_closed_cone Z').1 ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ hy hy'
  grind [(fixed_over_variable_is_closed_cone Z).1.box _ hx _ hx', cone_pairing_comm,
    pairing_eq_zero_of_indep, pairing_zero_on_two_generator_cone]

/-- Convolving with a replication-bounded independent filtration preserves the invariant part and preserves replication boundedness when both inputs have it. -/
theorem invariant_part_box_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z' y) : projGloballyFixed (x ⊞₂ y) = projGloballyFixed y ∧ (IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (x ⊞₂ y)) := by
  have e p (hp : IsGloballyDigitFixed p) := (box_product_identities_of_indep h hN
    (by simp [IsNonpositiveOnFixedPoints]) (by simpa) hx (fun g _ ↦ digit_smul_zero g) hy (hp.idempotent_fixes_image _)).2.1
  simp at e
  exact ⟨proj_eq_of_pairing_eq_on_cone globally_fixed_is_closed_cone.1 globally_fixed_is_closed_cone.2 e,
    by simp +contextual [IsNonpositiveOnFixedPoints, e]⟩

section
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}

/-- This folds the convolution of a list-indexed family from right to left starting at zero. -/
private noncomputable def listBoxFold (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0
end

/-- Finite independent cone families have decomposable distances and pairings even after adding an independent term, and convolution distributes componentwise. -/
theorem finset_box_independent_cones {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} {Z' : DigitSampleSpace → Δ}
    (h : IsIndependentDigitFamily Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (hCone : ∀ α, IsBoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : IsFixedOverVariable Z' y) (hy' : IsFixedOverVariable Z' y') :
    IsNonpositiveOnFixedPoints (finsetBoxFold Finset.univ x) ∧
    dist (finsetBoxFold Finset.univ x ⊞₂ y) (finsetBoxFold Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    conePairing (finsetBoxFold Finset.univ x ⊞₂ y) (finsetBoxFold Finset.univ x' ⊞₂ y') = ∑ α, conePairing (x α) (x' α) + conePairing y y' ∧
    finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ x' = finsetBoxFold Finset.univ fun α => x α ⊞₂ x' α := by
  -- Choose disjoint supports once so the tail of each list is away from its head.
  rcases h.exists_disjoint_support_realization with ⟨g, I, D, H⟩
  rcases inv_surjective g with ⟨g, rfl⟩
  have S j u hu := (hN j u hu).imp_right fun f ↦
    (f.smul _).fixed_off_of_depends_on (H j)
  let M (u : σ → _) := ∀ j, u j ∈ 𝒦 j
  have A {u v} (hu : M u) (hv : M v) {l} (hl : List.Nodup l) :
      IsNonpositiveOnFixedPoints (listBoxFold l u) ∧
      dist (listBoxFold l u) (listBoxFold l v) ^ 2 = (l.map fun j ↦ dist (u j) (v j) ^ 2).sum ∧
      conePairing (listBoxFold l u) (listBoxFold l v) = (l.map fun j ↦ conePairing (u j) (v j)).sum ∧
      box (listBoxFold l u) (listBoxFold l v) = listBoxFold l fun j ↦ box (u j) (v j) := by
    induction hl with
    | nil => simp [listBoxFold, IsNonpositiveOnFixedPoints]
    | @cons a l ha _ ih =>
      let B := DigitBlock.mk g (I a)
      have c := (@DigitBlock.is_closed_cone_away_from_block _ _ W B).1
      have f {w} (hw : M w) : B.IsOffDivisor W (listBoxFold l w) := by
        rw [listBoxFold, List.foldr_map]
        exact l.foldrRecOn _ c.zero fun _ ht j hj ↦
          c.box _ ((S j _ (hw j)).2.complCoordPartition $ D $ ha j hj) _ ht
      have e := box_product_identities_of_cone (B := B) (hCone a) (S a) (hu a) (hv a) (f hu) (f hv)
      simp [ih] at e
      exact ⟨(S a _ (hu a)).elim fun m s ↦ replication_bound_box_away m s (f hu) ih.1, e⟩
  have hl := (@Finset.univ σ _).nodup_toList
  rcases A hx hx' hl with ⟨n, d, i, b⟩
  have f {u} (hu : M u) : IsFixedOverVariable (fun ω j ↦ Z j ω) (finsetBoxFold .univ u) :=
    (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun j _ ↦
      (hN j _ (hu j)).2.mono fun _ _ e ↦ congrFun e j
  rcases box_product_identities_of_indep h' n (A hx' hx hl).1
    (b ▸ (A (fun j ↦ (hCone j).box _ (hx j) _ (hx' j)) hx hl).1)
    (f hx) (f hx') hy hy' with ⟨p, q, _⟩
  rw [Finset.sum_map_toList] at d i
  exact ⟨n, d ▸ p, i ▸ q, b⟩

/-- A jointly independent family of fixed replication-bounded filtrations lies in a flat cone of replication-bounded elements. -/
theorem exists_flat_cone_of_indep_family {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z)
    {x : σ → W.M.F} (hx : ∀ α, IsNonpositiveOnFixedPoints (x α) ∧ IsFixedOverVariable (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsNonpositiveOnFixedPoints y := by
  -- The cone is the range of the fold with nonnegative coefficients.
  let F (c : σ → NNReal) := finsetBoxFold .univ fun i ↦ c i • x i
  have C i := two_generator_cone_is_additive (x i) 0
  have m (c : σ → _) i := (C i).smul (c i) (x i) ⟨1, 0, by simp⟩
  rcases exists_uniform_indep_of_local Unit (Loc.indexedSubspaceProduct h.1) with ⟨E, _, r⟩
  have P c d := finset_box_independent_cones h r.symm (fun i ↦ (C i).is_box_cone_of_additive_cone)
    (by
      simp
      exact fun i a ↦ ⟨(hx i).1.smul a, (fixed_over_variable_is_closed_cone _).1.smul a _ (hx i).2⟩)
    (m c) (m d) (fun g _ ↦ digit_smul_zero g) fun g _ ↦ digit_smul_zero g
  simp [smul_box_smul_same] at P
  refine ⟨Set.range F, ⟨⟨0, finset_box_fold_eq_zero fun _ _ ↦ by simp⟩, ?_, ?_, ?_⟩,
    fun i ↦ ?_, ?_⟩ <;> simp [F, P, (P _ 0).1, cone_pairing_smul_right, add_mul, Finset.sum_add_distrib]
  · exact fun a c ↦ ⟨a • c, by simp [smul_box_fold_finset, mul_smul]⟩
  · classical
    refine ⟨Pi.single i 1, ?_⟩
    rw [(C i).finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ i) ⟨1, 0, by simp⟩
      (by simp_all)]
    simp

/-- An away filtration is compatible with a block-supported replication-bounded opposite pair and pairs trivially with both members. -/
theorem away_compatible_with_opposite {B : DigitBlock} {a a' y : W.M.F} (h : ValuedFiltration.IsOppositeFiltration a a') (ha : IsNonpositiveOnFixedPoints a ∧ B.IsFinitelySupportedSubspace a)
    (ha' : IsNonpositiveOnFixedPoints a' ∧ B.IsFinitelySupportedSubspace a') (hy : B.IsOffDivisor W y) : ValuedFiltration.IsSplitAlongFiltration a a' y ∧ conePairing a y = 0 ∧ conePairing a' y = 0 := by
  grind [h.is_split_along_iff_pairing_sum_zero, cone_pairing_comm, pairing_block_away_eq_zero]

/-- An opposite pair of finitely supported replication-bounded filtrations is compatible with every invariant filtration and pairs trivially with it. -/
theorem compatible_with_invariant_of_opposite {a a' p : W.M.F} (h : ValuedFiltration.IsOppositeFiltration a a') (ha : IsNonpositiveOnFixedPoints a ∧ HasFiniteRenamingSupport a) (ha' : IsNonpositiveOnFixedPoints a' ∧ HasFiniteRenamingSupport a')
    (hp : IsGloballyDigitFixed p) : ValuedFiltration.IsSplitAlongFiltration a a' p ∧ conePairing a p = 0 ∧ conePairing a' p = 0 := by
  grind [h.is_split_along_iff_pairing_sum_zero, cone_pairing_comm, IsNonpositiveOnFixedPoints.pairing_invariant_eq_zero]

/-- Convolution with a scaled member of either side of a compatible, supported replication-bounded opposite pair preserves the replication bound. -/
theorem replication_bound_box_either_opposite {a a' x : W.M.F} (h : ValuedFiltration.IsOppositeFiltration a a') (ha : IsNonpositiveOnFixedPoints a ∧ HasFiniteRenamingSupport a)
    (ha' : IsNonpositiveOnFixedPoints a' ∧ HasFiniteRenamingSupport a')
    (hx : IsNonpositiveOnFixedPoints x) (hk : ValuedFiltration.IsSplitAlongFiltration a a' x) (c : ℝ≥0) : IsNonpositiveOnFixedPoints (x ⊞₂ c • a) ∧ IsNonpositiveOnFixedPoints (x ⊞₂ c • a') := by
  grind [h.symm, hk.symm, IsReductionCompatible.replication_bound, IsReductionCompatible.reductionChain_refl,
    → compatible_with_invariant_of_opposite]

/-- Combining a block complement with its bottom filtration produces an opposite pair with the stated compatibility criterion. -/
theorem complementPair {B : DigitBlock} {x setupCost : W.M.F} (hx : IsNonpositiveOnFixedPoints x ∧ B.IsFinitelySupportedSubspace x) (hxc : IsNonpositiveOnFixedPoints setupCost ∧ B.IsFinitelySupportedSubspace setupCost)
    (h : x ⊞₂ setupCost = B.top W) :
    ValuedFiltration.IsOppositeFiltration x (setupCost ⊞₂ B.negateInput W) ∧ IsNonpositiveOnFixedPoints (setupCost ⊞₂ B.negateInput W) ∧ B.IsFinitelySupportedSubspace (setupCost ⊞₂ B.negateInput W) ∧
    ∀ u, B.IsFinitelySupportedSubspace u → (ValuedFiltration.IsSplitAlongFiltration x (setupCost ⊞₂ B.negateInput W) u ↔ conePairing u (B.top W) ≤ conePairing u x + conePairing u setupCost) := by
  have s := DigitBlock.compatible_of_block_supported hxc.2
  have o := @DigitBlock.opposite_pairs _ _ W B
  have e : ValuedFiltration.IsOppositeFiltration x _ :=
    (o.symm.box_assoc_of_split_along (DigitBlock.compatible_of_block_supported hx.2).symm s.symm).symm.trans $ h ▸ o
  rcases @DigitBlock.finitely_supported_top _ _ W B with ⟨f, g⟩
  refine ⟨e, ?_, (block_fixed_set_is_closed_cone B).1.box _ hxc.2 _ g, fun u hu ↦ ?_⟩
  · simpa using (replication_bound_box_either_opposite o ⟨B.replication_bound.1, f.finite_support_of_local_fixedness⟩
      ⟨B.replication_bound.2, g.finite_support_of_local_fixedness⟩ hxc.1 s 1).2
  · grind [e.is_split_along_iff_pairing_sum_zero, o.symm.pairing_sum_le_pairing_box s.symm
      (DigitBlock.compatible_of_block_supported hu).symm, o.is_split_along_iff_pairing_sum_zero,
      DigitBlock.compatible_of_block_supported hu, pairing_sum_le_pairing_box u x setupCost]


namespace StabilizerProjection

section
theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := by simp [IsDeterminedBy]
theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  by grind [IsDeterminedBy]
theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  by simp [IsDeterminedBy]
theorem determined_by_of_comp (f : Γ → Δ) (Z : DigitSampleSpace → Γ) : IsDeterminedBy (fun ω => f (Z ω)) Z :=
  by grind [IsDeterminedBy]
theorem indep_right_fst_of_joint {Z : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} {Y' : DigitSampleSpace → Θ} (h : Indep Z (commonRefinement Y Y')) :
    Indep Z Y := h.mono (determined_by_refl Z) (determined_by_pair_left Y Y')
theorem indep_right_snd_of_joint {Z : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} {Y' : DigitSampleSpace → Θ} (h : Indep Z (commonRefinement Y Y')) :
    Indep Z Y' := h.mono (determined_by_refl Z) (determined_by_pair_right Y Y')

theorem exists_disjoint_support_realization {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') :
    ∃ (g : DigitRenamingGroup) (I I' : Finset RichIndex),
    Disjoint I I' ∧ DependsOn (renameDigits g Z) (I : Set RichIndex) ∧ DependsOn (renameDigits g Z') (I' : Set RichIndex) :=
  let ⟨g, I, hI, hRenamedCoordinateSupport⟩ := IsIndependentDigitFamily.exists_disjoint_support_realization (Γ := fun b : Bool => cond b Γ Δ)
    (Z := fun b => match b with | true => Z | false => Z') ⟨fun b => b.rec h.2.1 h.1, fun c => by
      rw [Fintype.prod_bool, ← h.2.2 (c true) (c false)]
      exact DigitProbabilityLemmas.fin_prob_congr fun ω => by aesop⟩
  ⟨g, I true, I false, hI (by decide), hRenamedCoordinateSupport true, hRenamedCoordinateSupport false⟩

variable [Fintype Γ]

theorem exists_renaming_of_fiber_card_eq {E E' : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : DigitRenamingGroup, renameDigits g E = E' ∧ renameDigits g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.commonRefinement h.1 h.2.1) (Loc.commonRefinement h'.1 h'.2.1)
    fun c => by simp [Prod.ext_iff]
                rw [h.2.2, h'.2.2, hE.2, hPointwiseCompatibility.2]
  exact ⟨g, by simpa [funext_iff, forall_and, renameDigits] using hg⟩


variable [AddCommGroup Γ]

theorem shift {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z) (κ : Δ → Γ) :
    IsLocallyUniform (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.shearTransform hE fun z => Equiv.addRight (κ z)

structure GridBoundaryIndex (A D : DigitSampleSpace → Γ) (Z : DigitSampleSpace → Δ) : Prop where
  uniform_left_boundary : IsLocallyUniform A
  uniform_right_boundary : IsLocallyUniform D
  indA : Indep A (commonRefinement D Z)
  indep_boundary_context : Indep D Z


namespace GridBoundaryIndex

variable {A D : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (h : GridBoundaryIndex A D Z)

include h

theorem left (κ : Γ × Δ → Γ) : GridBoundaryIndex (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  have h' := shift h.uniform_left_boundary h.indA κ; ⟨h'.1, h.uniform_right_boundary, h'.2, h.indep_boundary_context⟩

end GridBoundaryIndex

end

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

/-- Pointwise domination of pairings on a closed cone implies domination of the norms of the cone projections. -/
theorem norm_proj_le_of_pairing_le (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, conePairing z u ≤ conePairing z' u) :
    radialNorm (proj 𝒦 z) ≤ radialNorm (proj 𝒦 z') := by
  obtain ⟨hp, h₁, -⟩ := proj_closed_cone_properties h hc z
  obtain ⟨-, -, h₂', -⟩ := proj_closed_cone_properties h hc z'
  nlinarith [e _ hp, h₂' _ hp, radial_norm_nonneg (proj 𝒦 z'),
    (le_abs_self _).trans (abs_cone_pairing_le_mul_norm (proj 𝒦 z') (proj 𝒦 z))]

theorem proj_eq_of_pairing_and_norm (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦)
    (e : ∀ v ∈ 𝒦, conePairing z v ≤ conePairing u v) (e' : radialNorm u ^ 2 ≤ conePairing z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := proj_closed_cone_properties h hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [dist_sq_eq_norm_sq_sub_pairing]
    linarith [e _ hp, h₂ u hu, cone_pairing_comm (proj 𝒦 z) u]
  simp_all

theorem norm_sq_eq_proj_norm_sq_add_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radialNorm z ^ 2 = radialNorm (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing]
  linarith [(proj_closed_cone_properties h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction DigitRenamingGroup X] [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [IsIsometricSMul DigitRenamingGroup X]
  [SMulCommClass DigitRenamingGroup ℝ≥0 X] {Δ : Type}




private def disjointSupportStabilizer (Z : DigitSampleSpace → Δ) (I₀ : Finset RichIndex) : Subgroup DigitRenamingGroup where
  carrier := {g | ∃ J : Finset RichIndex, renameDigits g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩ ⟨J', hSecondRenamingFixesVariable, hSecondLocalRenaming, hSecondSupportDisjoint⟩ =>
    ⟨J ∪ J', show renameDigits g (renameDigits h Z) = Z by simp_all,
      (hFirstLocalRenaming.mono Finset.subset_union_left).mul (hSecondLocalRenaming.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hgd, hSecondSupportDisjoint⟩⟩
  one_mem' := ⟨∅, rfl, Renaming.trivialObject ∅, Finset.disjoint_empty_left _⟩
  inv_mem' := fun {g} ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩ => ⟨J,
    (congrArg (renameDigits g⁻¹) hRenamedVariableEq).symm.trans (congrArg (renameDigits · Z) (inv_mul_cancel g)), hFirstLocalRenaming.renaming_inv, hgd⟩

/-- The projection onto subgroup-fixed points belongs to every closed convex set containing the orbit. -/
private theorem proj_fixed_points_mem_orbit_cone (H : Subgroup DigitRenamingGroup) {C : Set X} (hC : IsNonemptyClosedGeodesicConvex C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ h ∈ H, h • y = y} u ∈ C := by
  set F := {y : X | ∀ h ∈ H, h • y = y}
  set D := {z : X | ∀ h ∈ H, h • z ∈ C}
  have hF : IsNonemptyClosedGeodesicConvex F := (common_fixed_set_is_closed_cone (H : Set DigitRenamingGroup)).1.is_nonempty_closed_geodesic_convex (common_fixed_set_is_closed_cone (H : Set DigitRenamingGroup)).2
  have hD : IsNonemptyClosedGeodesicConvex D := by
    refine ⟨?_, fun x hx y hy t ht h hH => ?_, ⟨u, hu⟩⟩
    · simp [D, Set.ofPred_forall]
      exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [smul_geodesic_interpolate h x y ht]
      exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  rw [← eq_proj_of_dist_le hF (fun h hH => by
    rw [isometry_proj_eq_proj_image (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (proj_mem_closed_geodesic_convex hF u) h hH])
    (by simpa [proj_eq_self_of_mem_closed_convex hD hu] using (lipschitzWith_proj_closed_convex hD).dist_le_mul u (proj F u))]
  simpa using proj_mem_closed_geodesic_convex hD (proj F u) 1 H.one_mem

/-- The projection fixing a local variable lies in a closed convex set containing the orbit under the allowed disjoint renamings. -/
theorem proj_stabilizer_mem_of_orbit_mem {I I₀ : Finset RichIndex} (hd : Disjoint I I₀) {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) {y : X} (hy : IsFixedOffCoordinates I y) {A : Set X} (hA : IsNonemptyClosedGeodesicConvex A)
    (h : ∀ (g : DigitRenamingGroup) (J : Finset RichIndex), renameDigits g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    projFixedOverVariable Z y ∈ A := by
  rw [← proj_disjoint_stabilizer_eq_proj_over hd integerNodeProjectiveConv hy]
  convert proj_fixed_points_mem_orbit_cone (disjointSupportStabilizer Z I₀) hA fun g ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩ => h g J hRenamedVariableEq hFirstLocalRenaming hgd using 2
  exact Set.ext fun z => ⟨fun hz g ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩ => hz g J hRenamedVariableEq hFirstLocalRenaming hgd,
    fun hz g J hRenamedVariableEq hFirstLocalRenaming hgd => hz g ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩⟩

end Hull

variable {I I' : Finset RichIndex}

/-- With disjoint supports, projecting the second term to the variable stabilizer increases the pairing against a filtration fixed by the allowed renamings. -/
theorem pairing_box_le_of_proj_stabilizer (hd : Disjoint I I') {Z' : DigitSampleSpace → Δ} (hZ' : DependsOn Z' (I' : Set RichIndex))
    {x y u : 𝔽} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x) (hy : IsFixedOffCoordinates I' y)
    (hu : ∀ (g : DigitRenamingGroup) (J : Finset RichIndex), renameDigits g Z' = Z' → Renaming g.1 J → Disjoint J I →
      g • u = u) :
    conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ projFixedOverVariable Z' y) u := by
  have hy' := hy.complCoordPartition hd
  have hK := (is_closed_cone_generated_away (W := W) I).1.is_nonempty_closed_geodesic_convex (is_closed_cone_generated_away I).2
  have D {v v'} (a : IsGeneratedAwayFiltration W I v) (b : IsGeneratedAwayFiltration W I v') :=
    (box_dist_assoc_of_away (B := ⟨1, I⟩) hN (by simp_all [DigitBlock.IsFinitelySupportedSubspace]) (by simpa [DigitBlock.IsOffDivisor] using a)
      (by simpa [DigitBlock.IsOffDivisor] using b)).1
  refine (proj_stabilizer_mem_of_orbit_mem (A := {w | IsGeneratedAwayFiltration W I w ∧ conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ w) u}) hd.symm hZ' hy
    ⟨(is_closed_cone_generated_away I).2.inter (isClosed_le continuous_const (continuous_cone_pairing.comp
    ((continuous_cone_box.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))),
    fun w hw w' hw' t ht => ?_, ⟨y, hy', le_rfl⟩⟩ fun g J hg shift_scale_tendsto_atTop hJI =>
    ⟨hy'.g shift_scale_tendsto_atTop hJI.symm, le_of_eq ?_⟩).2
  · have hg := hK.convex w hw.1 w' hw'.1 t ht
    refine ⟨hg, ?_⟩
    have e : x ⊞₂ geodesicInterpolate w w' t = geodesicInterpolate (x ⊞₂ w) (x ⊞₂ w') t := eq_geodesic_interpolate_of_dist_le ht
      (by rw [D hw.1 hg, D hw.1 hw'.1, dist_left_geodesic_interpolate w w' ht])
      (by rw [D hg hw'.1, D hw.1 hw'.1, dist_geodesic_interpolate_right w w' ht])
    have := geodesic_concave_cone_pairing u (x ⊞₂ w) (x ⊞₂ w') t ht
    rw [cone_pairing_comm u (x ⊞₂ w), cone_pairing_comm u (x ⊞₂ w'), cone_pairing_comm u] at this
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left hw'.2 ht.1]
  conv_rhs => rw [← hx g J shift_scale_tendsto_atTop hJI.symm, ← hu g J hg shift_scale_tendsto_atTop hJI, ← smul_box_eq, pairing_smul_eq]

/-- The support projection of a convolution with a disjointly supported element retains the first term and projects the second to its invariant part. -/
theorem proj_supported_box_of_disjoint (hd : Disjoint I I') {x y : 𝔽} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x)
    (hy : IsFixedOffCoordinates I' y) : projFixedOffSupport I (x ⊞₂ y) = x ⊞₂ projGloballyFixed y := by
  obtain ⟨hp, hyp, -⟩ := proj_closed_cone_properties (globally_fixed_is_closed_cone (X := 𝔽)).1 globally_fixed_is_closed_cone.2 y
  have hp' : IsFixedOffCoordinates ∅ (projGloballyFixed y) := fun g _ _ _ => hp g
  have h0 := pairing_eq_zero_of_disjoint_support (Finset.disjoint_empty_right I) hN hx hp'
  refine proj_eq_of_pairing_and_norm (fixed_off_is_closed_cone I).1 (fixed_off_is_closed_cone I).2
    ((fixed_off_is_closed_cone I).1.box _ hx _ fun g J shift_scale_tendsto_atTop _ => hp g) (fun v statusFlagWeight => ?_) ?_
  · simpa [proj_over_constant_eq_global_proj] using pairing_box_le_of_proj_stabilizer (Z' := fun _ : DigitSampleSpace => ()) hd (fun _ _ _ => rfl) hN hx hy
      fun g J _ shift_scale_tendsto_atTop hJI => statusFlagWeight g J shift_scale_tendsto_atTop hJI.symm
  · have := pairing_sum_le_pairing_box (x ⊞₂ projGloballyFixed y) x y
    have := pairing_sum_le_pairing_box x x (projGloballyFixed y)
    have := pairing_sum_le_pairing_box y x (projGloballyFixed y)
    rw [radial_norm_sq_box, h0, cone_pairing_comm (x ⊞₂ projGloballyFixed y) x, cone_pairing_comm (x ⊞₂ projGloballyFixed y) y,
      cone_pairing_comm (x ⊞₂ y)] at *
    rw [cone_pairing_self, h0] at *
    linarith [pairing_eq_zero_of_disjoint_support hd hN hx hy, cone_pairing_comm y x, show conePairing y (projGloballyFixed y) = radialNorm (projGloballyFixed y) ^ 2 from hyp]

end StabilizerProjection

open StabilizerProjection

/-- Error in approximate domination and error in shear invariance combine at twice their sum when transferring the bound between families. -/
private theorem approx_shift_transfer [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (DigitSampleSpace → Γ) → 𝔽} (hx : Eqv x) (hy : IsEquivariantReplicationFamily y) (hxy : IsApproxDigitLe a x y) {Z : DigitSampleSpace → Δ} {f : Δ → Γ}
    {z : 𝔽} (hz : IsFixedOverVariable Z z) (hyz : HasApproxShiftInvariance b y Z f z) : HasApproxShiftInvariance (2 * a + 2 * b) x Z f z := by
  intro E u i
  obtain ⟨D, hD, ind⟩ := exists_uniform_indep_of_local Γ (Loc.commonRefinement u.1 i.2.1)
  have d : GridBoundaryIndex E D Z := ⟨u, hD, (ind.box_assoc_on_compatible_points i).2, indep_right_snd_of_joint ind⟩
  have prod {A B} (g : GridBoundaryIndex A B Z) {v w} :=
    box_dist_assoc_of_indep (y := v) (y' := w) (g.indA.box_assoc_on_compatible_points g.indep_boundary_context).2
      (hy.replication_bound B g.uniform_right_boundary) (hy.eqv.idempotent_fixes_image g.uniform_right_boundary)
  have q {A : _ → Γ} := hz.mono (determined_by_pair_right A Z)
  have v {A} h := (hx.idempotent_fixes_image h).mono (determined_by_pair_left A Z)
  have assoc {A B} (g : GridBoundaryIndex A B Z) : y B ⊞₂ z ⊞₂ x A = x A ⊞₂ y B ⊞₂ z := by
    have p := v g.uniform_left_boundary
    rw [← (prod g q p).2, cone_box_comm z, (prod g p q).2, cone_box_comm (y B)]
  have step {A B} (g : GridBoundaryIndex A B Z) :=
    (congrArg₂ dist (assoc (g.left Prod.fst)) (assoc g)).trans_le $
      le_trans (dist_box_le_sum_dist ..) $ add_le_add (hxy _ _ (locally_uniform_pair_iff.2 ⟨g.1, g.2, indep_right_fst_of_joint g.3⟩)) (dist_self z).le
  -- Both shears use the same auxiliary uniform boundary.
  have m := d.left (- ·.1)
  have l := step m
  have r := step ⟨m.1, (shift m.2 m.4 f).1, m.3.mono (determined_by_refl _) fun _ _ e => by simp_all, (shift m.2 m.4 f).2⟩
  simp [add_assoc] at l r
  have e w := le_trans (dist_box_le_sum_dist _ w _ w) $
    add_le_add (hyz D d.uniform_right_boundary d.indep_boundary_context) (dist_self w).le
  have w := (hx.idempotent_fixes_image (shift u i f).1).mono
    (Z' := commonRefinement E Z) (by grind [IsDeterminedBy])
  have C := (fixed_over_variable_is_closed_cone (X := 𝔽) (commonRefinement E Z)).1.box
  simp_rw [cone_box_comm _ z]
  rw [← (prod d (C _ q _ w) (C _ q _ (v u))).1,
    (prod d q w).2, (prod d q (v u)).2]
  refine le_trans (dist_triangle_right ..) $ le_trans
    (add_le_add (le_trans (dist_triangle4_left ..) $ add_le_add r $ add_le_add (e _) (e _)) l) ?_
  linarith

/-- Under disjoint supports, the squared joint projection splitting error is bounded by the first projection distance times twice the second invariant norm. -/
theorem dist_proj_joint_box_le_of_disjoint {I I' : Finset RichIndex} (hd : Disjoint I I') {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (hZ' : DependsOn Z' (I' : Set RichIndex)) {x y : W.M.F}
    (hx : IsFixedOffCoordinates I x) (hy : IsFixedOffCoordinates I' y) (hN : IsNonpositiveOnFixedPoints x) (hN₀ : IsNonpositiveOnFixedPoints (projFixedOverVariable Z x)) :
    dist (projFixedOverVariable (commonRefinement Z Z') (x ⊞₂ y)) (projFixedOverVariable Z x ⊞₂ projFixedOverVariable Z' y) ^ 2 ≤
      2 * dist x (projFixedOverVariable Z x) * radialNorm (projGloballyFixed (projFixedOverVariable Z' y)) := by
  let a := projFixedOverVariable Z x
  let b := projFixedOverVariable Z' y
  let p := projFixedOverVariable (commonRefinement Z Z') (x ⊞₂ b)
  rcases fixed_over_variable_is_closed_cone (X := 𝔽) Z with ⟨c, d⟩
  rcases fixed_over_variable_is_closed_cone (X := 𝔽) (commonRefinement Z Z') with ⟨C, D⟩
  rcases proj_closed_cone_properties c d x with ⟨fa, pa, -⟩
  rcases (fixed_over_variable_is_closed_cone Z').elim proj_closed_cone_properties y with ⟨fb, pb, -⟩
  have ha := proj_over_variable_fixed_off_support integerNodeProjectiveConv x
  have hb := proj_over_variable_fixed_off_support hZ' y
  have hu := C.box _ (IsFixedOverVariable.mono fa $ determined_by_pair_left Z Z') _
    (IsFixedOverVariable.mono fb $ determined_by_pair_right Z Z')
  have hA := norm_proj_le_of_pairing_le C D fun v hv ↦
    pairing_box_le_of_proj_stabilizer hd hZ' hN hx hy
      fun g _ e r j ↦ hv g $ congrArg₂ commonRefinement (Renaming.rename_eq_of_disjoint_support r j integerNodeProjectiveConv) e
  have h := (lipschitzWith_proj_closed_convex $
    (fixed_off_is_closed_cone I).elim IsBoxCone.is_nonempty_closed_geodesic_convex).dist_le_mul (x ⊞₂ b) p
  simp [← projFixedOffSupport.eq_1] at h
  erw [proj_supported_box_of_disjoint hd hN hx hb,
    proj_fixed_off_eq_proj_over_of_disjoint hd integerNodeProjectiveConv hZ' (proj_closed_cone_properties C D _).1] at h
  have f := c.is_nonempty_closed_geodesic_convex d
  have := le_trans (dist_proj_le_dist_of_mem f x $ proj_mem_closed_geodesic_convex f p) $
    le_trans (dist_triangle ..) $ add_le_add_right h _
  rw [dist_left_box_eq_radial_norm] at this
  have r := norm_sq_eq_proj_norm_sq_add_dist_sq C D (x ⊞₂ b)
  have s := (proj_closed_cone_properties C D (x ⊞₂ y)).2.2.2.2 _ hu
  simp [radial_norm_sq_box, ← projFixedOverVariable.eq_1, dist_comm] at *
  -- The square of the distance difference controls the cross term.
  nlinarith [show 0 ≤ dist x a from dist_nonneg, dist_sq_eq_norm_sq_sub_pairing x a, OrthogonalFiltrationGeometry.pairing_box_translate_expand x y a b, sq_nonneg (dist x a - dist (x ⊞₂ b) p), pow_le_pow_left₀ (radial_norm_nonneg _) hA 2, pairing_eq_zero_of_disjoint_support hd hN₀ ha hb, pairing_eq_zero_of_disjoint_support hd hN₀ ha hy, cone_pairing_comm y a]

/-- The squared error in splitting a joint projection of a convolution is bounded by the first projection error times the second invariant norm factor. -/
theorem dist_proj_joint_box_le_of_indep {Z₁ : DigitSampleSpace → Γ'} {Z₂ : DigitSampleSpace → Δ'} (h : Indep Z₁ Z₂) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : IsDeterminedBy Z Z₁) (hZ' : IsDeterminedBy Z' Z₂) {x y : W.M.F} (hx : IsFixedOverVariable Z₁ x) (hy : IsFixedOverVariable Z₂ y) (hN : IsNonpositiveOnFixedPoints x)
    (hN₀ : IsNonpositiveOnFixedPoints (projFixedOverVariable Z x)) : dist (projFixedOverVariable (commonRefinement Z Z') (x ⊞₂ y)) (projFixedOverVariable Z x ⊞₂ projFixedOverVariable Z' y) ^ 2 ≤ 2 * dist x
    (projFixedOverVariable Z x) * radialNorm (projGloballyFixed (projFixedOverVariable Z' y)) := by
  rcases exists_disjoint_support_realization h with ⟨g, _, _, d, i, j⟩
  rw [← dist_smul g, ← dist_smul g x, ← (global_proj_invariant_under_smul g _).1]
  simp [smul_box_eq, smul_proj_over_variable]
  exact dist_proj_joint_box_le_of_disjoint d
    (fun _ _ e ↦ integerNodeProjectiveConv _ _ (i e))
    (fun _ _ e ↦ hZ' _ _ (j e))
    ((hx.smul g).fixed_off_of_depends_on i) ((hy.smul g).fixed_off_of_depends_on j)
    (hN.g g) (smul_proj_over_variable g Z x ▸ hN₀.g g)

/-- Joint projection retains the full first replication-bounded independent filtration and projects only the second to the indicated factor. -/
theorem proj_joint_box_of_indep {Z₁ : DigitSampleSpace → Γ} {Z₃ : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ'} (h : Indep Z₁ Z₃)
    (integerNodeProjectiveConv : IsDeterminedBy Z Z₃) {x₁ u : W.M.F}
    (n₁ : IsNonpositiveOnFixedPoints x₁) (f₁ : IsFixedOverVariable Z₁ x₁) (hu : IsFixedOverVariable Z₃ u) : projFixedOverVariable (commonRefinement Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ projFixedOverVariable Z u := by
  simpa [projFixedOverVariable, (proj_eq_self_of_mem_closed_convex
    ((fixed_over_variable_is_closed_cone _).elim IsBoxCone.is_nonempty_closed_geodesic_convex) f₁), n₁] using dist_proj_joint_box_le_of_indep h
    (determined_by_refl _) integerNodeProjectiveConv f₁ hu n₁

/-- A replication-bounded component fixed by an independent variable disappears after projecting the convolution to a factor of the other variable. -/
theorem proj_box_eq_proj_right_of_indep {Z₂ : DigitSampleSpace → Δ} {Z₃ : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ'} (h : Indep Z₂ Z₃) (integerNodeProjectiveConv : IsDeterminedBy Z Z₃)
    {x₂ u : W.M.F} (n₂ : IsNonpositiveOnFixedPoints x₂) (f₂ : IsFixedOverVariable Z₂ x₂) (hu : IsFixedOverVariable Z₃ u) : projFixedOverVariable Z (x₂ ⊞₂ u) = projFixedOverVariable Z u := by
  refine (fixed_over_variable_is_closed_cone Z).elim proj_eq_of_pairing_eq_on_cone fun v hv ↦ ?_
  simpa using (box_product_identities_of_indep h n₂ (fun _ _ ↦ by simp) (by simpa) f₂ (fun g _ ↦ digit_smul_zero g) hu
    (IsFixedOverVariable.mono hv integerNodeProjectiveConv)).2.1

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem app_le_app_iff_of_order_reflecting {x y : (DigitSampleSpace → Γ) → W.M.F} : Le x y ↔ IsApproxDigitLe 0 x y := by simp [Le, IsApproxDigitLe]

omit [W.IsDense] in
theorem approx_le_iff_pointwise_shift {δ : ℝ} {x y : (DigitSampleSpace → Γ) → W.M.F} : IsApproxDigitLe δ x y ↔ ∀ E', IsLocallyUniform E' → HasApproxShiftInvariance δ x E'
    id (y E') := by
  simp [IsApproxDigitLe, HasApproxShiftInvariance, locally_uniform_pair_iff]
  grind


omit [W.IsDense] in
theorem Le.smul {x y : (DigitSampleSpace → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E F i
  simp [← smul_box_distrib, h E F i]

omit [W.IsDense] in
theorem partitionFiltration_le_self : Le (kernelPartitionFiltration W : (DigitSampleSpace → Γ) → W.M.F) (kernelPartitionFiltration W) := by
  simp [Le, locally_uniform_pair_iff]
  intro E F u _ j
  erw [← (partition_joint_eq_box_of_indep (shift u j id).2).1, ← (partition_joint_eq_box_of_indep j).1]
  apply partitionFiltration_eq_of_mutual_factor
  all_goals grind [IsDeterminedBy]

omit [W.IsDense] in
theorem partitionFiltration_is_equivariant_family : IsEquivariantReplicationFamily (kernelPartitionFiltration W : (DigitSampleSpace → Γ) → W.M.F) :=
  ⟨partitionFiltration_equivariant, fun _ h ↦ partitionFiltration_replication_bound h.1⟩

theorem Le.closed_under_nsmul {x y : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform (commonRefinement E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  rcases locally_uniform_pair_iff.1 hE with ⟨u, v, i⟩
  induction m
  · simp
  next m ih =>
    rcases shift u i (m • ·) with ⟨a, b⟩
    simpa [succ_nsmul, add_assoc, ih] using h _ _ (locally_uniform_pair_iff.2 ⟨a, v, b⟩)

theorem HasApproxShiftInvariance.box {δ : ℝ} {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) {Z : DigitSampleSpace → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : IsFixedOverVariable Z y) (hy' : IsFixedOverVariable Z y') (h : HasApproxShiftInvariance δ x Z f y) : HasApproxShiftInvariance δ x Z f (y ⊞₂ y') := by
  intro E u i
  have k {A} v j :=
    (box_dist_assoc_of_indep j (hx.replication_bound A v) (hx.eqv.idempotent_fixes_image v) hy hy').2
  rw [(shift u i f).elim k, k u i]
  apply le_trans (dist_box_le_sum_dist ..)
  aesop

/-- A self-dominated equivariant replication-bounded family pairs nonnegatively with invariant filtrations on uniform inputs. -/
theorem pairing_invariant_nonneg_of_self_le {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hf : Le x x) {E : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform E) {u : W.M.F} (hu : IsFixedOverFiniteDigits u) : 0 ≤ conePairing (x E) u := by
  rcases hu with ⟨I, v⟩
  have v := v.mono (determined_by_pair_right E _)
  rcases exists_uniform_indep_of_local Γ (hE.1.commonRefinement $ DigitProbabilityLemmas.local_restrict_digit_coordinates I) with ⟨D, d, i⟩
  rcases i.shearTransform d (Equiv.addLeft ·.1) with ⟨s, j⟩
  rcases hx with ⟨eqv, rep⟩
  have n := rep D d
  have a := eqv.idempotent_fixes_image d
  have p := (box_product_identities_of_indep i n (fun _ _ ↦ by simp) (by simpa) a (fun g _ ↦ digit_smul_zero g)
    ((eqv.idempotent_fixes_image hE).mono $ determined_by_pair_left _ _) v).2.1
  simp at p
  have t := pairing_sum_le_pairing_box u (x (E + D)) (x D)
  simp_rw [cone_pairing_comm u] at t
  erw [pairing_eq_zero_of_indep j (rep _ s) (eqv.idempotent_fixes_image s) v,
    pairing_eq_zero_of_indep i n a v, hf E D (locally_uniform_pair_iff.2 ⟨hE, d, (indep_right_fst_of_joint i).symm⟩),
    cone_box_comm, p, zero_add] at t
  simp_all

/-- Exact domination by a scaled partition filtration gives shear invariance in the presence of that scaled context partition. -/
theorem box_shift_eq_of_le_scaled_partition {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • kernelPartitionFiltration W E)
    {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • kernelPartitionFiltration W Z = x E ⊞₂ ϱ • kernelPartitionFiltration W Z := by
  simpa using approx_shift_transfer (b := 0) (f := κ) hx ⟨fun g E u ↦ by rw [smul_comm, partitionFiltration_equivariant g E u],
    fun _ u ↦ (partitionFiltration_replication_bound u.1).smul ϱ⟩ (app_le_app_iff_of_order_reflecting.1 h)
    ((fixed_over_variable_is_closed_cone _).1.smul ϱ _ $ partitionFiltration_fixed_by_stabilizer hi.2.1)
    (fun E u i ↦ by
      simp [← smul_box_distrib, ← (partition_joint_eq_box_of_indep (shift u i κ).2).1,
        ← (partition_joint_eq_box_of_indep i).1]
      congr 1
      apply partitionFiltration_eq_of_mutual_factor
      all_goals grind [IsDeterminedBy]) E hE hi

/-- This captures transport of exact shear invariance through an equivariant comparison. -/
theorem transfer_shift_invariance {x y : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsEquivariantReplicationFamily y) (h : Le x y) {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : IsFixedOverVariable Z z) (h' : HasApproxShiftInvariance 0 y Z f z) : HasApproxShiftInvariance 0 x Z f z := by
  simpa using approx_shift_transfer hx hy (app_le_app_iff_of_order_reflecting.1 h) hz h'

theorem Le.trans {x y z : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsEquivariantReplicationFamily y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  simp [app_le_app_iff_of_order_reflecting, approx_le_iff_pointwise_shift] at h' ⊢
  intro E u
  exact transfer_shift_invariance hx hy h u.1 (hz.idempotent_fixes_image u) (h' E u)

/-- Approximate shift domination by a scaled partition realization bounds the distance between uniform inputs in terms of their difference entropy. -/
theorem dist_bound_of_difference_entropy {δ : ℝ} {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : IsApproxDigitLe δ x fun E => ϱ • kernelPartitionFiltration W E)
    {E₁ E₂ : DigitSampleSpace → Γ} (h₁ : IsLocallyUniform E₁) (h₂ : IsLocallyUniform E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have p := h₁.1.commonRefinement h₂.1
  rcases exists_uniform_indep_of_local Γ p with ⟨A, u, i⟩
  let T E := ϱ • kernelPartitionFiltration W (E - A)
  have step {E} v (j : Indep A E) :=
    h _ _ $ locally_uniform_pair_iff.2 ⟨u, (j.symm.shearTransform v Equiv.subRight).imp_right Indep.symm⟩
  have a := step h₁ $ indep_right_fst_of_joint i
  have b := step h₂ $ indep_right_snd_of_joint i
  simp at a b
  rcases i.shearTransform u (Equiv.subLeft ·.1) with ⟨⟨s, -⟩, j⟩
  have t := (i.shearTransform u (Equiv.subLeft ·.2)).1.1
  have l := p.comp $ Function.uncurry HSub.hSub
  -- Each translated input is determined by the other and their difference.
  have c v : dist (v ⊞₂ T E₂) (v ⊞₂ T E₁) ≤ ϱ * (2 * √(H (E₁ - E₂))) := by
    apply le_trans (dist_box_le_sum_dist ..)
    erw [dist_self, zero_add, dist_smul_eq_mul_dist, two_mul]
    gcongr
    apply le_trans (dist_partition_le_joint_entropy t s)
    gcongr
    all_goals
      refine sub_le_iff_le_add'.2 $ le_trans
        (entropy_le_of_fiber_imp (Loc.commonRefinement ?_ l) ?_) (entropy_pair_le_add ?_ l)
      all_goals first | assumption | simp [IsDeterminedBy]
                                     grind
  rw [← (box_dist_assoc_of_indep j ((partitionFiltration_replication_bound s).smul ϱ)
    ((fixed_over_variable_is_closed_cone _).1.smul _ _ $ partitionFiltration_fixed_by_stabilizer s)
    ((hx.idempotent_fixes_image h₁).mono $ determined_by_pair_left _ _)
    ((hx.idempotent_fixes_image h₂).mono $ determined_by_pair_right _ _)).1]
  simp_rw [cone_box_comm _ (x _)]
  refine le_trans (dist_triangle_right ..) $ le_trans (add_le_add a
    (le_trans (dist_triangle4_left ..) $ add_le_add b $ add_le_add (c _) (c _))) ?_
  linarith!

/-- Shift invariance with tolerance gives a lower pairing bound equal to squared norm minus tolerance times norm. -/
theorem norm_sq_sub_error_le_pairing {δ : ℝ} {q : (DigitSampleSpace → Γ) → W.M.F} (hq : IsEquivariantReplicationFamily q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • kernelPartitionFiltration W E) {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) {f : Δ → Γ} (hf : IsLocallyUniform (f ∘ Z))
    {y : W.M.F} (hy : IsFixedOverVariable Z y) (h' : HasApproxShiftInvariance δ q Z f y) : radialNorm (q (f ∘ Z)) ^ 2 - δ * radialNorm
    (q (f ∘ Z)) ≤ conePairing (q (f ∘ Z)) y := by
  rcases exists_uniform_indep_of_local Γ integerNodeProjectiveConv with ⟨E, u, i⟩
  rcases u.exists_lift_of_slice_tuple_mem_up i with ⟨B, b, j⟩
  rcases shift u i f with ⟨s, k⟩
  rcases hq with ⟨eqv, rep⟩
  have d := determined_by_of_comp f Z
  have v := (eqv.idempotent_fixes_image hf).mono d
  have a := eqv.idempotent_fixes_image u
  have n := rep E u
  have e := le_trans (cone_pairing_sub_le_norm_mul_dist (q (E + f ∘ Z)) ..) $
    mul_le_mul_of_nonneg_left (h' E u i) (radial_norm_nonneg _)
  erw [ConeCalculus.pairing_left_box, pairing_eq_zero_of_indep k (rep _ s) (eqv.idempotent_fixes_image s) hy] at e
  have e' := ray_equiv_of_common_shift_eq $ h _ _ $ locally_uniform_pair_iff.2 ⟨hf, u, (i.mono (determined_by_refl _) d).symm⟩
  simp [add_comm (f _), ← b.top] at e'
  open DigitBlock in
  have := (pairing_le_of_ray_equiv B.opposite_pairs (compatible_of_generated_away_block $ v.complCoordPartition j)
    (B.opposite_pairs.is_split_along_box (compatible_of_block_supported $ a.on b.ge)
      (compatible_of_generated_away_block $ hy.complCoordPartition j)) e' (.reductionChain_refl ..)).1
  have p := (box_product_identities_of_indep i n (fun _ _ ↦ by simp) (by simpa) a (fun g _ ↦ digit_smul_zero g) hy v).2.1
  erw [e'.slopeMeasure.2.1] at e
  simp [cone_pairing_comm] at *
  linarith!

end Shukta.DigitFiltrations
end
end
end
end

section
section
@[expose] public section

open scoped NNReal

noncomputable section

namespace Shukta.DigitFiltrations
namespace DigitIntervalProjection

open MetricCone CompleteCAT0Space DigitProbabilityLemmas

local notation "FlatLocus" => _root_.Shukta.MetricCone.FlatLocus

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' m m' u x y : X}

theorem pairing_box_opposite_eq_sub (h : n ⊞₂ n' = 0) (hu : FlatLocus n n' u) (hx : FlatLocus n n' x) (θ : ℝ≥0) :
    conePairing (u ⊞₂ θ • n') x = conePairing u x - θ * conePairing n x := by
  have hx' : conePairing x n + conePairing x n' = 0 := hx
  rw [cone_pairing_comm, FlatLocus.pairing_sum_le_pairing_box (by rw [cone_box_comm]; exact smul_box_eq_zero_of_box_eq_zero h θ) (hu.symm.flat_locus_smul_directions θ) (hx.symm.flat_locus_smul_directions θ), cone_pairing_smul_right,
    cone_pairing_comm x u, cone_pairing_comm n x]
  linear_combination (θ : ℝ) * hx'

/-- Compatible opposite pairs can be convolved separately with two inputs or combined before convolving with their convolution. -/
theorem box_interchange_of_compatible_opposites (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : FlatLocus n n' x) (hy : FlatLocus n n' y)
    (hx' : FlatLocus m m' x) (hy' : FlatLocus m m' y) (hn : FlatLocus m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← FlatLocus.box_assoc_on_compatible_points h' (FlatLocus.box h' hx' hy') hn, cone_box_comm x y, FlatLocus.box_assoc_on_compatible_points h hy hx, cone_box_comm y,
    FlatLocus.box_assoc_on_compatible_points h' (FlatLocus.box h' hx' hn) hy']

end Cone

variable {I J : Finset RichIndex}

theorem determined_by_restrict_of_depends_on (h : I ⊆ J) : IsDeterminedBy (restrictDigitCoordinates I) (restrictDigitCoordinates J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem coord_union_factors_through_joint (I J : Finset RichIndex) : IsDeterminedBy (restrictDigitCoordinates (I ∪ J)) (commonRefinement (restrictDigitCoordinates I) (restrictDigitCoordinates J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem factors_through_coordinate_partition {Γ : Type} {Z : DigitSampleSpace → Γ} (h : DependsOn Z (I : Set RichIndex)) :
    IsDeterminedBy Z (restrictDigitCoordinates I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

private theorem complement_input_supported (I : Finset RichIndex) : (IndexedPartitionFiltration.negUnitStepFiltration (⊤ : ConstraintTerm RichIndex) I).IsSupportedFiltration I := by
  classical exact IndexedPartitionFiltration.isSupported_negUnitStep le_top

theorem digit_complement_supported (I : Finset RichIndex) : IsFixedOffCoordinates I (digitSupportComplement W I) := realization_supported_of_input_support (complement_input_supported I)

theorem digit_complement_replication_bound (I : Finset RichIndex) : IsNonpositiveOnFixedPoints (digitSupportComplement W I) := admissible_realization_replication_bound ⟨I, complement_input_supported I⟩

theorem smul_digit_complement_eq_of_renaming {g : DigitRenamingGroup} (hg : Renaming g.1 I) : g • digitSupportComplement W I = digitSupportComplement W I := by
  classical
  rw [digitSupportComplement, smul_realization_eq_realization_move g ⟨I, complement_input_supported I⟩]
  congr 1; funext t; simp only [IndexedPartitionFiltration.move, IndexedPartitionFiltration.negUnitStepFiltration]; split_ifs
  exacts [by ext a b; unfold ConstraintTerm.move; simp, by rw [top_inf_eq]; exact hg.renaming_fixes_coord_and_compl.2,
    by ext; simp only [Setoid.top_def]; trivial]

theorem supported_of_fixed_by_local_variable {x : W.M.F} (hx : IsFixedOverVariable (restrictDigitCoordinates I) x) : IsFixedOffCoordinates I x :=
  hx.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates I)

variable [W.IsDense] {u x : W.M.F}

theorem compatible_support_pair_of_supported (h : IsFixedOffCoordinates I x) : FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus (partition_and_support_complement_opposite I)).mp (IsFixedOffCoordinates.pairwise_split h)

theorem compatible_support_pair_of_disjoint (h : IsFixedOffCoordinates J x) (hd : Disjoint I J) : FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus (partition_and_support_complement_opposite I)).mp fun a => away_subspace_compatible_support_pair (h.complCoordPartition hd a)

private theorem pairing_box_complement_le_union (hd : Disjoint I J) {u x : W.M.F} (hu : IsFixedOffCoordinates I u)
    (hx : IsFixedOffCoordinates I x) (θ : ℝ≥0) :
    conePairing (box u (θ • digitSupportComplement W I)) x ≤ conePairing (box u (θ • digitSupportComplement W (I ∪ J))) x := by
  have h₁ := pairing_sum_le_pairing_box x u (θ • digitSupportComplement W (I ∪ J))
  rw [complement_union_eq_box_of_disjoint hd, cone_pairing_smul_right] at h₁
  rw [complement_union_eq_box_of_disjoint hd, pairing_box_opposite_eq_sub (partition_and_support_complement_opposite I) (compatible_support_pair_of_supported hu) (compatible_support_pair_of_supported hx) θ, cone_pairing_comm (box _ _), cone_pairing_comm u, cone_pairing_comm (kernelPartitionFiltration W (restrictDigitCoordinates I))]
  nlinarith [mul_le_mul_of_nonneg_left (pairing_sum_le_pairing_box x (digitSupportComplement W I) (digitSupportComplement W J)) θ.coe_nonneg, show conePairing x _ + conePairing x _ = 0 from compatible_support_pair_of_supported hx,
    pairing_eq_zero_of_disjoint_support hd.symm (digit_complement_replication_bound J) (digit_complement_supported J) hx, cone_pairing_comm x (digitSupportComplement W J)]

private theorem pairing_box_union_complement_le (hd : Disjoint I J) {u x : W.M.F} (hu : IsFixedOffCoordinates I u)
    (hx : IsFixedOverVariable (restrictDigitCoordinates (I ∪ J)) x) (θ : ℝ≥0) :
    conePairing (box u (θ • digitSupportComplement W (I ∪ J))) x ≤ conePairing (box u (θ • digitSupportComplement W I)) x := by
  have h₁ := pairing_sum_le_pairing_box x u (θ • digitSupportComplement W I)
  have h₂ := pairing_sum_le_pairing_box x (kernelPartitionFiltration W (restrictDigitCoordinates J)) (digitSupportComplement W (I ∪ J))
  rw [← complement_eq_partition_box_union hd] at h₂
  rw [cone_pairing_smul_right] at h₁
  rw [pairing_box_opposite_eq_sub (partition_and_support_complement_opposite (I ∪ J)) (compatible_support_pair_of_supported (hu.mono Finset.subset_union_left))
    (compatible_support_pair_of_supported (supported_of_fixed_by_local_variable hx)) θ, cone_pairing_comm (box _ _), cone_pairing_comm u, cone_pairing_comm (kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)))]
  nlinarith [mul_le_mul_of_nonneg_left h₂ θ.coe_nonneg, show conePairing x _ + conePairing x _ = 0 from compatible_support_pair_of_supported (supported_of_fixed_by_local_variable hx),
    mul_nonneg θ.coe_nonneg ((cone_pairing_comm x _).trans_ge (pairing_invariant_nonneg_of_self_le partitionFiltration_is_equivariant_family partitionFiltration_le_self
      (locally_uniform_restrict_digits J) (hx.fixed_over_finite_digits_of_local (local_restrict_digit_coordinates _))))]

/-- The projected convolution of a supported input with an enlarged complement agrees with the projection computed on its original support. -/
theorem proj_box_complement_eq_of_subset (h : I ⊆ J) (hu : IsFixedOffCoordinates I u) (θ : ℝ≥0) :
    projFixedOverVariable (restrictDigitCoordinates J) (u ⊞₂ θ • digitSupportComplement W J) = projFixedOverVariable (restrictDigitCoordinates I) (u ⊞₂ θ • digitSupportComplement W I) := by
  obtain ⟨J, hd, rfl⟩ : ∃ J', Disjoint I J' ∧ J = I ∪ J' := ⟨_, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  obtain ⟨c₁, k₁⟩ := fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I)
  obtain ⟨c, k⟩ := fixed_off_is_closed_cone (X := W.M.F) I
  have t1 := pairing_box_complement_le_union hd hu (proj_over_variable_fixed_off_support (depends_on_restrict_digit_coordinates I) (u ⊞₂ θ • digitSupportComplement W I)) θ
  obtain ⟨hp, e, l, -⟩ := (fixed_over_variable_is_closed_cone (restrictDigitCoordinates (I ∪ J))).elim proj_closed_cone_properties (u ⊞₂ θ • digitSupportComplement W (I ∪ J))
  obtain ⟨hp₁, e₁, l₁, -⟩ := proj_closed_cone_properties c₁ k₁ (u ⊞₂ θ • digitSupportComplement W I)
  have s1 := pairing_box_union_complement_le hd hu hp θ
  have hq := proj_fixed_off_eq_proj_over_of_disjoint hd (depends_on_restrict_digit_coordinates I) (depends_on_restrict_digit_coordinates J)
    (IsFixedOverVariable.mono hp (coord_union_factors_through_joint I J))
  have t2 := l _ (IsFixedOverVariable.mono hp₁ (determined_by_restrict_of_depends_on Finset.subset_union_left))
  unfold projFixedOverVariable projFixedOffSupport at *
  set p := proj {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates (I ∪ J)) y} (u ⊞₂ θ • digitSupportComplement W (I ∪ J))
  set p₁ := proj {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates I) y} (u ⊞₂ θ • digitSupportComplement W I)
  have s := (proj_closed_cone_properties c k p).2.2.1 _ (c.box _ hu _ (c.smul θ _ (digit_complement_supported I)))
  have hsq := StabilizerProjection.norm_sq_eq_proj_norm_sq_add_dist_sq c k p
  rw [hq] at s hsq
  set q := proj {y : W.M.F | IsFixedOverVariable (restrictDigitCoordinates I) y} p
  have hqp : radialNorm q ≤ radialNorm p := by nlinarith [sq_nonneg (dist p q), radial_norm_nonneg q, radial_norm_nonneg p]
  have hpp : radialNorm p ≤ radialNorm p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (radial_norm_nonneg p₁), radial_norm_nonneg p, radial_norm_nonneg p₁, cone_pairing_comm p (u ⊞₂ θ • digitSupportComplement W I),
      cone_pairing_comm q (u ⊞₂ θ • digitSupportComplement W I), l₁ q (proj_closed_cone_properties c₁ k₁ p).1, (le_abs_self _).trans (abs_cone_pairing_le_mul_norm p₁ q)]
  exact dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing p p₁, mul_le_mul hpp hpp (radial_norm_nonneg p) (radial_norm_nonneg p₁), dist_nonneg (x := p) (y := p₁)])

end DigitIntervalProjection

section
open Filter Topology MeasureTheory
open scoped BigOperators
open MetricCone CompleteCAT0Space DigitIntervalProjection DigitProbabilityLemmas

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ Δ Θ : Type}

open Classical in
def restrictToDigitInterval (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : IsFixedOverFiniteDigits u then projFixedOverVariable (restrictDigitCoordinates h.choose) (u ⊞₂ θ • digitSupportComplement W h.choose) else u

open Classical in
/-- This projects a reference filtration convolved with a scaled shifted partition onto the input stabilizer, using a jointly uniform auxiliary input when available. -/
def shiftedProjection [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (DigitSampleSpace → Γ) → W.M.F) (E : DigitSampleSpace → Γ) : W.M.F :=
  if h : ∃ E' : DigitSampleSpace → Γ, IsLocallyUniform (commonRefinement E E') then
    projFixedOverVariable E (y h.choose ⊞₂ l • kernelPartitionFiltration W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem fixed_iff_of_ker_eq {Γ' Δ' : Type} {Z : DigitSampleSpace → Γ'} {Z' : DigitSampleSpace → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : IsFixedOverVariable Z y ↔ IsFixedOverVariable Z' y :=
  ⟨(·.mono fun _ _ e => h.ge e), (·.mono fun _ _ e => h.le e)⟩

private theorem proj_stabilizer_eq_of_ker_eq {Γ' Δ' : Type} {Z : DigitSampleSpace → Γ'} {Z' : DigitSampleSpace → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : projFixedOverVariable Z v = projFixedOverVariable Z' v :=
  congrArg (CompleteCAT0Space.proj · v) (Set.ext fun _ => fixed_iff_of_ker_eq h)

private theorem norm_smul_variable_action (g : DigitRenamingGroup) (x : W.M.F) : radialNorm (g • x) = radialNorm x := by
  simpa [radialNorm, digit_smul_zero] using _root_.dist_smul g x 0

private theorem box_fixed_by_union_coordinates {I J : Finset RichIndex} {x y : W.M.F} (hx : IsFixedOverVariable (restrictDigitCoordinates I) x)
    (hy : IsFixedOverVariable (restrictDigitCoordinates J) y) : IsFixedOverVariable (restrictDigitCoordinates (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [smul_box_eq, hx.mono (determined_by_restrict_of_depends_on Finset.subset_union_left) g hg,
    hy.mono (determined_by_restrict_of_depends_on Finset.subset_union_right) g hg]

private theorem isClosedConvex_subgroup_fixedPoints {Γ' : Type} (Z : DigitSampleSpace → Γ') : IsNonemptyClosedGeodesicConvex {y : W.M.F | IsFixedOverVariable Z y} :=
  (fixed_over_variable_is_closed_cone Z).elim IsBoxCone.is_nonempty_closed_geodesic_convex

private theorem fixed_by_variable_smul {Z : DigitSampleSpace → Δ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem exists_common_filtration_splitting [Fintype Γ] {T₁ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : IsLocallyUniform T₁)
    (h : Indep T₁ Z) : ∃ (g : DigitRenamingGroup) (I J : Finset RichIndex), Disjoint I J ∧
      kernelPartitionFiltration W T₁ = g • kernelPartitionFiltration W (restrictDigitCoordinates I) ∧ (∀ u : W.M.F, IsFixedOverVariable T₁ (g • u) → IsFixedOverVariable (restrictDigitCoordinates I) u) ∧
      ∀ u : W.M.F, IsFixedOverVariable Z (g • u) → IsFixedOverVariable (restrictDigitCoordinates J) u := by
  obtain ⟨B, hB, integerNodeProjectiveConv⟩ := hT.exists_lift_of_slice_tuple_mem_up h
  have hZ' : (DigitBlock.replicatedSupport B.I).IsLocalOffBlock (renameDigits B.g⁻¹ Z) := by
    rw [← move_block_inv_eq_base B]
    exact local_off_moved_block integerNodeProjectiveConv _
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← DigitBlock.Is.top hB, DigitBlock.partition_filtration_eq_box_complement],
    fun u hu => inv_smul_smul B.g u ▸ (hu.smul B.g⁻¹).mono (factors_through_coordinate_partition (depends_on_of_realizes_base_block ?_)),
    fun u hu => inv_smul_smul B.g u ▸ (hu.smul B.g⁻¹).mono (factors_through_coordinate_partition (depends_on_iff_kernel_support.2 ?_))⟩
  · rw [← move_block_inv_eq_base B]
    exact realizes_moved_digit_block hB _
  · show coordPartition (J \ B.I) ≤ _
    rw [agreeOn_sdiff_eq_sup]
    exact sup_le (depends_on_iff_kernel_support.1 shift_scale_tendsto_atTop) hZ'.2

private theorem smul_shifted_projection_expression [Fintype Γ] [AddCommGroup Γ] {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) (g : DigitRenamingGroup) :
    g • projFixedOverVariable E (y E' ⊞₂ l • kernelPartitionFiltration W fun ω => E ω + E' ω) =
      projFixedOverVariable (renameDigits g E) (y (renameDigits g E') ⊞₂ l • kernelPartitionFiltration W fun ω => renameDigits g E ω + renameDigits g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [smul_proj_over_variable, smul_box_eq, hy g E' (locally_uniform_pair_iff.1 h).2.1, smul_comm g l, smul_partitionFiltration g hloc]
  rfl

private theorem joint_mutual_factor_of_fiber_iff {Δ' Γ' Γ'' : Type} {D : DigitSampleSpace → Δ'} {f : DigitSampleSpace → Γ'} {f' : DigitSampleSpace → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    IsDeterminedBy (commonRefinement D f) (commonRefinement D f') ∧ IsDeterminedBy (commonRefinement D f') (commonRefinement D f) := by
  constructor <;> intro ω ω' he <;> simp only [commonRefinement, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem restrict_eq_proj_of_coordinate_support {I : Finset RichIndex} {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I) u) (θ : ℝ≥0) :
    restrictToDigitInterval W θ u = projFixedOverVariable (restrictDigitCoordinates I) (u ⊞₂ θ • digitSupportComplement W I) := by
  have h : IsFixedOverFiniteDigits u := ⟨I, hu⟩
  simpa only [restrictToDigitInterval, h, ↓reduceDIte] using
    (proj_box_complement_eq_of_subset Finset.subset_union_left (supported_of_fixed_by_local_variable h.choose_spec) θ).symm.trans
      (proj_box_complement_eq_of_subset Finset.subset_union_right (supported_of_fixed_by_local_variable hu) θ)

private theorem dist_proj_union_box_le_split_error {I J : Finset RichIndex} (hd : Disjoint I J) {u₁ secondTableWidth : W.M.F} (h₁ : IsFixedOverVariable (restrictDigitCoordinates I) u₁)
    (h₂ : IsFixedOverVariable (restrictDigitCoordinates J) secondTableWidth) (θ : ℝ≥0) (n₁ : IsNonpositiveOnFixedPoints u₁) (n₁' : IsNonpositiveOnFixedPoints (restrictToDigitInterval W θ u₁)) :
    dist (restrictToDigitInterval W θ (u₁ ⊞₂ secondTableWidth)) (restrictToDigitInterval W θ u₁ ⊞₂ restrictToDigitInterval W θ secondTableWidth) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • digitSupportComplement W I) (restrictToDigitInterval W θ u₁) * radialNorm (projGloballyFixed (restrictToDigitInterval W θ secondTableWidth)) := by
  rw [restrict_eq_proj_of_coordinate_support h₁] at n₁' ⊢
  rw [restrict_eq_proj_of_coordinate_support (box_fixed_by_union_coordinates h₁ h₂), restrict_eq_proj_of_coordinate_support h₂]
  replace h₁ := supported_of_fixed_by_local_variable h₁
  replace h₂ := supported_of_fixed_by_local_variable h₂
  have hloc := local_restrict_digit_coordinates I
  have o := fun I : Finset RichIndex => (cone_box_comm _ _).trans (smul_box_eq_zero_of_box_eq_zero (partition_and_support_complement_opposite (W := W) I) θ)
  rw [complement_union_eq_box_of_disjoint hd, smul_box_distrib, box_interchange_of_compatible_opposites (o I) (o J) ((compatible_support_pair_of_supported h₁).symm.flat_locus_smul_directions θ)
    ((compatible_support_pair_of_disjoint h₂ hd).symm.flat_locus_smul_directions θ) ((compatible_support_pair_of_disjoint h₁ hd.symm).symm.flat_locus_smul_directions θ)
    ((compatible_support_pair_of_supported h₂).symm.flat_locus_smul_directions θ) (((compatible_support_pair_of_disjoint (digit_complement_supported I) hd.symm).smul θ).symm.flat_locus_smul_directions θ),
    proj_over_eq_of_mutual_determination (coord_union_factors_through_joint I J)
    fun _ _ h => Prod.ext (determined_by_restrict_of_depends_on Finset.subset_union_left _ _ h) (determined_by_restrict_of_depends_on Finset.subset_union_right _ _ h)]
  exact dist_proj_joint_box_le_of_disjoint hd (depends_on_restrict_digit_coordinates I) (depends_on_restrict_digit_coordinates J)
    ((fixed_off_is_closed_cone I).1.box _ h₁ _ ((fixed_off_is_closed_cone I).1.smul θ _ (digit_complement_supported I)))
    ((fixed_off_is_closed_cone J).1.box _ h₂ _ ((fixed_off_is_closed_cone J).1.smul θ _ (digit_complement_supported J)))
    (replication_bound_box_either_opposite (partition_and_support_complement_opposite I) ⟨partitionFiltration_replication_bound hloc, I, supported_of_fixed_by_local_variable (partitionFiltration_fixed_by_stabilizer hloc)⟩
      ⟨digit_complement_replication_bound I, I, digit_complement_supported I⟩ n₁ (IsFixedOffCoordinates.pairwise_split h₁) θ).2 n₁'

theorem smul_restrictToDigitInterval (g : DigitRenamingGroup) {u : W.M.F} (hu : IsFixedOverFiniteDigits u) (θ : ℝ≥0) :
    g • restrictToDigitInterval W θ u = restrictToDigitInterval W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := tight_of_eventual_support_bound (local_restrict_digit_coordinates I₀) g
  have hFirstLocalRenaming := hg.mono (Finset.subset_union_right (s₁ := I₀))
  have hEnlargedSupportFixed := h₀.mono (determined_by_restrict_of_depends_on (Finset.subset_union_left (s₂ := I₁)))
  have hKernelCondition : Setoid.ker (renameDigits g (restrictDigitCoordinates (I₀ ∪ I₁))) = Setoid.ker (restrictDigitCoordinates (I₀ ∪ I₁)) :=
    (Renaming.renaming_fixes_coord_and_compl hFirstLocalRenaming).1
  rw [restrict_eq_proj_of_coordinate_support hEnlargedSupportFixed, restrict_eq_proj_of_coordinate_support ((fixed_iff_of_ker_eq hKernelCondition).1 (hEnlargedSupportFixed.smul g)),
    smul_proj_over_variable, smul_box_eq, smul_comm g θ, smul_digit_complement_eq_of_renaming hFirstLocalRenaming, proj_stabilizer_eq_of_ker_eq hKernelCondition]

theorem threshold_indicator_eq_Ioc_difference {B : DigitBlock} {T : DigitSampleSpace → Γ} (hB : B.Is T) {u : W.M.F} (hu : IsFixedOverVariable T u) (θ : ℝ≥0) :
    restrictToDigitInterval W θ u = projFixedOverVariable T (u ⊞₂ θ • B.negateInput W) := by
  have hKernelCondition : Setoid.ker (renameDigits B.g (restrictDigitCoordinates B.I)) = Setoid.ker T := hB.symm
  have statusFlagWeight : IsFixedOverVariable (restrictDigitCoordinates B.I) (B.g⁻¹ • u) := by
    simpa [renameDigits, Equiv.Perm.inv_def, Function.comp_assoc] using
      IsFixedOverVariable.smul ((fixed_iff_of_ker_eq hKernelCondition).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← smul_restrictToDigitInterval B.g ⟨B.I, statusFlagWeight⟩ θ, restrict_eq_proj_of_coordinate_support statusFlagWeight, smul_proj_over_variable, smul_box_eq,
    smul_comm B.g θ, proj_stabilizer_eq_of_ker_eq hKernelCondition]
  rfl

theorem dist_restrict_le_of_finite_support {u u' : W.M.F} (hu : IsFixedOverFiniteDigits u) (hu' : IsFixedOverFiniteDigits u') (θ : ℝ≥0) :
    dist (restrictToDigitInterval W θ u) (restrictToDigitInterval W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [restrict_eq_proj_of_coordinate_support (I := I ∪ I') (hI.mono (determined_by_restrict_of_depends_on Finset.subset_union_left)),
    restrict_eq_proj_of_coordinate_support (I := I ∪ I') (hI'.mono (determined_by_restrict_of_depends_on Finset.subset_union_right))]
  refine ((lipschitzWith_proj_closed_convex (isClosedConvex_subgroup_fixedPoints (restrictDigitCoordinates (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using dist_box_le_sum_dist u (θ • digitSupportComplement W (I ∪ I')) u' (θ • digitSupportComplement W (I ∪ I'))

theorem restrict_fixed_by_local_variable {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {u : W.M.F} (hu : IsFixedOverVariable Z u) (θ : ℝ≥0) :
    IsFixedOverVariable Z (restrictToDigitInterval W θ u) := by
  intro g hg
  rw [smul_restrictToDigitInterval g (hu.fixed_over_finite_digits_of_local integerNodeProjectiveConv) θ, hu g hg]

/-- For independent inputs, the squared error of distributing digit restriction over convolution is bounded by the stated first norm and second invariant norm factors. -/
theorem dist_restrict_box_le_split_error [Fintype Γ] {T₁ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : IsLocallyUniform T₁) (h : Indep T₁ Z)
    {u₁ secondTableWidth : W.M.F} (h₁ : IsFixedOverVariable T₁ u₁) (h₂ : IsFixedOverVariable Z secondTableWidth) (θ : ℝ≥0) (n₁ : IsNonpositiveOnFixedPoints u₁)
    (n₁' : IsNonpositiveOnFixedPoints (restrictToDigitInterval W θ u₁)) : dist (restrictToDigitInterval W θ (u₁ ⊞₂ secondTableWidth)) (restrictToDigitInterval W θ u₁ ⊞₂ restrictToDigitInterval W θ secondTableWidth) ^ 2 ≤
      2 * (radialNorm u₁ + θ * √(H T₁)) * radialNorm (projGloballyFixed (restrictToDigitInterval W θ secondTableWidth)) := by
  obtain ⟨g, I, J, hd, hF, hI, shift_scale_tendsto_atTop⟩ := exists_common_filtration_splitting (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g secondTableWidth
  have t₁ := hI _ h₁
  have t₂ := shift_scale_tendsto_atTop _ h₂
  have hc' : IsNonpositiveOnFixedPoints (restrictToDigitInterval W θ v₁) := by
    simpa only [← smul_restrictToDigitInterval g ⟨_, t₁⟩ θ, inv_smul_smul] using n₁'.g g⁻¹
  rw [← smul_box_eq, ← smul_restrictToDigitInterval g ⟨_, box_fixed_by_union_coordinates t₁ t₂⟩ θ, ← smul_restrictToDigitInterval g ⟨_, t₁⟩ θ, ← smul_restrictToDigitInterval g ⟨_, t₂⟩ θ,
    ← smul_box_eq, _root_.dist_smul, (global_proj_invariant_under_smul _ _).1, norm_smul_variable_action]
  have hn : radialNorm (digitSupportComplement W I) = √(H T₁) := by
    rw [(opposite_box_norm_pairing_dist (partition_and_support_complement_opposite I)).1, ← norm_smul_variable_action g, ← hF, ← norm_sq_partitionFiltration (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ radialNorm (kernelPartitionFiltration W T₁) from dist_nonneg)]
  refine (dist_proj_union_box_le_split_error hd t₁ t₂ θ (inv_smul_smul g v₁ ▸ n₁.g g⁻¹) hc').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) dist_nonneg)
  rw [restrict_eq_proj_of_coordinate_support t₁]
  refine (dist_proj_le_dist_of_mem (isClosedConvex_subgroup_fixedPoints _) _ t₁).trans ?_
  rw [dist_comm, dist_left_box_eq_radial_norm, radial_norm_smul, hn]
  linarith [show 0 ≤ radialNorm v₁ from dist_nonneg]

/-- Restricting an independent scaled partition convolved with another filtration subtracts the restriction scale from the partition coefficient and restricts the other term. -/
theorem restrict_box_scaled_partition_of_indep [Fintype Γ] {T₁ : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : IsLocallyUniform T₁) (h : Indep T₁ Z)
    {secondTableWidth : W.M.F} (h₂ : IsFixedOverVariable Z secondTableWidth) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    restrictToDigitInterval W θ (ϱ • kernelPartitionFiltration W T₁ ⊞₂ secondTableWidth) = (ϱ - θ) • kernelPartitionFiltration W T₁ ⊞₂ restrictToDigitInterval W θ secondTableWidth := by
  obtain ⟨g, I, J, hd, hF, -, shift_scale_tendsto_atTop⟩ := exists_common_filtration_splitting (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g secondTableWidth
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := local_restrict_digit_coordinates I
  have hfix := fixed_by_variable_smul (partitionFiltration_fixed_by_stabilizer (W := W) hloc)
  have hN := (partitionFiltration_replication_bound (W := W) hloc).smul
  have t₂ := shift_scale_tendsto_atTop _ h₂
  have t := box_fixed_by_union_coordinates (hfix (d + θ)) t₂
  have hw := (FlatLocus.box_smul_opposite_cancel (partition_and_support_complement_opposite (W := W) I) (zero_mem_flat_locus _ _) d θ).2
  simp only [cone_box_comm (0 : W.M.F), box_zero_right] at hw
  have hr : restrictToDigitInterval W θ ((d + θ) • kernelPartitionFiltration W (restrictDigitCoordinates I)) = d • kernelPartitionFiltration W (restrictDigitCoordinates I) := by
    rw [restrict_eq_proj_of_coordinate_support (hfix _), hw]; exact proj_eq_self_of_mem_closed_convex (isClosedConvex_subgroup_fixedPoints _) (hfix d)
  have key := dist_proj_union_box_le_split_error hd (hfix (d + θ)) t₂ θ (hN _) (hr ▸ hN d)
  rw [hr, hw, dist_self, mul_zero, zero_mul] at key
  rw [add_tsub_cancel_right, hF, ← action_commutes_with_weight_smul, ← action_commutes_with_weight_smul, ← smul_box_eq, ← smul_restrictToDigitInterval g ⟨_, t⟩ θ,
    ← smul_restrictToDigitInterval g ⟨_, t₂⟩ θ, ← smul_box_eq, eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem shiftedProjection_eq_of_joint_uniform {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : DigitSampleSpace → Γ}
    (h : IsLocallyUniform (commonRefinement E E')) : shiftedProjection W l y E = projFixedOverVariable E (y E' ⊞₂ l • kernelPartitionFiltration W fun ω => E ω + E' ω) := by
  have hex : ∃ E', IsLocallyUniform (commonRefinement E E') := ⟨E', h⟩
  rw [shiftedProjection, dif_pos hex]
  obtain ⟨-, hPointwiseCompatibility, hI⟩ := locally_uniform_pair_iff.1 h
  obtain ⟨-, hAuxiliaryUniform, hI₀⟩ := locally_uniform_pair_iff.1 hex.choose_spec
  obtain ⟨g, hg, hA⟩ := StabilizerProjection.exists_renaming_of_fiber_card_eq hAuxiliaryUniform hPointwiseCompatibility hI₀.symm hI.symm
  have key := smul_shifted_projection_expression hy l hex.choose_spec g
  rw [hg, hA] at key
  rw [← key]
  exact (proj_mem_closed_geodesic_convex (isClosedConvex_subgroup_fixedPoints E) _ g hA).symm

omit [W.IsDense] in
theorem shiftedProjection_equivariant {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (shiftedProjection W l y) := by
  intro g E hE
  obtain ⟨E', hPointwiseCompatibility, hI⟩ := exists_uniform_indep_of_local Γ hE.1
  have h := locally_uniform_pair_iff.2 ⟨hE, hPointwiseCompatibility, hI.symm⟩
  have hg : IsLocallyUniform (commonRefinement (renameDigits g E) (renameDigits g E')) := h.renameDigits g
  rw [shiftedProjection_eq_of_joint_uniform hy l h, shiftedProjection_eq_of_joint_uniform hy l hg, smul_shifted_projection_expression hy l h g]

/-- Convolving a shifted projection with an independent scaled partition is equivalent to a joint projection using the auxiliary uniform variable. -/
private theorem shiftedProjection_box_partition_eq_proj {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : DigitSampleSpace → Γ}
    (hC : IsLocallyUniform C) (hD : IsLocallyUniform D) (hE : IsLocallyUniform E'') (h₁ : Indep E'' (commonRefinement D C)) (h₂ : Indep D C) :
    (l • kernelPartitionFiltration W D) ⊞₂ shiftedProjection W l y C =
      projFixedOverVariable (commonRefinement D C) (y E'' ⊞₂ l • kernelPartitionFiltration W (commonRefinement D fun ω => C ω + E'' ω)) := by
  have hLeftIndepJoint : Indep D (commonRefinement C E'') := Indep.mono (Indep.box_assoc_on_compatible_points h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [commonRefinement])
  have hp := locally_uniform_pair_iff.2 ⟨hC, hE, (h₁.mono (fun _ _ h => h) (determined_by_pair_right D C)).symm⟩
  have hS : IsDeterminedBy (fun ω => C ω + E'' ω) (commonRefinement C E'') := fun _ _ h => by simp_all [commonRefinement]
  have hxD := (partitionFiltration_replication_bound (W := W) hD.1).smul l
  have hDiagValEq := fixed_by_variable_smul (partitionFiltration_fixed_by_stabilizer (W := W) hD.1) l
  have hAuxiliaryOutputFixedByJoint := (hy.idempotent_fixes_image hE).mono (determined_by_pair_right C E'')
  have hShiftedPartitionFixed : IsFixedOverVariable (commonRefinement C E'') (l • kernelPartitionFiltration W fun ω => C ω + E'' ω) :=
    IsFixedOverVariable.mono (fixed_by_variable_smul (partitionFiltration_fixed_by_stabilizer (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [shiftedProjection_eq_of_joint_uniform hy l hp, ← (proj_joint_box_of_indep hLeftIndepJoint (fun _ _ h => by simp_all [commonRefinement]) hxD
    hDiagValEq fun g hg => by rw [smul_box_eq, hAuxiliaryOutputFixedByJoint g hg, hShiftedPartitionFixed g hg]), cone_box_comm (y E''),
    (box_dist_assoc_of_indep hLeftIndepJoint hxD hDiagValEq hShiftedPartitionFixed hAuxiliaryOutputFixedByJoint).2, cone_box_comm,
    ← MetricCone.smul_box_distrib, (partition_joint_eq_box_of_indep (hLeftIndepJoint.mono (fun _ _ h => h) hS)).1]

/-- An equivariant input family yields a shifted projection dominated by the partition filtration with the prescribed scale. -/
theorem shiftedProjection_le_scaled_partition {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (shiftedProjection W l y) fun E => l • kernelPartitionFiltration W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := locally_uniform_pair_iff.1 h
  obtain ⟨E'', hE, hI⟩ := exists_uniform_indep_of_local Γ h.1
  obtain ⟨hB, hBD⟩ : IsLocallyUniform (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    hAD.shearTransform hA Equiv.addRight
  rw [cone_box_comm _ (l • kernelPartitionFiltration W D), cone_box_comm (shiftedProjection W l y A), shiftedProjection_box_partition_eq_proj hy l hA hD hE
      (hI.mono (fun _ _ h => h) (fun _ _ h => by simp_all [commonRefinement])) (hAD.symm),
    shiftedProjection_box_partition_eq_proj hy l hB hD hE (hI.mono (fun _ _ h => h) (fun _ _ h => by simp_all [commonRefinement]))
      (hBD.symm),
    (joint_mutual_factor_of_fiber_iff fun ω ω' hd => by rw [hd, add_left_inj]).elim proj_over_eq_of_mutual_determination,
    (joint_mutual_factor_of_fiber_iff fun ω ω' hd => by rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).elim partitionFiltration_eq_of_mutual_factor]

end

namespace DigitCombination
open scoped BigOperators
open MetricCone CompleteCAT0Space
local notation "FlatLocus" => _root_.Shukta.MetricCone.FlatLocus
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem finset_box_fold_congr_on (h : ∀ i ∈ s, u i = v i) : finsetBoxFold s u = finsetBoxFold s v := DigitFiltrations.finset_box_fold_congr_on h
theorem finset_box_fold_pointwise_box (h : IsFlatSubcone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (statusFlagWeight : ∀ i ∈ s, v i ∈ 𝒦) :
    (finsetBoxFold s fun i => u i ⊞₂ v i) = finsetBoxFold s u ⊞₂ finsetBoxFold s v := h.finset_box_fold_pointwise_box hu statusFlagWeight
theorem pairing_finset_box_eq_sum (h : IsFlatSubcone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (finsetBoxFold s u) = ∑ i ∈ s, conePairing z (u i) := h.pairing_finset_box_fold hz hu
theorem finset_box_map_embedding (h : IsFlatSubcone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : finsetBoxFold (t.map f) u = finsetBoxFold t fun i => u (f i) := h.finset_box_map_embedding f hu
variable {u : ℕ → X} {n : ℕ}
theorem finset_box_range_succ_last (h : IsFlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    finsetBoxFold (Finset.range (n + 1)) u = finsetBoxFold (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, finset_box_fold_insert_of_mem_cone h Finset.notMem_range_self fun i hi => hu i (by simp at hi; omega), cone_box_comm]
theorem finset_box_range_succ_head (h : IsFlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    finsetBoxFold (Finset.range (n + 1)) u = u 0 ⊞₂ finsetBoxFold (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', finset_box_fold_insert_of_mem_cone h (by simp) fun i hi => hu i (Finset.mem_range.1 (by rwa [Finset.range_add_one'])), h.finset_box_map_embedding _ fun i hi => hu (i + 1) (by simp at hi; omega)]
  rfl
theorem finset_box_range_eq_fin_univ (h : IsFlatSubcone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    finsetBoxFold (Finset.range n) u = finsetBoxFold Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ]
  exact h.finset_box_map_embedding _ fun i _ => hu i i.isLt
theorem finset_box_range_eq_of_tail_zero (h : IsFlatSubcone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : finsetBoxFold (Finset.range n) u = finsetBoxFold (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [finset_box_range_succ_last h hK, h0 m hjm (by omega), box_zero_right, ih fun i hi hi' => h0 i hi (by omega)]
theorem is_cone_compatible_with_opposites {n n' : X} (h : n ⊞₂ n' = 0) : IsBoxCone {z | FlatLocus n n' z} :=
  ⟨zero_mem_flat_locus n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense]
omit [W.IsDense] in
theorem replication_bound_zero : IsNonpositiveOnFixedPoints (0 : W.M.F) := fun p _ => (cone_pairing_zero_left p).le
/-- Finite convolutions of mutually compatible opposite pairs remain opposite and replication bounded, with compatibility inherited from all the component pairs. -/
theorem finset_box_opposites {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (opposite_pairs : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, FlatLocus (n i) (n' i) (n l) ∧ FlatLocus (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, IsNonpositiveOnFixedPoints (n i) ∧ HasFiniteRenamingSupport (n i)) (hn' : ∀ i ∈ s, IsNonpositiveOnFixedPoints (n' i) ∧ HasFiniteRenamingSupport (n' i)) :
    finsetBoxFold s n ⊞₂ finsetBoxFold s n' = 0 ∧ IsNonpositiveOnFixedPoints (finsetBoxFold s n) ∧ IsNonpositiveOnFixedPoints (finsetBoxFold s n') ∧
      ∀ z, (∀ i ∈ s, FlatLocus (n i) (n' i) z) → FlatLocus (finsetBoxFold s n) (finsetBoxFold s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ IsNonpositiveOnFixedPoints x ∧ IsNonpositiveOnFixedPoints x' ∧ (∀ b ∈ s, FlatLocus (n b) (n' b) x ∧ FlatLocus (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, FlatLocus (n i) (n' i) z) → FlatLocus x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨box_zero_right 0, replication_bound_zero, replication_bound_zero, fun _ _ => ⟨zero_mem_flat_locus _ _, zero_mem_flat_locus _ _⟩,
      fun z _ => by simp [MetricCone.FlatLocus]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, hForwardImageEq⟩ := box_opposite_pairs_in_common_flat (opposite_pairs a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : IsNonpositiveOnFixedPoints x) (k : FlatLocus (n a) (n' a) x) =>
      replication_bound_box_either_opposite (opposite_pairs a ha) (hn a ha) (hn' a ha) hx ((ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus (opposite_pairs a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, cone_box_comm (n a), cone_box_comm (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (opposite_pairs b hb) (comm b hb a ha).1,
        (hp b hb).2.box (opposite_pairs b hb) (comm b hb a ha).2⟩, fun z hz' => hForwardImageEq z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
theorem pairing_box_right_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z' y)
    (hu : IsFixedOverVariable Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  simpa using (box_product_identities_of_indep h hN replication_bound_zero (by simpa) hx (fixed_over_variable_is_closed_cone Z).1.zero hy hu).2.1
/-- Convolutions with scaled copies of a common independent factor split their pairings and add the common factor's coefficients under convolution. -/
theorem pairing_box_scaled_indep_split (h : Indep Z Z') {x y y' : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z' y)
    (hy' : IsFixedOverVariable Z' y') (a b : ℝ≥0) : conePairing (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * radialNorm x ^ 2 + conePairing y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := box_product_identities_of_indep h (hN.smul a) (hN.smul b) (by rw [smul_box_smul_same]; exact hN.smul _)
    ((fixed_over_variable_is_closed_cone Z).1.smul a x hx) ((fixed_over_variable_is_closed_cone Z).1.smul b x hx) hy hy'
  rw [cone_pairing_smul_smul, cone_pairing_self, smul_box_smul_same] at this
  exact this.2
/-- Convolving with an independent replication-bounded factor transports the specified segment relation. -/
theorem segment_relation_box_indep_factor (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : IsNonpositiveOnFixedPoints F) (hF : IsFixedOverVariable Z F) (hOppositeFiltrations : IsFixedOverVariable Z' Ξ)
    (hx : IsFixedOverVariable Z' x) (hy : IsFixedOverVariable Z' y) (c : ℝ≥0) (hn : IsReductionCompatible Ξ x y) :
    IsReductionCompatible (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (fixed_over_variable_is_closed_cone Z').1.smul t Ξ hOppositeFiltrations
  have key : ∀ (t : ℝ≥0) {w}, IsFixedOverVariable Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [smul_box_distrib, smul_smul, ← (pairing_box_scaled_indep_split h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold IsReductionCompatible commonRayDistance at hn ⊢
  simp only [key _ hx, key _ hy, (box_dist_assoc_of_indep h (hN.smul _) ((fixed_over_variable_is_closed_cone Z).1.smul _ F hF)
    ((fixed_over_variable_is_closed_cone Z').1.box _ hx _ (ht _)) ((fixed_over_variable_is_closed_cone Z').1.box _ hy _ (ht _))).1]
  exact hn
end

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem determined_by_of_comp (f : Γ → Δ) (Z : DigitSampleSpace → Γ) : IsDeterminedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem uniform_comp_bijective {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) {f : Γ → Δ} (hf : Function.Bijective f) : IsLocallyUniform (f ∘ E) :=
  h.comp (equal_fiber_sizes_of_equiv (Equiv.ofBijective f hf))
theorem joint_uniform_comp_uniform_maps {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : HasEqualFiberSizes f) (hf' : HasEqualFiberSizes f') : IsLocallyUniform (commonRefinement (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 h
  exact locally_uniform_pair_iff.2 ⟨u.comp hf, u'.comp hf', i.mono (determined_by_of_comp f E) (determined_by_of_comp f' E')⟩
theorem joint_uniform_add_keep_second [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement (fun ω => E ω + E' ω) E') := uniform_comp_bijective h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem exists_block_of_uniform {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : ∃ B : DigitBlock, B.Is E :=
  (h.exists_lift_of_slice_tuple_mem_up (exists_uniform_indep_of_local Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
/-- This extracts the base-prime digits in a specified finite set of positions from a residue-valued variable. -/
def restrictZModDigitCoordinates (s : Finset ℕ) {q : ℕ} (E : DigitSampleSpace → ZMod q) : DigitSampleSpace → s → ZMod p := fun ω i => zmodBaseDigit p i (E ω)
theorem zmod_eq_of_all_digits_eq {x y : ZMod (p ^ j)} (h : ∀ i < j, zmodBaseDigit p i x = zmodBaseDigit p i y) : x = y :=
  (bijective_prime_power_digit_expansion _).1 (funext fun i => h i i.2)
theorem truncate_eq_iff_low_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    reducedSubspaceHom p i x = reducedSubspaceHom p i y ↔ ∀ l < i, zmodBaseDigit p l x = zmodBaseDigit p l y := by
  exact ⟨fun e l hl => by rw [← zmod_digit_truncate hl hi x, e, zmod_digit_truncate hl hi y],
    fun h => zmod_eq_of_all_digits_eq fun l hl => by simpa [zmod_digit_truncate hl hi] using h l hl⟩
theorem div_pow_eq_iff_high_digits_eq {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → zmodBaseDigit p l x = zmodBaseDigit p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [zmodBaseDigit, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (zmod_eq_of_all_digits_eq fun m hm => ?_)
  simpa only [zmodBaseDigit, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem truncate_commutes_with_drop_digit {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    reducedSubspaceHom p j (dropLowestDigit p n x) = dropLowestDigit p j (reducedSubspaceHom p (j + 1) x) := zmod_eq_of_all_digits_eq fun l hl => by
  rw [zmod_digit_truncate hl h, digit_drop_lowest_digit, digit_drop_lowest_digit, zmod_digit_truncate (by omega : l + 1 < j + 1) (by omega)]
variable {E : DigitSampleSpace → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem digit_restriction_factors_iff {Γ : Type} {Z : DigitSampleSpace → Γ} : IsDeterminedBy (restrictZModDigitCoordinates p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, zmodBaseDigit p i (E ω) = zmodBaseDigit p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem factors_through_digits_of_agreement {Γ : Type} {Z : DigitSampleSpace → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, zmodBaseDigit p i (E ω) = zmodBaseDigit p i (E ω')) → Z ω = Z ω') : IsDeterminedBy Z (restrictZModDigitCoordinates p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem digit_restriction_factors_of_subset (h : s ⊆ t) : IsDeterminedBy (restrictZModDigitCoordinates p s E) (restrictZModDigitCoordinates p t E) :=
  digit_restriction_factors_iff.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem digit_factors_through_restriction {i : ℕ} (h : i ∈ s) : IsDeterminedBy (zmodBaseDigit p i ∘ E) (restrictZModDigitCoordinates p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem zmod_eq_of_digits_on_complementary_sets {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, zmodBaseDigit p i x = zmodBaseDigit p i y)
    (h' : ∀ i ∈ Finset.range j \ s, zmodBaseDigit p i x = zmodBaseDigit p i y) : x = y :=
  zmod_eq_of_all_digits_eq fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem uniform_full_digit_tuple (hE : IsLocallyUniform E) : IsLocallyUniform fun ω (i : Fin j) => (zmodBaseDigit p i ∘ E) ω :=
  uniform_comp_bijective hE (bijective_prime_power_digit_expansion _)
theorem uniform_digit_of_lt_length (hE : IsLocallyUniform E) {i : ℕ} (hi : i < j) : IsLocallyUniform (zmodBaseDigit p i ∘ E) :=
  hE.comp (equal_fiber_sizes_base_digit hi)
theorem joint_uniform_digits_and_complement (hE : IsLocallyUniform E) (hs : s ⊆ Finset.range j) :
    IsLocallyUniform (commonRefinement (restrictZModDigitCoordinates p s E) (restrictZModDigitCoordinates p (Finset.range j \ s) E)) := by
  refine uniform_comp_bijective hE (f :=
    fun x => (fun i : s => zmodBaseDigit p i x, fun i : ↥(Finset.range j \ s) => zmodBaseDigit p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => zmod_eq_of_digits_on_complementary_sets (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp_all [Finset.card_sdiff_of_subset hs, ← pow_add]
/-- Disjoint sets of valid digits of a uniform prime-power residue variable are independent. -/
theorem indep_disjoint_digit_sets (hE : IsLocallyUniform E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (restrictZModDigitCoordinates p s E) (restrictZModDigitCoordinates p t E) :=
      ((locally_uniform_pair_iff.1 (joint_uniform_digits_and_complement hE hs)).2.2).mono (fun _ _ e => e)
    (digit_restriction_factors_of_subset fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem indep_digits_of_ne (hE : IsLocallyUniform E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (zmodBaseDigit p i ∘ E) (zmodBaseDigit p l ∘ E) :=
  (indep_disjoint_digit_sets hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (digit_factors_through_restriction (Finset.mem_singleton_self i))
    (digit_factors_through_restriction (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}
theorem partition_truncate_eq_low_digits {i : ℕ} (hi : i ≤ j) : kernelPartitionFiltration W (reducedSubspaceHom p i ∘ E) = kernelPartitionFiltration W (restrictZModDigitCoordinates p (Finset.range i) E) :=
  partitionFiltration_eq_of_mutual_factor (factors_through_digits_of_agreement fun _ _ e => (truncate_eq_iff_low_digits_eq hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (digit_restriction_factors_iff.2 fun _ _ e l hl => (truncate_eq_iff_low_digits_eq hi).1 e l (Finset.mem_range.1 hl))
theorem partition_div_pow_eq_high_digits {i : ℕ} (hi : i ≤ j) :
    kernelPartitionFiltration W (fun ω => (E ω).val / p ^ i) = kernelPartitionFiltration W (restrictZModDigitCoordinates p (Finset.range j \ Finset.range i) E) :=
      partitionFiltration_eq_of_mutual_factor (factors_through_digits_of_agreement fun _ _ e => (div_pow_eq_iff_high_digits_eq hi).2 fun l h h' => e l (by simp; omega))
    (digit_restriction_factors_iff.2 fun _ _ e l hl => by
      simp at hl; exact (div_pow_eq_iff_high_digits_eq hi).1 e l (by omega) (by omega))
theorem partition_digits_insert_eq_box (hE : IsLocallyUniform E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    kernelPartitionFiltration W (restrictZModDigitCoordinates p (insert a s) E) = kernelPartitionFiltration W (zmodBaseDigit p a ∘ E) ⊞₂ kernelPartitionFiltration W (restrictZModDigitCoordinates p s E) := by
  have ind := (indep_disjoint_digit_sets hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (digit_factors_through_restriction (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (partition_joint_eq_box_of_indep ind).1]
  exact partitionFiltration_eq_of_mutual_factor (digit_restriction_factors_iff.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (digit_factors_through_restriction (Finset.mem_insert_self a s) _ _ e)
      (digit_restriction_factors_of_subset (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem partition_empty_digit_set_eq_zero : kernelPartitionFiltration W (restrictZModDigitCoordinates p ∅ E) = 0 := by
  rw [show restrictZModDigitCoordinates p ∅ E = fun _ => restrictZModDigitCoordinates p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, partitionFiltration_const]
theorem partition_digit_set_mem_cone (hE : IsLocallyUniform E) {𝒦 : Set W.M.F} (h : IsBoxCone 𝒦)
    (hd : ∀ i < j, kernelPartitionFiltration W (zmodBaseDigit p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernelPartitionFiltration W (restrictZModDigitCoordinates p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact partition_empty_digit_set_eq_zero (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [partition_digits_insert_eq_box hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
/-- The partition filtration of a set of digits is the convolution of the individual digit filtrations when those digits lie in a common flat cone. -/
theorem partition_digits_eq_finset_box (hE : IsLocallyUniform E) {𝒦 : Set W.M.F} (h : IsFlatSubcone 𝒦)
    (hd : ∀ i < j, kernelPartitionFiltration W (zmodBaseDigit p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : kernelPartitionFiltration W (restrictZModDigitCoordinates p s E) = finsetBoxFold s fun i => kernelPartitionFiltration W (zmodBaseDigit p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => simp [partition_empty_digit_set_eq_zero]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, kernelPartitionFiltration W (zmodBaseDigit p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [partition_digits_insert_eq_box hE ha hs, finset_box_fold_insert_of_mem_cone h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem partition_eq_full_digit_tuple : kernelPartitionFiltration W E = kernelPartitionFiltration W (restrictZModDigitCoordinates p (Finset.range j) E) :=
  partitionFiltration_eq_of_mutual_factor (factors_through_digits_of_agreement fun _ _ e => zmod_eq_of_all_digits_eq fun l hl => e l (Finset.mem_range.2 hl))
    (digit_restriction_factors_iff.2 fun _ _ e _ _ => congrArg _ e)
/-- A block for a uniform residue variable splits into blocks for the chosen digit set and its complementary digits. -/
theorem exists_block_split_for_digit_set (hE : IsLocallyUniform E) {B : DigitBlock} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.IsSplitCodimOne B₁ B₂ ∧ B₁.Is (restrictZModDigitCoordinates p s E) ∧ B₂.Is (restrictZModDigitCoordinates p (Finset.range j \ s) E) := by
  refine DigitBlock.exists_matrix_splitting_of_exactness ((Setoid.ext fun ω ω' => ?_).trans hB) (joint_uniform_digits_and_complement hE hs)
  exact ⟨fun e => zmod_eq_of_digits_on_complementary_sets (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (zmodBaseDigit p (i : ℕ)) e)
    (funext fun i => congrArg (zmodBaseDigit p (i : ℕ)) e)⟩
variable [W.IsDense]
/-- All individual digit partition filtrations of a uniform prime-power variable belong to one flat cone. -/
theorem exists_flat_cone_all_digit_partitions (hE : IsLocallyUniform E) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ ∀ i < j, kernelPartitionFiltration W (zmodBaseDigit p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, hCone, hx, -⟩ := exists_flat_cone_of_indep_family (W := W) (locally_uniform_pi_iff.1 (uniform_full_digit_tuple hE)).2
    fun _ => ⟨partitionFiltration_replication_bound (hE.1.comp _), partitionFiltration_fixed_by_stabilizer (hE.1.comp _)⟩
  exact ⟨𝒦, hCone, fun i hi => hx ⟨i, hi⟩⟩
/-- The partition of a digit subset and the complementary partition convolved with the block complement form a replication-bounded pair compatible with the stated filtrations. -/
theorem digit_set_opposite_pair (hE : IsLocallyUniform E) {B : DigitBlock} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = kernelPartitionFiltration W (restrictZModDigitCoordinates p s E)) (hn' : n' = kernelPartitionFiltration W (restrictZModDigitCoordinates p (Finset.range j \ s) E) ⊞₂ B.negateInput W) :
    n ⊞₂ n' = 0 ∧ (IsNonpositiveOnFixedPoints n ∧ HasFiniteRenamingSupport n) ∧ (IsNonpositiveOnFixedPoints n' ∧ HasFiniteRenamingSupport n') ∧
      (∀ i < j, ∀ y, IsFixedOverVariable (zmodBaseDigit p i ∘ E) y → FlatLocus n n' y) ∧
      FlatLocus n n' (B.negateInput W) ∧ ∀ y, B.IsOffDivisor W y → FlatLocus n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := exists_block_split_for_digit_set hE hB hs
  obtain ⟨-, hBlockComplementBoxSplit, hLeftComplementSplit⟩ := sp.endpointBounds (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← hLeftComplementSplit]
  have par : ∀ y, B₁.IsFinitelySupportedSubspace y ∨ B₁.IsOffDivisor W y → FlatLocus (B₁.top W) (B₁.negateInput W) y := fun y hy =>
    (B₁.opposite_pairs.is_split_along_iff_pairing_sum_zero y).1 (hy.elim DigitBlock.compatible_of_block_supported DigitBlock.compatible_of_generated_away_block)
  refine ⟨B₁.opposite_pairs, ⟨B₁.replication_bound.1, B₁.finitely_supported_top.1.finite_support_of_local_fixedness⟩, ⟨B₁.replication_bound.2, B₁.finitely_supported_top.2.finite_support_of_local_fixedness⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.complCoordPartition hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (digit_factors_through_restriction h)).on h₁.ge)
    · exact .inr (sp.generated_away_of_split_other_block ((hy.mono (digit_factors_through_restriction (by simp [h, hi]))).on h₂.ge))
  · rw [hBlockComplementBoxSplit]
    exact FlatLocus.box B₁.opposite_pairs (par _ (.inl B₁.finitely_supported_top.2)) (par _ (.inr (sp.generated_away_of_split_other_block B₂.finitely_supported_top.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (DigitSampleSpace → Γ) → W.M.F}
omit [W.IsDense] in
theorem digit_le_congr_on_uniform (h : Le x y) (hx : ∀ E, IsLocallyUniform E → x E = x' E) (hy : ∀ E, IsLocallyUniform E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (DigitProbabilityLemmas.locally_uniform_fst_of_pair (joint_uniform_add_keep_second hu)), ← hy _ (DigitProbabilityLemmas.locally_uniform_snd_of_pair hu),
    ← hx _ (DigitProbabilityLemmas.locally_uniform_fst_of_pair hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem digit_le_comp_uniform_additive (h : Le x y) {f : Δ → Γ} (hf : HasEqualFiberSizes f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (joint_uniform_comp_uniform_maps hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem equivariant_replication_comp_uniform (h : IsEquivariantReplicationFamily x) {f : Δ → Γ} (hf : HasEqualFiberSizes f) : IsEquivariantReplicationFamily fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.replication_bound _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem exact_shift_of_digit_le_uniform (h : Le x y) {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) : HasApproxShiftInvariance 0 x E id (y E) :=
  approx_le_iff_pointwise_shift.1 (app_le_app_iff_of_order_reflecting.1 h) E hE
theorem digit_le_box_right_of_equivariant (hx : IsEquivariantReplicationFamily x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  app_le_app_iff_of_order_reflecting.2 (approx_le_iff_pointwise_shift.2 fun E' hPointwiseCompatibility =>
    (approx_le_iff_pointwise_shift.1 (app_le_app_iff_of_order_reflecting.1 h) E' hPointwiseCompatibility).box hx (hy.idempotent_fixes_image hPointwiseCompatibility) (hy'.idempotent_fixes_image hPointwiseCompatibility))
/-- Domination by the partition filtration implies exact shear invariance after convolution with the partition of an independent context. -/
theorem box_partition_shift_eq_of_digit_le (hx : Eqv x) (h : Le x (kernelPartitionFiltration W)) {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Θ} (hE : IsLocallyUniform E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    kernelPartitionFiltration W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = kernelPartitionFiltration W Z ⊞₂ x E := by
  simpa [cone_box_comm (kernelPartitionFiltration W Z)] using box_shift_eq_of_le_scaled_partition hx (ϱ := 1) (by simpa using h) hE hi κ
end Order

end Shukta.DigitFiltrations.DigitCombination
end
end
end
end

section
section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime]

/-- This is a filtered subspace system over the algebraic closure of the prime residue field. -/
abbrev PrimeFiberFilteredSystem (p : ℕ) [Fact p.Prime] := FilteredSubspaceSystem (AlgebraicClosure (ZMod p))

namespace SpecialFiberModel

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem fiber_congr_on_finset (h : ∀ v ∈ N, z v = z' v) (s) : realPlaceFourierKernel p N z s = realPlaceFourierKernel p N z' s := by
  refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_
  aesop

end SpecialFiberModel

open SpecialFiberModel

variable {W : PrimeFiberFilteredSystem p}

theorem smul_fiber_eq_fiber_smul (g : DigitRenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • realPlaceFourierKernel p N z s = realPlaceFourierKernel p N (fun v ↦ g • z v) s :=
  (projective_conv_map_hom _ _ _ _ (W.act.hom g) (W.subspace_action_preserves_rank g Unit)).symm

theorem is_fiber_cone_common_fixed (S : Set DigitRenamingGroup) : IsFiberCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(common_fixed_set_is_closed_cone S).1, (common_fixed_set_is_closed_cone S).2, fun N z s hz g hg ↦ by
    rw [smul_fiber_eq_fiber_smul]
    exact fiber_congr_on_finset N (fun v statusFlagWeight ↦ hz v statusFlagWeight g hg) s⟩

theorem is_fiber_cone_variable_fixed {Γ} (Z : DigitSampleSpace → Γ) : IsFiberCone {y : W.M.F | IsFixedOverVariable Z y} :=
  is_fiber_cone_common_fixed {g | renameDigits g Z = Z}

/-- An independent uniform partition term passes through the fiber operation with its scale multiplied by the number of inputs. -/
theorem fiber_box_indep_scaled_partition [W.IsDense] {Γ Δ} [Fintype Γ] {T : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : IsLocallyUniform T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (c : ℝ≥0) (s) :
    realPlaceFourierKernel p N (fun v ↦ y v ⊞₂ c • kernelPartitionFiltration W T) s = realPlaceFourierKernel p N y s ⊞₂ ((N.card : ℝ≥0) * c) • kernelPartitionFiltration W T := by
  obtain ⟨B, hB, hoff⟩ := hT.exists_lift_of_slice_tuple_mem_up h
  rw [← hB.top (W := W)]
  have hk : ∀ v ∈ N, ValuedFiltration.IsSplitAlongFiltration _ _ (y v) :=
    fun v hv ↦ DigitBlock.compatible_of_generated_away_block ((hy v hv).complCoordPartition hoff)
  unfold realPlaceFourierKernel
  rw [projective_conv_box_smul_common p _ _ _ (DigitBlock.opposite_pairs B) (by simp_all) fun _ ↦ c]
  simp

open Set Metric in
/-- The graph of limits along a sequence of actions is a pair fiber cone. -/
theorem SpecialFiberModel.is_pair_fiber_cone_action_limit (g : ℕ → DigitRenamingGroup) :
    IsPairFiberCone {q : W.M.F × W.M.F | Tendsto (fun n ↦ g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h ↦ ?_, fun x x' y y' hx hy ↦ ?_, ?_, fun N z z' s h ↦ ?_⟩
  · simpa only [mem_ofPred_eq, digit_smul_zero] using tendsto_const_nhds
  · simp [smul_comm _ c x] at h ⊢
    exact ((continuous_cone_smul.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hx.add hy)
    rw [smul_box_eq]
    exact dist_box_le_sum_dist _ _ _ _
  · refine isClosed_of_closure_subset fun q hq ↦ tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨q', hq', hd⟩ := mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    grind
  · simp at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using tendsto_finsetSum N fun v statusFlagWeight ↦ tendsto_iff_dist_tendsto_zero.1 (h v statusFlagWeight))
    rw [smul_fiber_eq_fiber_smul]
    exact (dist_projective_conv_le p _ _ _ _).trans (le_of_eq (by simp))

namespace DigitFiltrationModel

variable (B : DigitFiltrationModel p W.M) (g : DigitRenamingGroup)

theorem rank_preserved_by_moved_digit_model ι [Fintype ι] (S : B.M₀.Sub ι) :
    RankedSubspaceSystem.subspaceRank (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = RankedSubspaceSystem.subspaceRank S :=
  (W.subspace_action_preserves_rank g ι _).trans (B.subspaceRank ι S)

def move : DigitFiltrationModel p W.M := { B with φ := (W.act.hom g).comp B.φ, subspaceRank := B.rank_preserved_by_moved_digit_model g }

theorem stepFiltration_move_eq (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (digit_smul_zero g).symm]

theorem move_digitModel_H (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (digit_smul_zero g).symm]

end DigitFiltrationModel

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

/-- This evaluates the digit linear combinations indexed by the kernel vectors with support below the cutoff. -/
def initialKernelEvaluation (ι : ℕ ↪ ℕ) i (φ : DigitCovector p) : DigitSampleSpace → ({d : DigitVector p // HasInitialDigitSupport p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d ↦ constraintProjection p ι d.1 ω

namespace SpecialFiberModel

private theorem partition_supported_of_dependsOn {Γ} {Z : DigitSampleSpace → Γ} {I : Finset RichIndex}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) : IsFixedOffCoordinates I (kernelPartitionFiltration W Z) :=
  IsFixedOverVariable.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer ⟨I, integerNodeProjectiveConv⟩) integerNodeProjectiveConv

theorem two_le_residue_prime : 2 ≤ p := (Fact.out : p.Prime).two_le

open Finset in
/-- Adjoining disjoint coordinates to a supported partition is canceled by enlarging the support complement accordingly. -/
theorem partition_box_complement_union_eq [W.IsDense] {Γ} {Z : DigitSampleSpace → Γ} {I J : Finset RichIndex}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (hd : Disjoint I J) :
    kernelPartitionFiltration W (commonRefinement Z (restrictDigitCoordinates J)) ⊞₂ digitSupportComplement W (I ∪ J) = kernelPartitionFiltration W Z ⊞₂ digitSupportComplement W I := by
  have hBlockRealization := (depends_on_iff_kernel_support.2 le_rfl : DependsOn (restrictDigitCoordinates J) (J : Set RichIndex))
  rw [(partition_joint_eq_box_of_indep (indep_of_disjoint_coordinate_support integerNodeProjectiveConv hBlockRealization hd)).1, complement_eq_partition_box_union hd]
  exact ValuedFiltration.IsOppositeFiltration.box_assoc_of_split_along (partition_and_support_complement_opposite (W := W) (I ∪ J)).symm
    (partition_supported_of_dependsOn (integerNodeProjectiveConv.mono (coe_subset.2 subset_union_left))).pairwise_split.symm
    (partition_supported_of_dependsOn (hBlockRealization.mono (coe_subset.2 subset_union_right))).pairwise_split.symm

theorem smul_complement_of_supported_renaming {g : DigitRenamingGroup} {I} (hg : Renaming g.1 I) : g • digitSupportComplement W I = digitSupportComplement W I :=
  (DigitBlock.block_complement_eq_of_support_eq (B := ⟨g, I⟩) (B' := DigitBlock.replicatedSupport I) hg.renaming_fixes_coord_and_compl.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)

def replicatedSupport (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) := s.image fun l ↦ digitCoordinate p (ι l)

/-- This evaluates every vector of the specified set as a linear combination of the sampled digits. -/
def digitEvaluationFamily (S : Set (DigitVector p)) : DigitSampleSpace → (S → ZMod p) := fun ω d ↦ constraintProjection p ι d.1 ω

def hyp (s : Finset ℕ) (φ : DigitCovector p) := {d | d.support ⊆ s ∧ φ d = 0}

def HasPrimeSupportInClosedInterval (s : Finset ℕ) (φ : DigitCovector p) := ∀ l ∉ s, φ (Finsupp.single l 1) = 0

/-- This convolves the finite kernel partition filtration with the complement filtration of its coordinate support. -/
def finiteHyperplaneFiltration (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : DigitCovector p) :=
  kernelPartitionFiltration W (digitEvaluationFamily ι (hyp s φ)) ⊞₂ digitSupportComplement W (replicatedSupport p ι s)

theorem dual_supported_range_iff_tail_zero {i : ℕ} {φ : DigitCovector p} :
    HasPrimeSupportInClosedInterval (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp [HasPrimeSupportInClosedInterval]

omit [Fact p.Prime] in
theorem digit_coordinate_finset_union (s t : Finset ℕ) : replicatedSupport p ι (s ∪ t) = replicatedSupport p ι s ∪ replicatedSupport p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem replicatedSupport_disjoint {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (replicatedSupport p ι s) (replicatedSupport p ι t) :=
  (Finset.disjoint_image fun _ _ hab ↦ ι.injective (congrArg Prod.snd hab)).2 h

theorem modular_digit_eq_iff_coordinate_eq {l} {ω ω'} :
    tensorFunctional p l ω = tensorFunctional p l ω' ↔ ω (digitCoordinate p l) = ω' (digitCoordinate p l) := by
  have hs := show p - 2 + 2 = p from Nat.sub_add_cancel two_le_residue_prime
  unfold tensorFunctional
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (digitCoordinate p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (digitCoordinate p l)).isLt hs), Fin.val_inj]

theorem coord_partition_eq_iff_digits_eq {s : Finset ℕ} {ω ω' : DigitSampleSpace} :
    restrictDigitCoordinates (replicatedSupport p ι s) ω = restrictDigitCoordinates (replicatedSupport p ι s) ω' ↔ ∀ l ∈ s, tensorFunctional p (ι l) ω = tensorFunctional p (ι l) ω' := by
  refine ⟨fun h l hl ↦ modular_digit_eq_iff_coordinate_eq.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h ↦ ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact modular_digit_eq_iff_coordinate_eq.1 (h l hl)

variable {ι}

theorem linear_digit_eq_of_agree_on_support {d : DigitVector p} {ω ω'}
    (h : ∀ l ∈ d.support, tensorFunctional p (ι l) ω = tensorFunctional p (ι l) ω') : constraintProjection p ι d ω = constraintProjection p ι d ω' :=
  Finsupp.sum_congr fun l hl ↦ by simp_all

theorem linear_digit_dependsOn_support {d : DigitVector p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (constraintProjection p ι d) (replicatedSupport p ι s : Set RichIndex) := fun _ _ h' ↦ linear_digit_eq_of_agree_on_support fun _ hl ↦
  modular_digit_eq_iff_coordinate_eq.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem linear_digit_variable_local (d : DigitVector p) : Loc (constraintProjection p ι d) := ⟨_, linear_digit_dependsOn_support (subset_refl _)⟩

theorem kernel_evaluation_dependsOn_support (s : Finset ℕ) (φ : DigitCovector p) :
    DependsOn (digitEvaluationFamily ι (hyp s φ)) (replicatedSupport p ι s : Set RichIndex) :=
  fun _ _ h ↦ funext fun d ↦ linear_digit_dependsOn_support d.2.1 h

theorem linear_digit_agreement_of_mem_span {S : Set (DigitVector p)} {ω ω'} (h : ∀ d ∈ S, constraintProjection p ι d ω = constraintProjection p ι d ω')
    {d} (hd : d ∈ Submodule.span (ZMod p) S) : constraintProjection p ι d ω = constraintProjection p ι d ω' := by
  show Finsupp.linearCombination (ZMod p) (fun l ↦ tensorFunctional p (ι l) ω) d = Finsupp.linearCombination (ZMod p) (fun l ↦ tensorFunctional p (ι l) ω') d
  exact LinearMap.eqOn_span' (fun x hx ↦ h x hx) hd

theorem partition_eq_of_subset_span_singleton {S : Set (DigitVector p)} {d} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : kernelPartitionFiltration W (digitEvaluationFamily ι S) = kernelPartitionFiltration W (constraintProjection p ι d) :=
  partitionFiltration_eq_of_mutual_factor (fun _ _ hω ↦ funext fun x ↦ linear_digit_agreement_of_mem_span (S := {d}) (by simp_all) (h x.2))
    fun _ _ hω ↦ congrFun hω ⟨d, hd⟩

open Finsupp in
theorem dual_apply_zero_of_support {φ : DigitCovector p} {d} (h : ∀ l ∈ d.support, φ (single l 1) = 0) :
    φ d = 0 := by
  rw [← sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  show φ (single l (d l)) = 0
  rw [← smul_single_one, map_smul, h l hl, _root_.smul_zero]

open Finsupp Finset in
/-- Adding a set of coordinates killed by the functional extends its kernel partition by the full partition on those coordinates. -/
theorem kernel_partition_union_of_annihilates {s t : Finset ℕ} {φ : DigitCovector p} (h : ∀ l ∈ t, φ (single l 1) = 0) :
    kernelPartitionFiltration W (digitEvaluationFamily ι (hyp (s ∪ t) φ)) = kernelPartitionFiltration W (commonRefinement (digitEvaluationFamily ι (hyp s φ)) (restrictDigitCoordinates (replicatedSupport p ι t))) := by
  apply partitionFiltration_eq_of_mutual_factor
  · intro ω ω' hω
    simp at hω
    funext ⟨d, hKernelVectorSupport, hFunctionalVanishes⟩
    have hsplit := filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l ↦ ¬ l ∈ s).support ⊆ t := fun l hl ↦ by
      rw [support_filter, mem_filter] at hl
      grind
    show constraintProjection p ι d ω = constraintProjection p ι d ω'
    rw [← hsplit, congrFun (hom_eval_add ι _ _) ω, congrFun (hom_eval_add ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, (by
      refine ⟨fun l hl ↦ by simp_all, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, dual_apply_zero_of_support fun l hl ↦ h l (hd₂ hl), add_zero, hFunctionalVanishes] at this)⟩)
      (linear_digit_eq_of_agree_on_support fun l hl ↦ (coord_partition_eq_iff_digits_eq ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp 
    refine ⟨funext fun ⟨d, hds, hFunctionalVanishes⟩ ↦ congrFun hω ⟨d, hds.trans subset_union_left, hFunctionalVanishes⟩,
      (coord_partition_eq_iff_digits_eq ι).2 fun l hl ↦ ?_⟩
    have := congrFun hω ⟨_, support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [digitEvaluationFamily, digit_linear_form_single_one] using this

theorem smul_hyperplane_realization (g : DigitRenamingGroup) (s : Finset ℕ) (φ : DigitCovector p) :
    g • finiteHyperplaneFiltration W ι s φ = kernelPartitionFiltration W (renameDigits g (digitEvaluationFamily ι (hyp s φ))) ⊞₂ g • digitSupportComplement W (replicatedSupport p ι s) := by
  rw [finiteHyperplaneFiltration, smul_box_eq, smul_partitionFiltration g ⟨_, kernel_evaluation_dependsOn_support s φ⟩]

theorem linear_digit_partition_supported {d : DigitVector p} {s : Finset ℕ} (h : d.support ⊆ s) :
    IsFixedOffCoordinates (replicatedSupport p ι s) (kernelPartitionFiltration W (constraintProjection p ι d)) := partition_supported_of_dependsOn (linear_digit_dependsOn_support h)

theorem kernel_partition_filtration_supported (s : Finset ℕ) (φ : DigitCovector p) :
    IsFixedOffCoordinates (replicatedSupport p ι s) (kernelPartitionFiltration W (digitEvaluationFamily ι (hyp s φ))) := partition_supported_of_dependsOn (kernel_evaluation_dependsOn_support s φ)

theorem digit_complement_supported (I : Finset RichIndex) : IsFixedOffCoordinates I (digitSupportComplement W I) :=
  realization_supported_of_input_support (IndexedPartitionFiltration.isSupported_negUnitStep le_top)

theorem digit_complement_replication_bound (I : Finset RichIndex) : IsNonpositiveOnFixedPoints (digitSupportComplement W I) := admissible_realization_replication_bound ⟨I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩

theorem finite_hyperplane_filtration_supported (s : Finset ℕ) (φ : DigitCovector p) : IsFixedOffCoordinates (replicatedSupport p ι s) (finiteHyperplaneFiltration W ι s φ) := by
  intro g I' hg hdis
  rw [finiteHyperplaneFiltration, smul_box_eq, kernel_partition_filtration_supported s φ g I' hg hdis, digit_complement_supported _ g I' hg hdis]

variable [W.IsDense]

theorem hyperplane_realization_replication_bound (s : Finset ℕ) (φ : DigitCovector p) : IsNonpositiveOnFixedPoints (finiteHyperplaneFiltration W ι s φ) := by
  set I := replicatedSupport p ι s
  have hI := (depends_on_iff_kernel_support.2 le_rfl : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex))
  simpa [finiteHyperplaneFiltration] using (replication_bound_box_either_opposite (partition_and_support_complement_opposite (W := W) I) ⟨partitionFiltration_replication_bound ⟨I, hI⟩, I, partition_supported_of_dependsOn hI⟩
    ⟨digit_complement_replication_bound I, I, digit_complement_supported I⟩ (partitionFiltration_replication_bound ⟨_, kernel_evaluation_dependsOn_support s φ⟩)
    (kernel_partition_filtration_supported s φ).pairwise_split 1).2

open Finset in
theorem hyperplane_eq_of_support_choices {s t : Finset ℕ} {φ : DigitCovector p} (hs : HasPrimeSupportInClosedInterval s φ) (ht : HasPrimeSupportInClosedInterval t φ) :
    finiteHyperplaneFiltration W ι s φ = finiteHyperplaneFiltration W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, HasPrimeSupportInClosedInterval s φ → finiteHyperplaneFiltration W ι (s ∪ t) φ = finiteHyperplaneFiltration W ι s φ := fun hs ↦ by
    rw [← union_sdiff_self_eq_union, finiteHyperplaneFiltration, finiteHyperplaneFiltration,
      kernel_partition_union_of_annihilates fun l hl ↦ hs l (mem_sdiff.1 hl).2, digit_coordinate_finset_union,
      partition_box_complement_union_eq (kernel_evaluation_dependsOn_support _ φ) (replicatedSupport_disjoint ι disjoint_sdiff)]
  rw [← key (t := t) hs, union_comm, key ht]

end SpecialFiberModel

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

namespace SpecialFiberModel

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {ι : ℕ ↪ ℕ}

theorem HasPrimeSupportInClosedInterval.mono {s t : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) (hst : s ⊆ t) :
    HasPrimeSupportInClosedInterval t φ := by grind [HasPrimeSupportInClosedInterval]

theorem eventually_dual_supported_range {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) :
    ∀ᶠ n in atTop, HasPrimeSupportInClosedInterval (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.2
  exact eventually_atTop.2 ⟨N, fun n hn l hl ↦ hN l (by grind)⟩

open Finset in
private theorem exists_initial_support_of_finite_support {s : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) :
    ∃ n, HasPrimeSupportInClosedInterval (range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl ↦
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hl))⟩

theorem HasPrimeSupportInClosedInterval.valid_of_supported_dual_ne_zero {s : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) (h₀ : φ ≠ 0) : IsFiniteNonzeroCovector p φ :=
  let ⟨n, hn⟩ := exists_initial_support_of_finite_support h
  ⟨h₀, eventually_atTop.2 ⟨n, fun m hm ↦ hn m (by simp_all)⟩⟩

theorem dual_coordinate_supported_singleton (l : ℕ) : HasPrimeSupportInClosedInterval {l} (coordinateCovector p l) := fun m hm ↦ by
  simp_all [coordinateCovector]

/-- This realizes the kernel filtration using the least initial segment supporting the functional. -/
def hyperplaneFiltration (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) (φ : DigitCovector p) : W.M.F :=
  finiteHyperplaneFiltration W ι (Finset.range (sInf {n | HasPrimeSupportInClosedInterval (Finset.range n) φ})) φ

theorem hyperplane_eq_finite_of_supported [W.IsDense] {s : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) :
    hyperplaneFiltration W ι φ = finiteHyperplaneFiltration W ι s φ := hyperplane_eq_of_support_choices (Nat.sInf_mem (exists_initial_support_of_finite_support h)) h

theorem hyperplaneFiltration_coordinate_dual [W.IsDense] (l : ℕ) : hyperplaneFiltration W ι (coordinateCovector p l) = digitSupportComplement W (replicatedSupport p ι {l}) := by
  have h0 : kernelPartitionFiltration W (digitEvaluationFamily ι (hyp {l} (coordinateCovector p l))) = kernelPartitionFiltration W (fun _ : DigitSampleSpace ↦ ()) := by
    refine partitionFiltration_eq_of_mutual_factor (fun ω ω' _ ↦ funext fun d ↦ ?_) fun _ _ _ ↦ rfl
    have hd : d.1 = 0 := Finsupp.ext fun m ↦ by
      by_cases hm : m = l
      · subst hm
        simpa [coordinateCovector] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h ↦ hm (by simpa using d.2.1 h)
    aesop
  rw [hyperplane_eq_finite_of_supported (dual_coordinate_supported_singleton l), finiteHyperplaneFiltration, h0, partitionFiltration_const, box_zero_left]

theorem basis_digit_partition_eq_singleton (l : ℕ) : kernelPartitionFiltration W (constraintProjection p ι (e p l)) = kernelPartitionFiltration W (restrictDigitCoordinates (replicatedSupport p ι {l})) := by
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ ?_) fun ω ω' h ↦ (coord_partition_eq_iff_digits_eq ι).2 fun m hm ↦ ?_
  · simpa [e, digit_linear_form_single_one] using (coord_partition_eq_iff_digits_eq ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, digit_linear_form_single_one] using h

def reindexSubspace (ι : ℕ ↪ ℕ) : finitaryDigitAutomorphisms p →* DigitRenamingGroup :=
  (asymptoticSlope p ι).comp (Subgroup.inclusion (show finitaryDigitAutomorphisms p ≤ finitaryLinearAutomorphismGroup (ZMod p) from fun _ h ↦ h))

theorem linear_digit_action_eq g (d : DigitVector p) : renameDigits (reindexSubspace ι g) (constraintProjection p ι d) = constraintProjection p ι (g.1 d) :=
  finitary_rename_digit_linear_form ι two_le_residue_prime _ d

def generated_subspace_action (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) : SubspaceSystemAction (finitaryDigitAutomorphisms p) W.M where
  hom := (W.act.pullbackTensorValuation (reindexSubspace ι)).hom
  one := (W.act.pullbackTensorValuation (reindexSubspace ι)).one
  mul := (W.act.pullbackTensorValuation (reindexSubspace ι)).mul
  subspaceRank g := W.subspace_action_preserves_rank (reindexSubspace ι g)

open Finset Finsupp in
theorem initial_support_preserved_by_action {g : finitaryLinearAutomorphismGroup (ZMod p)} {n : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) {d} (hd : HasInitialDigitSupport p n d) :
    HasInitialDigitSupport p n (g.1 d) := by
  have hle : supported (ZMod p) (ZMod p) (↑(range n) : Set ℕ) ≤
      (supported (ZMod p) (ZMod p) (↑(range n) : Set ℕ)).comap
        ((g : DigitVector p ≃ₗ[ZMod p] DigitVector p) : DigitVector p →ₗ[ZMod p] DigitVector p) := by
    nth_rw 1 [supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ ↦
      e ▸ coe_subset.2 (hg.2 l (mem_range.1 hl))
  bound

/-- Acting by a finitary automorphism on a hyperplane filtration transforms the functional by precomposition with its inverse. -/
theorem smul_hyperplaneFiltration_dual_action [W.IsDense] (g : finitaryDigitAutomorphisms p) {φ} (hφ : IsFiniteNonzeroCovector p φ) :
    reindexSubspace ι g • hyperplaneFiltration W ι φ = hyperplaneFiltration W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show finitaryDigitAutomorphisms p ≤ finitaryLinearAutomorphismGroup (ZMod p) from fun _ h ↦ h)
  obtain ⟨n, hg, hg', hn⟩ := ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (inc g)).and
    ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (inc g⁻¹)).and (eventually_dual_supported_range hφ))).exists
  have hn' : HasPrimeSupportInClosedInterval (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl ↦ by
    have hfix := hg'.1 l (by simp_all)
    aesop
  rw [hyperplane_eq_finite_of_supported hn, hyperplane_eq_finite_of_supported hn', smul_hyperplane_realization, finiteHyperplaneFiltration,
    smul_complement_of_supported_renaming (g := reindexSubspace ι g) (I := replicatedSupport p ι (Finset.range n)) (finitary_renaming_on_prefix_support ι two_le_residue_prime hg)]
  congr 1
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ funext fun d ↦ ?_) (fun ω ω' h ↦ funext fun d ↦ ?_)
  · have key := congrFun h ⟨g.1 d.1, initial_support_preserved_by_action hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (linear_digit_action_eq (ι := ι) g d.1)
    simp [digitEvaluationFamily, Function.comp] at key e ⊢
    simp_all
  · have key := congrFun h ⟨g.1.symm d.1, initial_support_preserved_by_action hg' d.2.1, d.2.2⟩
    have e := congrFun (linear_digit_action_eq (ι := ι) g (g.1.symm d.1))
    simp_all [digitEvaluationFamily]

theorem hyperplaneFiltration_smul_nonzero {c : ZMod p} (hc : c ≠ 0) (φ : DigitCovector p) : hyperplaneFiltration W ι (c • φ) = hyperplaneFiltration W ι φ := by
  have hs : {n | HasPrimeSupportInClosedInterval (Finset.range n) (c • φ)} = {n | HasPrimeSupportInClosedInterval (Finset.range n) φ} := by
    simp [HasPrimeSupportInClosedInterval, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s ↦ by simp_all [hyp]
  rw [hyperplaneFiltration, hyperplaneFiltration, hs, finiteHyperplaneFiltration, finiteHyperplaneFiltration, hh]

theorem uniform_linear_digit_of_ne_zero {d : DigitVector p} (hd : d ≠ 0) : IsLocallyUniform (constraintProjection p ι d) :=
  IsLocallyUniform.comp (uniform_digit_forms_of_linear_indep ι (fun _ : Unit ↦ d) (linearIndependent_unique_iff.2 hd))
    (equal_fiber_sizes_of_equiv (Equiv.funUnique Unit _))

theorem joint_uniform_of_independent_vectors {d d' : DigitVector p} (h : LinearIndependent (ZMod p) ![d, d']) :
    IsLocallyUniform (commonRefinement (constraintProjection p ι d) (constraintProjection p ι d')) :=
  IsLocallyUniform.comp (uniform_digit_forms_of_linear_indep ι ![d, d'] h) (equal_fiber_sizes_of_equiv (finTwoArrowEquiv _))

theorem linearIndependent_digit_basis_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst ↦ by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem partition_mul_nonzero_eq {c} (hc : c ≠ 0) (E : DigitSampleSpace → ZMod p) : kernelPartitionFiltration W (fun ω ↦ c * E ω) = kernelPartitionFiltration W E :=
  partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ by simp_all) fun _ _ h ↦ mul_left_cancel₀ hc h

theorem partition_linear_digit_add_box {d d' : DigitVector p} (h : LinearIndependent (ZMod p) ![d, d']) :
    kernelPartitionFiltration W (constraintProjection p ι (d + d')) ⊞₂ kernelPartitionFiltration W (constraintProjection p ι d') =
      kernelPartitionFiltration W (constraintProjection p ι d) ⊞₂ kernelPartitionFiltration W (constraintProjection p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_of_independent_vectors (ι := ι) h')).2.2).1,
    ← (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_of_independent_vectors (ι := ι) h)).2.2).1]
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' e ↦ ?_) (fun ω ω' e ↦ ?_) <;>
    simp only [commonRefinement, Prod.mk.injEq, hom_eval_add] at e ⊢
  · simp_all
  aesop

variable [W.IsDense]

/-- A functional supported on two coordinates has filtration equal to the line of a kernel generator convolved with the coordinate complement. -/
theorem hyperplane_eq_line_box_complement {φ : DigitCovector p} (hφ : HasPrimeSupportInClosedInterval {0, 1} φ) {d : DigitVector p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    hyperplaneFiltration W ι φ = kernelPartitionFiltration W (constraintProjection p ι d) ⊞₂ digitSupportComplement W (replicatedSupport p ι {0, 1}) := by
  rw [hyperplane_eq_finite_of_supported hφ, finiteHyperplaneFiltration, partition_eq_of_subset_span_singleton hd (by
    intro d' hd'
    have hUniformFamilyEstimate : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h ↦ by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← hUniformFamilyEstimate]
                                             exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans hUniformFamilyEstimate.symm⟩)]

omit [W.IsDense] in
private theorem box_interchange_of_pairing_representers {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : MetricCone.FlatLocus n n' x)
    (hy : MetricCone.FlatLocus n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← FlatLocus.box_assoc_on_compatible_points h (hx.box h (mem_flat_locus_of_box_eq_zero h)) hy, cone_box_comm (x ⊞₂ n) y,
    ← FlatLocus.box_assoc_on_compatible_points h hy hx, cone_box_comm y x]

open Finsupp Finset in
theorem dual_basis_add_box_eq : hyperplaneFiltration W ι (coordinateCovector p 0 + coordinateCovector p 1) ⊞₂ hyperplaneFiltration W ι (coordinateCovector p 1) =
    hyperplaneFiltration W ι (coordinateCovector p 0) ⊞₂ hyperplaneFiltration W ι (coordinateCovector p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := support_single_subset.trans (by simp)
  have partialInput : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    support_add.trans (union_subset (support_smul.trans s1) s0)
  have hB := hyperplane_eq_line_box_complement (W := W) (ι := ι) (d := e p 0) ((dual_coordinate_supported_singleton 1).mono (by simp))
    ⟨s0, by simp⟩ fun a b h ↦ ⟨a, by simp_all⟩
  have hC := hyperplane_eq_line_box_complement (W := W) (ι := ι) (d := e p 1) ((dual_coordinate_supported_singleton 0).mono (by simp))
    ⟨s1, by simp⟩ fun a b h ↦ ⟨b, by simp_all⟩
  have opposite_pairs := partition_and_support_complement_opposite (W := W) (replicatedSupport p ι {0, 1})
  have h := (cone_box_comm _ _).trans opposite_pairs
  have par := fun {y : W.M.F} (hy : IsFixedOffCoordinates (replicatedSupport p ι {0, 1}) y) ↦
    MetricCone.FlatLocus.symm ((opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 hy.pairwise_split)
  rw [(hyperplane_eq_line_box_complement (W := W) (ι := ι) (φ := coordinateCovector p 0 + coordinateCovector p 1) (fun l hl ↦ by
      simp at hl
      simp [coordinateCovector, Ne.symm hl.1, Ne.symm hl.2]) ⟨partialInput, by simp⟩ fun a b h ↦ ⟨a, by
      simp at h
      rw [show b = -a by grind]
      module⟩), hB, hC, box_interchange_of_pairing_representers h (par (linear_digit_partition_supported partialInput)) (par (linear_digit_partition_supported s0)),
    box_interchange_of_pairing_representers h (par (linear_digit_partition_supported s1)) (par (linear_digit_partition_supported s0)),
    partition_linear_digit_add_box (by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 linearIndependent_digit_basis_pair), digit_linear_form_smul, partition_mul_nonzero_eq (neg_ne_zero.2 one_ne_zero)]

def linearProductPullback (W : PrimeFiberFilteredSystem p) [W.IsDense] (ι : ℕ ↪ ℕ) : ProjectiveDigitRealization (generated_subspace_action W ι) where
  F d := kernelPartitionFiltration W (constraintProjection p ι d)
  H := hyperplaneFiltration W ι
  vector_equivariant g d _ := by
    show reindexSubspace ι g • kernelPartitionFiltration W (constraintProjection p ι d) = _
    rw [smul_partitionFiltration _ (linear_digit_variable_local d), linear_digit_action_eq]
  covector_equivariant g _ hφ := smul_hyperplaneFiltration_dual_action g hφ
  vector_smul_invariant c d hc := by rw [digit_linear_form_smul, partition_mul_nonzero_eq hc]
  covector_smul_invariant _ φ hc := hyperplaneFiltration_smul_nonzero hc φ
  mean := (partitionFiltration_replication_bound (linear_digit_variable_local _)).slopeMoment
  opposite_pairs := by
    rw [basis_digit_partition_eq_singleton, hyperplaneFiltration_coordinate_dual]
    exact partition_and_support_complement_opposite _
  basis_vector_pairing_zero := (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_of_independent_vectors linearIndependent_digit_basis_pair)).2.2).2
  basis_vector_dual_pairing_zero := by
    rw [hyperplaneFiltration_coordinate_dual]
    exact pairing_eq_zero_of_disjoint_support (replicatedSupport_disjoint ι (by simp)) (partitionFiltration_replication_bound (linear_digit_variable_local _))
      (linear_digit_partition_supported Finsupp.support_single_subset) (digit_complement_supported _)
  basis_dual_pairing_zero := by
    rw [hyperplaneFiltration_coordinate_dual, hyperplaneFiltration_coordinate_dual]
    exact pairing_eq_zero_of_disjoint_support (replicatedSupport_disjoint ι (by simp)) (digit_complement_replication_bound _) (digit_complement_supported _) (digit_complement_supported _)
  vector_basis_shear_box := partition_linear_digit_add_box linearIndependent_digit_basis_pair
  dual_basis_shear_box := dual_basis_add_box_eq

end SpecialFiberModel

namespace SpecialFiberModel
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {ι ι' : ℕ ↪ ℕ}

theorem hom_eval_eq_coeff_sum {n : ℕ} {d} (hd : HasInitialDigitSupport p n d) :
    constraintProjection p ι d = fun ω ↦ ∑ α : Fin n, d α * tensorFunctional p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem eventually_initial_digit_support d : ∀ᶠ n in atTop, HasInitialDigitSupport p n d :=
  ((eventually_all_finset _).2 fun l _ ↦ eventually_gt_atTop l).mono fun _ h l hl ↦
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem digit_support_disjoint_of_not_mem {s : Finset ℕ} {I : Finset RichIndex} (h : ∀ l ∈ s, digitCoordinate p (ι l) ∉ I) :
    Disjoint (replicatedSupport p ι s) I :=
  by simpa [replicatedSupport, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem eventually_digit_coord_not_mem (ι : ℕ ↪ ℕ) (I : Finset RichIndex) : ∀ᶠ l in atTop, digitCoordinate p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l ↦ digitCoordinate p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
open Finset Fin in
/-- A jointly uniform finite frame can be aligned with the canonical digit combinations and their complement using one action. -/
theorem exists_action_align_digit_frame (ι : ℕ ↪ ℕ) {n : ℕ} {B : DigitBlock} {E : Fin n → DigitSampleSpace → ZMod p}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) (hB : B.Is fun ω α ↦ E α ω) : ∃ g : DigitRenamingGroup,
      (∀ d, HasInitialDigitSupport p n d → renameDigits g (constraintProjection p ι d) = fun ω ↦ ∑ α : Fin n, d α * E α ω) ∧
        g • digitSupportComplement W (replicatedSupport p ι (range n)) = B.negateInput W := by
  obtain ⟨g, hg, offBlockSetoid⟩ := DigitBlock.exists_rename_modular_digits_to_block two_le_residue_prime hB hE (valEmbedding.trans ι)
  refine ⟨g, fun d hd ↦ ?_, ?_⟩
  · rw [hom_eval_eq_coeff_sum hd]
    funext ω
    exact sum_congr rfl fun α _ ↦ congrArg (d α * ·) (congrFun (hg α) ω)
  · have : replicatedSupport p ι (range n) =
        univ.image fun α : Fin n ↦ digitCoordinate p (valEmbedding.trans ι α) := by
      ext
      simp [replicatedSupport, exists_iff]
    rw [this]
    exact DigitBlock.block_complement_eq_of_support_eq offBlockSetoid
theorem isDigitWeight_one : IsDigitWeight p 1 := IsDigitWeight.const 1
variable [W.IsDense]
def profile_representation (W : PrimeFiberFilteredSystem p) [W.IsDense] (ι : ℕ ↪ ℕ) : DigitFiltrationModel p W.M where
  M₀ := W.M
  mass := W.mass
  a := generated_subspace_action W ι
  X := linearProductPullback W ι
  B := (nonempty_projective_system_decomp W.mass (linearProductPullback W ι)).some
  φ := SubspaceSystem.Hom.identityHom _
  subspaceRank _ _ _ := rfl
theorem model_F_one_eq_digit_partition {d : DigitVector p} (hd : d ≠ 0) : (profile_representation W ι).F 1 d = kernelPartitionFiltration W (constraintProjection p ι d) :=
  DigitFiltrationModel.F_one_eq_base_image _ hd
theorem model_H_one_eq_finite_hyperplane {φ : DigitCovector p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : HasPrimeSupportInClosedInterval s φ) :
    (profile_representation W ι).H 1 φ = finiteHyperplaneFiltration W ι s φ :=
  (DigitFiltrationModel.H_one_eq_base_image _ (hs.valid_of_supported_dual_ne_zero h₀)).trans (hyperplane_eq_finite_of_supported hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
include hγ
theorem smul_model_F_eq (g : finitaryDigitAutomorphisms p) {d} (hd : d ≠ 0) :
    reindexSubspace ι g • (profile_representation W ι).F γ d = (profile_representation W ι).F γ (g.1 d) := by
  unfold DigitFiltrationModel.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((profile_representation W ι).B.filtrationEntropyProfile ⟨γ, hγ⟩).vector_equivariant g d hd
open Finset Finsupp in
theorem model_F_fixed_by_digit_stabilizer {d₀ : DigitVector p} (h₀ : d₀ ≠ 0) : IsFixedOverVariable (constraintProjection p ι d₀) ((profile_representation W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, eventually_preserved_condition⟩ :=
    ((eventually_initial_digit_support d₀).and (eventually_forall_ge_atTop.2 (eventually_digit_coord_not_mem ι I))).exists
  refine DigitFiltrationModel.F_mem_of_initial_support _ (is_fiber_cone_common_fixed {g}) i d₀ h₀ hi (fun c d hd hd' ↦ ?_)
    (fun φ hφ hFunctionalVanishingPrefix ↦ ?_) hγ g (Set.mem_singleton g)
  · rintro g rfl
    rw [model_F_one_eq_digit_partition (by
      obtain ⟨l, hl⟩ := support_nonempty_iff.2 hd
      intro h
      exact mem_support_iff.1 hl (by simpa [(notMem_support_iff.1 fun h ↦
        (mem_range.1 (hi h)).not_ge (hd' l hl))] using DFunLike.congr_fun h l)), smul_partitionFiltration _ (linear_digit_variable_local _)]
    have hDigitEquivarianceCondition := fun ω ↦
      linear_digit_eq_of_agree_on_support fun l hl ↦ modular_digit_eq_iff_coordinate_eq.2 (congrFun (hI.renaming_inv.1 ω) ⟨_, eventually_preserved_condition l (hd' l hl)⟩)
    refine congrArg (kernelPartitionFiltration W) (funext fun ω ↦ ?_)
    have h₁ := congrFun hg ω
    simp only [hom_eval_add, digit_linear_form_smul] at h₁ ⊢
    simp_all
  · obtain ⟨n, hn⟩ := (eventually_dual_supported_range hφ).exists
    rintro g rfl
    rw [model_H_one_eq_finite_hyperplane hφ.1 (fun l hl ↦ (lt_or_ge l i).elim (hFunctionalVanishingPrefix l) fun h ↦
      hn l fun h' ↦ hl (mem_Ico.2 ⟨h, mem_range.1 h'⟩))]
    exact finite_hyperplane_filtration_supported _ φ g I hI
      (digit_support_disjoint_of_not_mem fun l hl ↦ eventually_preserved_condition l (mem_Ico.1 hl).1)
omit hγ in
/-- Two digit embeddings admit a sequence of actions that eventually align each digit variable and converge on its weighted filtration. -/
theorem exists_actions_tendsto_digit_models (W : PrimeFiberFilteredSystem p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → DigitRenamingGroup,
    (∀ d, ∀ᶠ n in atTop, renameDigits (g n) (constraintProjection p ι d) = constraintProjection p ι' d) ∧ ∀ γ, IsDigitWeight p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n ↦ g n • (profile_representation W ι).F γ d) atTop (𝓝 ((profile_representation W ι').F γ d)) := by
  have hB : ∀ n, (DigitBlock.replicatedSupport (replicatedSupport p ι' (Finset.range n))).Is
      fun ω (α : Fin n) ↦ tensorFunctional p (ι' α) ω := fun n ↦ by
      show Setoid.ker _ = coordPartition (replicatedSupport p ι' (Finset.range n))
      rw [← ker_restrict_digit_coordinates]
      refine Setoid.ext fun ω ω' ↦ ?_
      rw [Setoid.ker_def, Setoid.ker_def, coord_partition_eq_iff_digits_eq, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n ↦ exists_action_align_digit_frame (W := W) (E := fun α ω ↦ tensorFunctional p (ι' α) ω) ι
    (uniform_of_distinct_digit_coordinates two_le_residue_prime (Fin.valEmbedding.trans ι')) (hB n)
  have lim := fun d ↦
    (eventually_initial_digit_support d).mono fun n hn ↦ (hg n d hn).trans (hom_eval_eq_coeff_sum hn).symm
  refine ⟨g, lim, fun γ hγ d hd ↦ ((profile_representation W ι).profile_pair_mem_closed_conv_cone (profile_representation W ι') (is_pair_fiber_cone_action_limit g) 1 0
    (fun d hd ↦ ?_) (fun φ hφ _ ↦ ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h ↦ hd (by grind [HasInitialDigitSupport])
    show Tendsto (fun n ↦ g n • (profile_representation W ι).F 1 d) atTop (𝓝 ((profile_representation W ι').F 1 d))
    rw [model_F_one_eq_digit_partition hd, model_F_one_eq_digit_partition hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn ↦ ?_)
    beta_reduce
    rw [smul_partitionFiltration _ (linear_digit_variable_local d), hn]
  · show Tendsto (fun n ↦ g n • (profile_representation W ι).H 1 φ) atTop (𝓝 ((profile_representation W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((eventually_dual_supported_range hφ).mono fun n hn ↦ ?_)
    beta_reduce
    rw [model_H_one_eq_finite_hyperplane hφ.1 hn, model_H_one_eq_finite_hyperplane hφ.1 hn, smul_hyperplane_realization, (hneg n).trans (one_smul _ _), finiteHyperplaneFiltration]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (hom_eval_eq_coeff_sum d.2.1).symm) ω).symm
open DigitFiltrationModel in
omit hγ in
theorem digitModel_measure_eq_of_embeddings (W : PrimeFiberFilteredSystem p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (profile_representation W ι).m = (profile_representation W ι').m := by
  obtain ⟨g, hg, -⟩ := exists_actions_tendsto_digit_models W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v ↦ hg (projectiveDigitVector v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → renameDigits (g n) (constraintProjection p ι x) = constraintProjection p ι' x →
      (profile_representation W ι').F 1 x = g n • (profile_representation W ι).F 1 x := fun x h0 hx ↦ by
    rw [model_F_one_eq_digit_partition h0, model_F_one_eq_digit_partition h0, smul_partitionFiltration _ (linear_digit_variable_local x), hx]
  have line : ∀ v, projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projectiveDigitVector v := by aesop
  refine measure_eq_of_fiber_norm_sq_le _ _ ?_ fun l ↦ le_of_eq ?_
  · have h := (profile_representation W ι').vector_pairing_eq_basis_pairing isDigitWeight_one isDigitWeight_one (digit_basis_vector_ne_zero 0)
    rw [move _ (digit_basis_vector_ne_zero 0) h₀, pairing_smul_eq, vector_pairing_eq_basis_pairing _ isDigitWeight_one isDigitWeight_one (digit_basis_vector_ne_zero 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by aesop)
  · simp [fiberNormSq, line, radialNorm]
    rw [← _root_.dist_smul (g n) _ 0, digit_smul_zero, smul_fiber_eq_fiber_smul]
    simp [move _ (projective_vector_ne_zero _) (hn _), smul_comm (g n) l]
/-- Weighted line filtrations from different embeddings are transport realizations of the same fundamental weighted digit. -/
theorem F_eq_transport_from_base_digit (ι ι' : ℕ ↪ ℕ) {d} (hd : d ≠ 0) :
    (profile_representation W ι').F γ d = extendOnVariableOrbit (constraintProjection p ι (e p 0)) ((profile_representation W ι).F γ (e p 0)) (constraintProjection p ι' d) := by
  obtain ⟨φ, hφ, hφh⟩ := exists_finite_biorthogonal_covectors ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨h, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d] φ hφ hφh
  have h_eq : h.1 (e p 0) = d := by aesop
  subst h_eq
  obtain ⟨g, hg, lim⟩ := exists_actions_tendsto_digit_models W ι ι'
  have fix := model_F_fixed_by_digit_stabilizer (W := W) (ι := ι) hγ (digit_basis_vector_ne_zero 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (profile_representation W ι').F γ (e p 0) = g n • (profile_representation W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (digit_basis_vector_ne_zero 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← orbit_extension_apply_on_orbit fix, ← orbit_extension_apply_on_orbit fix, hm, hn]
  rw [← linear_digit_action_eq h (e p 0), ← hn, ← smul_model_F_eq hγ h (digit_basis_vector_ne_zero 0), eq, smul_smul]
  exact (orbit_extension_apply_on_orbit fix _).symm
end SpecialFiberModel

end Shukta.DigitFiltrations
end
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space SpecialFiberModel

variable {p : ℕ} [Fact p.Prime]

/-- This packages a common digit measure, equivariant single-digit filtrations, and compatible line and hyperplane models for every embedding. -/
structure SingleDigitFiltrationSystem (W : PrimeFiberFilteredSystem p) where
  specialFiberSingleDigitFiltration : (ℝ → ℝ≥0) → (DigitSampleSpace → ZMod p) → W.M.F
  eqv : ∀ γ, IsDigitWeight p γ → Eqv (specialFiberSingleDigitFiltration γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → DigitFiltrationModel p W.M
  model_measure_eq : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, IsDigitWeight p γ → d ≠ 0 → (B ι).F γ d = specialFiberSingleDigitFiltration γ (constraintProjection p ι d)
  one : ∀ e, IsLocallyUniform e → specialFiberSingleDigitFiltration 1 e = kernelPartitionFiltration W e
  H_one_eq_initial_kernel_box_complement : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = kernelPartitionFiltration W (initialKernelEvaluation ι i φ) ⊞₂ digitSupportComplement W (prefixDigitCoordinates p ι i)

variable {W : PrimeFiberFilteredSystem p}

open Finsupp DigitProbabilityLemmas

private theorem exists_action_of_uniform_base_digit {E : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform E) :
    ∃ g : DigitRenamingGroup, renameDigits g (constraintProjection p (.refl ℕ) (e p 0)) = E := by
  have hu := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  exact conj' hu.1 hE.1 (same_law_of_locally_uniform hu hE)

private theorem single_digit_eq_moved_model_F (D : SingleDigitFiltrationSystem W) {γ} (hγ : IsDigitWeight p γ)
    {ι : ℕ ↪ ℕ} {d : DigitVector p} (hd : d ≠ 0) {g : DigitRenamingGroup} {E}
    (hE : renameDigits g (constraintProjection p ι d) = E) :
    ((D.B ι).move g).F γ d = D.specialFiberSingleDigitFiltration γ E := by
  rw [← hE, DigitFiltrationModel.stepFiltration_move_eq, D.link ι γ d hγ hd,
    D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero hd)]

private theorem digit_orthogonal_of_disjoint_embedding [FilteredSubspaceSystem.IsDense W] (D : SingleDigitFiltrationSystem W) {ι : ℕ ↪ ℕ} {I : Finset RichIndex}
    (hι : ∀ l, digitCoordinate p (ι l) ∉ I) {y : W.M.F} (hy : IsFixedOffCoordinates I y) : (D.B ι).IsDigitOrthogonal y := by
  have hdis {s : Finset ℕ} := digit_support_disjoint_of_not_mem (s := s) (fun l _ ↦ hι l)
  refine (D.B ι).digit_orthogonal_of_pairing_nonneg ?_ ?_
  · intro d hd
    rw [D.link ι 1 d isDigitWeight_one hd, D.one _ (uniform_linear_digit_of_ne_zero hd), cone_pairing_comm]
    exact (pairing_eq_zero_of_disjoint_support hdis
      (partitionFiltration_replication_bound (linear_digit_variable_local d)) (linear_digit_partition_supported subset_rfl) hy).ge
  · intro φ hφ
    rcases eventually_atTop.1 hφ.2 with ⟨i, hi⟩
    rw [D.H_one_eq_initial_kernel_box_complement ι φ i hi hφ.1, cone_pairing_comm]
    exact (pairing_eq_zero_of_disjoint_support hdis
      (hyperplane_realization_replication_bound (Finset.range i) φ) (finite_hyperplane_filtration_supported _ _) hy).ge

private theorem model_of_uniform_digit (D : SingleDigitFiltrationSystem W)
    {E : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform E) :
    ∃ A : DigitFiltrationModel p W.M, A.m = D.m ∧
      ∀ {w}, IsDigitWeight p w → D.specialFiberSingleDigitFiltration w E = A.F w (e p 0) := by
  obtain ⟨g, hg⟩ := exists_action_of_uniform_base_digit hE
  exact ⟨(D.B (.refl ℕ)).move g, D.model_measure_eq _, fun hw ↦
    (single_digit_eq_moved_model_F D hw (digit_basis_vector_ne_zero 0) hg).symm⟩

private theorem digit_orthogonal_of_global_fixed [W.IsDense] (D : SingleDigitFiltrationSystem W)
    {y} (hy : IsGloballyDigitFixed y) : (D.B (.refl ℕ)).IsDigitOrthogonal y :=
  digit_orthogonal_of_disjoint_embedding D (I := ∅) (by simp) fun g _ _ _ ↦ hy g

/-- A dense prime-fiber system admits the compatible single-digit filtrations and common measure. -/
theorem exists_uniform_digit_model [W.IsDense] : Nonempty (SingleDigitFiltrationSystem W) := by
  let i := Function.Embedding.refl ℕ
  let B := profile_representation W i
  let d := e p 0
  have hd := digit_basis_vector_ne_zero (p := p) 0
  have hu := uniform_linear_digit_of_ne_zero (ι := i) hd
  have fix γ (hγ : IsDigitWeight p γ) := model_F_fixed_by_digit_stabilizer (W := W) (ι := i) hγ hd
  refine ⟨⟨fun γ ↦ extendOnVariableOrbit (constraintProjection p i d) (B.F γ d),
    fun γ hγ ↦ (orbit_extension_equivariant_of_uniform hu (fix γ hγ)).1, B.m,
    profile_representation W, fun j ↦ digitModel_measure_eq_of_embeddings W j i,
    fun j _ _ hγ ↦ F_eq_transport_from_base_digit hγ i j, ?_,
    fun _ _ _ hφ h ↦ model_H_one_eq_finite_hyperplane h (dual_supported_range_iff_tail_zero.2 hφ)⟩⟩
  intro E hE
  rcases exists_action_of_uniform_base_digit hE with ⟨g, rfl⟩
  erw [orbit_extension_apply_on_orbit (fix 1 isDigitWeight_one), model_F_one_eq_digit_partition hd, smul_partitionFiltration g hu.1]

namespace SingleDigitFiltrationSystem

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
  {e e' : DigitSampleSpace → ZMod p}

include hγ

theorem smul (he : IsLocallyUniform e) (c : ℝ≥0) : D.specialFiberSingleDigitFiltration (c • γ) e = c • D.specialFiberSingleDigitFiltration γ e := by
  obtain ⟨A, _, S⟩ := model_of_uniform_digit D he
  rw [S (hγ.smul c), S hγ, A.vector_smul_invariant hγ c (digit_basis_vector_ne_zero 0)]

section Two

include hγ'

theorem add (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration (γ + γ') e = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ' e := by
  obtain ⟨A, _, S⟩ := model_of_uniform_digit D he
  rw [S (hγ.add hγ'), S hγ, S hγ',
    A.F_add_weight_eq_box hγ hγ' (digit_basis_vector_ne_zero 0)]

theorem cone_pairing_eq_joint_moment (he : IsLocallyUniform e) : conePairing (D.specialFiberSingleDigitFiltration γ e) (D.specialFiberSingleDigitFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨A, hm, S⟩ := model_of_uniform_digit D he
  rw [S hγ, S hγ', A.vector_pairing_eq_basis_pairing hγ hγ' (digit_basis_vector_ne_zero 0), hm]

theorem congr (he : IsLocallyUniform e) (h : γ =ᵐ[D.m] γ') : D.specialFiberSingleDigitFiltration γ e = D.specialFiberSingleDigitFiltration γ' e := by
  obtain ⟨A, hm, S⟩ := model_of_uniform_digit D he
  rw [S hγ, S hγ',
    A.F_congr_on_measure_support hγ hγ' (hm.symm ▸ h) (digit_basis_vector_ne_zero 0)]

end Two

omit hγ

theorem inducedConstruction (he : IsLocallyUniform e) : D.specialFiberSingleDigitFiltration 0 e = 0 := by
  simpa only [zero_smul, zero_smul'] using D.smul isDigitWeight_one he 0

/-- The digit measure is finite, supported on the prime interval, and has real mass equal to the logarithm of the prime. -/
theorem digit_measure_finite_support_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have hm := D.model_measure_eq (.refl ℕ)
  refine ⟨hm ▸ inferInstance, hm ▸ (D.B _).measure_compl_digit_interval, ?_⟩
  have hU := uniform_linear_digit_of_ne_zero (ι := .refl ℕ) (digit_basis_vector_ne_zero (p := p) 0)
  simpa [D.one _ hU, cone_pairing_self, norm_sq_partitionFiltration hU.1, hU.H, integral_const] using
    (D.cone_pairing_eq_joint_moment isDigitWeight_one isDigitWeight_one hU).symm

include hγ

theorem is_equivariant_replication_family : IsEquivariantReplicationFamily (D.specialFiberSingleDigitFiltration γ) := by
  refine ⟨D.eqv γ hγ, ?_⟩
  intro E hE
  obtain ⟨g, rfl⟩ := exists_action_of_uniform_base_digit hE
  have hd := digit_basis_vector_ne_zero (p := p) 0
  rw [← D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero hd), ← D.link _ γ _ hγ hd]
  apply IsNonpositiveOnFixedPoints.g
  intro y hy
  rw [cone_pairing_comm, ((digit_orthogonal_of_global_fixed D hy).filtrationEntropyProfile hγ).1 _ hd]

theorem toActionUnit (he : IsLocallyUniform e) {c : ZMod p} (hc : c ≠ 0) : D.specialFiberSingleDigitFiltration γ (fun ω => c * e ω) = D.specialFiberSingleDigitFiltration γ e := by
  rcases exists_action_of_uniform_base_digit he with ⟨g, rfl⟩
  have hd := digit_basis_vector_ne_zero (p := p) 0
  exact (single_digit_eq_moved_model_F D hγ (smul_ne_zero hc hd)
    (congrArg (renameDigits g) (digit_linear_form_smul (.refl ℕ) c _))).symm.trans
    ((DigitFiltrationModel.F_smul_vector_of_ne_zero _ hγ hc _).trans
      (single_digit_eq_moved_model_F D hγ hd rfl))

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.specialFiberSingleDigitFiltration γ) (D.specialFiberSingleDigitFiltration γ') := by
  let P := constraintProjection p (.refl ℕ)
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  have hLI := linearIndependent_digit_basis_pair (p := p)
  have hab : a + b ≠ 0 := (LinearIndependent.pair_add_left_iff.2 hLI).ne_zero (0 : Fin 2)
  have hadd : P (a + b) = fun ω ↦ P a ω + P b ω := hom_eval_add _ _ _
  have hu := joint_uniform_of_independent_vectors (ι := .refl ℕ) hLI
  obtain ⟨ua, ub, hi⟩ := locally_uniform_pair_iff.1 hu
  have hf := D.is_equivariant_replication_family hγ
  intro A B hAB
  obtain ⟨g, rfl, rfl⟩ := exists_rename_pair_of_same_law hu.1 hAB.1 (same_law_of_locally_uniform hu hAB)
  have hg : renameDigits g (P (a + b)) = fun ω ↦ renameDigits g (P a) ω + renameDigits g (P b) ω :=
    congrArg (renameDigits g) hadd
  rw [← hg, ← hf.eqv g _ (uniform_linear_digit_of_ne_zero hab), ← hf.eqv g _ ua, ← D.eqv _ hγ' g _ ub,
    ← smul_box_eq, ← smul_box_eq]
  congr 1
  have hr := hγ'.subtractProfiles hγ.1
  have assoc {E} (u : IsLocallyUniform E) (i : Indep E (P b)) :=
    (box_dist_assoc_of_indep i (hf.replication_bound _ u) (hf.eqv.idempotent_fixes_image u)
      (hf.eqv.idempotent_fixes_image ub) ((D.eqv _ hr).idempotent_fixes_image ub)).2
  have hu' := StabilizerProjection.shift ua hi id
  rw [← D.congr (hγ.add hr) hγ' ub
    ((ProjectiveDigit.ae_mem_fundamental_interval D.digit_measure_finite_support_mass.2.1).mono
      fun μ hm ↦ add_tsub_cancel_of_le (h μ hm)), D.add hγ hr ub]
  dsimp [P, a, b] at hadd assoc hu' ⊢
  rw [hadd, assoc hu'.1 hu'.2, assoc ua hi, ← hadd]
  congr 1
  have hF d hd := D.link (.refl ℕ) γ d hγ hd
  rw [← hF _ hab, ← hF _ (digit_basis_vector_ne_zero 0), ← hF _ (digit_basis_vector_ne_zero 1)]
  exact (D.B _).vector_basis_shear_box hγ hLI

end Two

theorem le_scaled_partition_of_weight_le {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.specialFiberSingleDigitFiltration γ) fun e => ϱ • kernelPartitionFiltration W e := by
  intro A B hAB
  have hb := (locally_uniform_pair_iff.1 hAB).2.1
  simpa only [D.smul isDigitWeight_one hb, D.one _ hb] using
    D.le hγ (isDigitWeight_one.smul ϱ) (fun μ hm ↦ by simp_all) _ _ hAB

omit hγ

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ γ α, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsDigitWeight p (γ α)) ∧ x = finsetBoxFold Finset.univ fun α => D.specialFiberSingleDigitFiltration (γ α) (E α) := by
  rcases locally_uniform_pi_iff.1 hE with ⟨hu, hi⟩
  obtain ⟨hm, hs, -⟩ := D.digit_measure_finite_support_mass
  let F i w := D.specialFiberSingleDigitFiltration w (E i)
  have hz i := D.inducedConstruction (hu i)
  let v (w : σ → _) i := F i (w i)
  let S w := finsetBoxFold .univ (v w)
  let P (w : σ → _) := ∀ i, IsDigitWeight p (w i)
  let C i := {x | ∃ w, IsDigitWeight p w ∧ x = F i w}
  have hc i : IsBoxCone (C i) :=
    ⟨⟨0, IsDigitWeight.const 0, (hz i).symm⟩,
      by rintro c _ ⟨w, hw, rfl⟩
         exact ⟨_, hw.smul c, (D.smul hw (hu i) c).symm⟩,
      by rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
         exact ⟨_, hw.add hw', (D.add hw hw' (hu i)).symm⟩⟩
  have prod {w w'} (hw : P w) (hw' : P w') := by
    obtain ⟨hn, -, hp, hb⟩ := finset_box_independent_cones hi (DigitProbability.indep_const_of_local hE.1) hc
      (by
        rintro i _ ⟨w, hw, rfl⟩
        have h := D.is_equivariant_replication_family hw
        exact ⟨h.replication_bound _ (hu i), h.eqv.idempotent_fixes_image (hu i)⟩)
      (x := v w) (x' := v w') (fun i ↦ ⟨_, hw i, rfl⟩) (fun i ↦ ⟨_, hw' i, rfl⟩) (y := 0) (y' := 0)
      (fun g _ ↦ digit_smul_zero g) fun g _ ↦ digit_smul_zero g
    have h : _ = S (w + w') :=
      hb.trans (congrArg _ (funext fun i ↦ (D.add (hw i) (hw' i) (hu i)).symm))
    exact And.intro hn (And.intro (by simpa using hp) h)
  refine ⟨{x | ∃ w, P w ∧ x = S w}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ h ↦ h⟩
  · exact ⟨0, fun _ ↦ .const 0, (finset_box_fold_eq_zero fun i _ ↦ hz i).symm⟩
  · rintro c _ ⟨w, hw, rfl⟩
    exact ⟨c • w, fun i ↦ (hw i).smul c, (smul_box_fold_finset ..).trans
      (congrArg _ (funext fun i ↦ (D.smul (hw i) (hu i) c).symm))⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    exact ⟨w + w', fun i ↦ (hw i).add (hw' i), (prod hw hw').2.2⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ _ ⟨z, hz, rfl⟩
    have ha : P (w + w') := fun i ↦ (hw i).add (hw' i)
    rw [(prod hw hw').2.2, (prod hz ha).2.1, (prod hz hw).2.1, (prod hz hw').2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have H {f} (h : IsDigitWeight p f) := D.cone_pairing_eq_joint_moment (hz i) h (hu i)
    dsimp [v]
    rw [H ((hw i).add (hw' i)), H (hw i), H (hw' i)]
    simpa [mul_add] using
      (integral_add (ProjectiveDigit.integrable_slope_product (hz i) (hw i) hs)
        (ProjectiveDigit.integrable_slope_product (hz i) (hw' i) hs))
  · intro γ a hγ
    let w i := if i = a then γ else 0
    refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [hγ, .const 0], ?_⟩
    have h := (two_generator_cone_is_additive (v w a) 0).finset_box_fold_eq_of_unique_nonzero
      (Finset.mem_univ a) ⟨1, 0, by simp⟩
      (fun i _ hi ↦ show v w i = 0 by simp [v, w, hi, F, hz i])
    simpa [v, w, S] using h.symm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨(prod hw hw).1, (fixed_over_variable_is_closed_cone _).1.finsetBoxFold
      (fun i _ ↦ ((D.eqv _ (hw i)).idempotent_fixes_image (hu i)).mono fun _ _ h ↦ congrFun h i)⟩

/-- A uniform finite frame has a model realizing its weighted lines and unit-weight hyperplanes, with weighted hyperplanes supported and replication bounded. -/
theorem exists_digitModel_of_uniform_frame {n : ℕ} {B : DigitBlock} {E : Fin n → DigitSampleSpace → ZMod p} (hE : IsLocallyUniform fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : DigitFiltrationModel p W.M, B'.m = D.m ∧
      (∀ γ (d : DigitVector p), IsDigitWeight p γ → d ≠ 0 → HasInitialDigitSupport p n d → B'.F γ d = D.specialFiberSingleDigitFiltration γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : DigitCovector p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        kernelPartitionFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.negateInput W) ∧
      ∀ γ (φ : DigitCovector p), IsDigitWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        IsNonpositiveOnFixedPoints (B'.H γ φ) ∧ B.IsFinitelySupportedSubspace (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := exists_action_align_digit_frame (W := W) (.refl ℕ) hE hB
  let A := D.B (.refl ℕ)
  let B' := A.move g
  let J ω i := E i ω
  let Q (φ : DigitCovector p) (z : Fin n → ZMod p)
      (a : {a : Fin n → ZMod p // ∑ i, a i * φ (single i 1) = 0}) := ∑ i, a.1 i * z i
  have hF γ d (hw : IsDigitWeight p γ) hd hs := single_digit_eq_moved_model_F D hw hd (hg d hs)
  have hH φ hn h0 := calc
    B'.H 1 φ = g • finiteHyperplaneFiltration W (.refl ℕ) (Finset.range n) φ :=
      (A.move_digitModel_H g _ _).trans (congrArg (g • ·) (D.H_one_eq_initial_kernel_box_complement _ φ n hn h0))
    _ = kernelPartitionFiltration W (Q φ ∘ J) ⊞₂ B.negateInput W := by
      rw [smul_hyperplane_realization, hneg]
      congr 1
      have he {d} (hd : HasInitialDigitSupport p n d) : φ d = ∑ i : Fin n, d i * φ (single i 1) := by
        conv_lhs => rw [← sum_single d]
        rw [map_finsuppSum, sum_of_support_subset d hd _ (by simp), Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_single_one, map_smul, smul_eq_mul]
      apply partitionFiltration_eq_of_mutual_factor <;> intro ω ω' h <;> funext d
      · have e := congrFun (hg d.1 d.2.1)
        exact (e ω).trans ((congrFun h ⟨fun i ↦ d.1 i, (he d.2.1).symm.trans d.2.2⟩).trans (e ω').symm)
      · let v := (equivFunOnFinite.symm d.1).embDomain Fin.valEmbedding
        have hv : ∀ i : Fin n, v i = d.1 i := fun _ ↦ embDomain_apply_self ..
        have hs : HasInitialDigitSupport p n v := by
          simp [HasInitialDigitSupport, v, support_embDomain, Finset.map_subset_iff_subset_preimage]
        have e := congrFun (hg v hs)
        simpa only [Q, J, Function.comp_apply, hv] using (e ω).symm.trans ((congrFun h ⟨v, hs, (by aesop)⟩).trans (e ω'))
  refine ⟨B', D.model_measure_eq _, hF, hH, ?_⟩
  intro γ φ hw hn h0
  have hp := (dual_supported_range_iff_tail_zero.2 hn).valid_of_supported_dual_ne_zero h0
  constructor
  · rw [A.move_digitModel_H]
    apply IsNonpositiveOnFixedPoints.g
    intro y hy
    rw [cone_pairing_comm, ((digit_orthogonal_of_global_fixed D hy).filtrationEntropyProfile hw).2.1 φ hp]
  · obtain ⟨ϱ, hϱ⟩ := hw.2
    rcases hp.finite_norm_of_nonzero_representation with ⟨l, hl⟩
    let d := DigitFiltrations.e p l
    have hdn : d ≠ 0 := digit_basis_vector_ne_zero _
    have hs : HasInitialDigitSupport p n d := support_single_subset.trans
      (by simpa using lt_of_not_ge (hl ∘ hn l))
    let r := (fun _ : ℝ ↦ ϱ) - γ
    have hr : IsDigitWeight p r := (IsDigitWeight.const ϱ).subtractProfiles hw.1
    have hwr := hw.add hr
    have hscale : B'.H (γ + r) φ = ϱ • B'.H 1 φ := by
      simp [DigitFiltrationModel.H, dite_eq_left hwr, dite_eq_left isDigitWeight_one, ← RankedSubspaceSystem.map_filtration_smul]
      exact congrArg _ ((B'.B.profile_image_eqv_of_eq_smul_on (γ := ⟨1, isDigitWeight_one⟩) (γ' := ⟨_, hwr⟩)
        fun μ hm ↦ by simp [r, add_tsub_cancel_of_le (hϱ ⟨μ, hm, rfl⟩)]).H hp)
    have hsplit : ValuedFiltration.IsSplitAlongFiltration (B'.F r d) (B'.H r φ) (B'.H γ φ) := by
      simpa [DigitFiltrationModel.F, DigitFiltrationModel.H, hr, hw, isometric_hom_preserves_convolution] using
        (B'.B.compat_of_isDominated ⟨γ, hw⟩ ⟨r, hr⟩).dual_parallel_of_kernel_or_line hp hl hp (.inr ⟨1, by simp⟩)
    rw [← (B'.opposite_pairs hr hp hl).symm.box_box_opposite_cancel hsplit.symm,
      ← B'.H_add_weight_eq_box hw hr hp, hscale, hH φ hn h0, hF _ d hr hdn hs]
    have hc := (block_fixed_set_is_closed_cone (X := W.M.F) B).1
    have hQ := determined_by_of_comp J (Q φ)
    have hL := determined_by_of_comp J (fun z ↦ ∑ i : Fin n, d i * z i)
    refine hc.box _ (hc.smul _ _ (hc.box _ ?_ _ B.finitely_supported_top.2)) _ ?_
    · exact ((partitionFiltration_fixed_by_stabilizer (hE.1.comp (Q φ))).mono hQ).on hB.ge
    · exact (((D.eqv _ hr).idempotent_fixes_image
        (hg d hs ▸ (uniform_linear_digit_of_ne_zero hdn).renameDigits g)).mono hL).on hB.ge

theorem fiber_line_box_eq_box_fibers {Δ : Type} {Z : DigitSampleSpace → Δ} (he : IsLocallyUniform (commonRefinement e e')) (integerNodeProjectiveConv : Indep (commonRefinement e e') Z) {γ} (hγ : IsDigitWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s) :
    realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) ⊞₂ y v) s =
      realPlaceFourierKernel p N (fun v => D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v)) s ⊞₂ realPlaceFourierKernel p N y s := by
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_digit_coord_not_mem (.refl ℕ) I)
  let ι := addRightEmbedding k
  let P := constraintProjection p ι
  let a := DigitFiltrations.e p 0
  let b := DigitFiltrations.e p 1
  let A := commonRefinement (P a) (P b)
  have hι l : digitCoordinate p (ι l) ∉ I := hk _ (Nat.le_add_left k l)
  have hs j (hj : j ∈ ({0, 1} : Finset ℕ)) := linear_digit_dependsOn_support (ι := ι)
    ((support_single_subset (b := (1 : ZMod p))).trans (Finset.singleton_subset_iff.2 hj))
  have hA : DependsOn A (replicatedSupport p ι {0, 1} : Set RichIndex) :=
    depends_on_pair_same_set (hs 0 (by simp)) (hs 1 (by simp))
  have hAZ := indep_of_disjoint_coordinate_support hA hI (digit_support_disjoint_of_not_mem fun l _ ↦ hι l)
  have u : IsLocallyUniform A := joint_uniform_of_independent_vectors linearIndependent_digit_basis_pair
  obtain ⟨g, hg, hz⟩ :=
    StabilizerProjection.exists_renaming_of_fiber_card_eq u he hAZ integerNodeProjectiveConv
  have hF v := single_digit_eq_moved_model_F D hγ (ι := ι) (g := g)
    (d := projectiveLineVector p a b v) (E := projectiveLinearDigit e e' v) (projective_vector_ne_zero v) (by
      refine Eq.trans ?_ (congrArg (fun A ↦ projectiveLinearDigit (Prod.fst ∘ A) (Prod.snd ∘ A) v) hg)
      cases v <;> simp only [projectiveLineVector, projectiveLinearDigit, hom_eval_add,
        digit_linear_form_smul, ZMod.natCast_zmod_val] <;> rfl)
  have hO v (hv : v ∈ N) : ((D.B ι).move g).IsDigitOrthogonal (y v) := by
    intro d φ hφ hd
    rw [DigitFiltrationModel.stepFiltration_move_eq, DigitFiltrationModel.move_digitModel_H, ← hy v hv g hz]
    exact opposite_compatible_smul_action g (digit_orthogonal_of_disjoint_embedding D hι ((hy v hv).fixed_off_of_depends_on hI) d φ hφ hd)
  simpa only [← hF, a, b] using (DigitFiltrationModel.fiber_line_box_eq_box_fibers ((D.B ι).move g) linearIndependent_digit_basis_pair hγ N y hO s).1

end SingleDigitFiltrationSystem

end Shukta.DigitFiltrations
end
end
end

section
section
@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone

section DigitCombinationSystem

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeFiberFilteredSystem p)



variable {W}



end DigitCombinationSystem

end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

open RankedSubspaceSystem in
structure Core {K : Type} [Field K] (W : FilteredSubspaceSystem K) where
  W' : FilteredSubspaceSystem K
  dense : W'.IsDense
  φ : W'.M.toSubspaceSystem.Hom W.M.toSubspaceSystem
  subspaceRank : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), subspaceRank (M := W.M) (φ.app ι S) = subspaceRank S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps ι
  F : ∀ x : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → mapFiltration φ (subspaceRank Unit) (W'.F x) = W.F x
  g : ∀ (g : DigitRenamingGroup) (y : W'.M.F), mapFiltration φ (subspaceRank Unit) (g • y) = g • mapFiltration φ (subspaceRank Unit) y
attribute [instance] Core.dense

/-- A filtered subspace system over a field with an element distinct from zero and one admits a dense core. -/
theorem nonempty_core_of_nontrivial_field {K} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : FilteredSubspaceSystem K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := exists_neighborhood_rank_le W
  exact ⟨⟨b.shukta_witness_of_extremal_flat, ⟨fun ι _ ↦ b.generated_hull_eq_univ_of_range fun S ↦ (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.pairwise_split,
    fun ι _ S ↦ Set.ext_iff.1 (hb ι) S, b.map_F, b.matrix_map_smul_eq_of_ne_zero⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W) {Γ : Type}
def levelSliceRel y := RankedSubspaceSystem.mapFiltration c.φ (c.subspaceRank Unit) y
theorem isometry_core_filtration_map : Isometry c.levelSliceRel := RankedSubspaceSystem.isometry_map_filtration _ _
theorem core_map_box x y : c.levelSliceRel (x ⊞₂ y) = c.levelSliceRel x ⊞₂ c.levelSliceRel y := RankedSubspaceSystem.map_filtration_convolution _ _ x y
theorem core_map_smul (t : ℝ≥0) x : c.levelSliceRel (t • x) = t • c.levelSliceRel x := RankedSubspaceSystem.map_filtration_smul _ _ t x
theorem core_map_zero : c.levelSliceRel 0 = 0 := RankedSubspaceSystem.map_filtration_zero _ _
theorem core_map_preserves_pairing_norm x y : conePairing (c.levelSliceRel x) (c.levelSliceRel y) = conePairing x y ∧ radialNorm (c.levelSliceRel x) = radialNorm x :=
  ⟨RankedSubspaceSystem.map_filtration_pairing _ _ x y, by simpa [radialNorm, c.core_map_zero] using c.isometry_core_filtration_map.dist_eq x 0⟩
theorem core_map_preserves_law_mean x : (c.levelSliceRel x).slopeMeasure = x.slopeMeasure ∧ (c.levelSliceRel x).slopeMoment = x.slopeMoment :=
  ⟨RankedSubspaceSystem.map_filtration_slope_measure _ _ x, RankedSubspaceSystem.isometric_hom_map_mean_eq _ _ x⟩
theorem core_map_action (g : DigitRenamingGroup) x : c.levelSliceRel (g • x) = g • c.levelSliceRel x := c.g g x
theorem core_map_partitionFiltration {Z : DigitSampleSpace → Γ} (h : Loc Z) : c.levelSliceRel (kernelPartitionFiltration c.W' Z) = kernelPartitionFiltration W Z := c.F _ (kernel_partition_admissible_of_local h)
end Field
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} (c : Core W)
end Core

end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section Exact
variable {L} [NormalizedCompleteValuedLattice L]

private theorem bounded_slope_range_iff_closed_interval {z : ValuedFiltration L} {R} : HasBoundedSlopeRange z R ↔ z.HasPrimeSupportInClosedInterval R :=
  ⟨fun h ↦ ⟨fun _ ha ↦ top_unique (h.1.symm.le.trans (z.anti ha)), h.2⟩,
    fun h ↦ ⟨h.low _ le_rfl, h.high⟩⟩
theorem HasBoundedSlopeRange.mono {z : ValuedFiltration L} {R R' : ℝ} (h : HasBoundedSlopeRange z R) (hR : R ≤ R') : HasBoundedSlopeRange z R' :=
  bounded_slope_range_iff_closed_interval.2 ((bounded_slope_range_iff_closed_interval.1 h).mono hR)
theorem HasBoundedSlopeRange.radius_nonneg_of_mass_one {z : ValuedFiltration L} {R} (h : HasBoundedSlopeRange z R) (hL : totalValuation L = 1) : 0 ≤ R := by
  by_contra hR
  have e := h.2 (-R) (by linarith)
  rw [h.1] at e
  exact one_ne_zero (hL.symm.trans (show totalValuation L = 0 by rw [totalValuation, e, NormalizedCompleteValuedLattice.val_bot]))
theorem HasBoundedSlopeRange.radial_norm_le_support_radius {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) (hL : totalValuation L = 1) :
    radialNorm z ≤ R ∧ |z.slopeMoment| ≤ R := by
  have hn := (bounded_slope_range_iff_closed_interval.1 h).radial_norm_le_support_radius (h.radius_nonneg_of_mass_one hL) hL.le
  exact ⟨hn, (ValuedFiltration.abs_slope_moment_le_radial_norm hL z).trans hn⟩
theorem HasBoundedSlopeRange.smul {z : ValuedFiltration L} {R : ℝ} (h : HasBoundedSlopeRange z R) (c : ℝ≥0) : HasBoundedSlopeRange (c • z) (c * R) :=
  bounded_slope_range_iff_closed_interval.2 ((bounded_slope_range_iff_closed_interval.1 h).smul c)
theorem HasBoundedSlopeRange.translateLevels {z : ValuedFiltration L} {R} (h : HasBoundedSlopeRange z R) c :
    HasBoundedSlopeRange (z.translateLevels c) (R + |c|) := by
  refine ⟨?_, fun a ha ↦ ?_⟩ <;> rw [ValuedFiltration.step_translate_levels]
  exacts [top_unique (h.1.symm.le.trans (z.anti (by grind))),
    h.2 _ (by grind)]
open ValuedFiltration in
theorem HasBoundedSlopeRange.box {y z : ValuedFiltration L} {R R'} (h : HasBoundedSlopeRange y R) (h' : HasBoundedSlopeRange z R') :
    HasBoundedSlopeRange (y ⊞₂ z) (R + R') := by
  refine ⟨top_unique ?_, fun a ha ↦ bot_unique ?_⟩
  · simpa [h.1, h'.1, add_comm] using step_inf_le_box_step_add y z (-R) (-R')
  refine (box_step_le_of_step_inf_le (z := const (R + R')) (fun b c ↦ ?_) a).trans
    (step_const_eq_bot_of_lt ha).le
  rcases lt_or_ge R b with hb | hb
  · simp [h.2 b hb]
  rcases lt_or_ge R' c with hc | hc
  · simp [h'.2 c hc]
  simp [step_const_eq_top_of_le (by linarith : b + c ≤ R + R')]
theorem truncate_has_bounded_slope_range (a : ℝ≥0) (z : ValuedFiltration L) : HasBoundedSlopeRange (z.truncateRange a) a :=
  bounded_slope_range_iff_closed_interval.2 (ValuedFiltration.bounded_support_truncate_range z a)
theorem HasBoundedSlopeRange.truncate_range_eq_self_of_bounded {z : ValuedFiltration L} {a : ℝ≥0} (h : HasBoundedSlopeRange z a) : z.truncateRange a = z :=
  (bounded_slope_range_iff_closed_interval.1 h).truncate_range_eq_self_of_bounded
theorem centered_dist_le_dist (hL : totalValuation L = 1) y {x : ValuedFiltration L} (hx : x.slopeMoment = 0) :
    dist y.centerBySlopeMoment x ≤ dist y x ∧ |y.slopeMoment| ≤ dist y x := by
  have hc : x.centerBySlopeMoment = x := by simp_all [ValuedFiltration.centerBySlopeMoment]
  have d := ValuedFiltration.centered_dist_le_dist hL y x
  have e := ValuedFiltration.dist_sq_eq_centered_add_mean_diff hL y x
  rw [hc] at d e
  exact ⟨d, abs_le_of_sq_le_sq (by simp_all) dist_nonneg⟩
private theorem sq_positive_tail_le_scaled_even_pow {a} (ha : 0 < a) {k} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, pow_mul t]
    positivity
  have h1 : 1 ≤ t ^ 2 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs t]
  calc _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) := by
        rw [max_eq_left (by linarith), mul_div_cancel₀ _ (by positivity)]
        nlinarith [sq_abs t]
    _ ≤ a ^ 2 * (t ^ 2 / a ^ 2) ^ k := by bound
    _ = _ := by ring
theorem HasGaussianEvenMomentBounds.opposite_truncation_dist_eq {L : Type} [NormalizedCompleteValuedLattice L] {x : ValuedFiltration L} (h : HasGaussianEvenMomentBounds x) {σ : ℝ} (hσ : radialNorm x ≤ σ)
    {a} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    dist x (x.truncateRange a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  obtain ⟨hint, hDualQuadForm⟩ := h k
  rw [ValuedFiltration.dist_truncate_sq_eq_tail_integral]
  calc _ ≤ ∫ t, (a : ℝ) ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.slopeMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (hint.const_mul _)
          (.of_forall (sq_positive_tail_le_scaled_even_pow ha hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * (((2 * k) ^ k : ℕ) * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        refine hDualQuadForm.trans (mul_le_mul ?_ (pow_le_pow_left₀ (radial_norm_nonneg x) hσ _)
          (pow_nonneg (radial_norm_nonneg x) _) (by positivity))
        exact_mod_cast doubleFactorial_odd_le_pow k
    _ = _ := by push_cast
                ring

end Exact

section Model
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

theorem realization_has_gaussian_moment_bounds {x} (h : x.HasFiniteFiltrationSupport) : HasGaussianEvenMomentBounds (W.F x) := by
  have hm : AEMeasurable (fun z : ℝ ↦ x.norm * z) (ProbabilityTheory.gaussianReal 0 1) :=
    by fun_prop
  intro k
  rw [(ValuedFiltration.slope_measure_eq_of_real_Ici _ fun b ↦ by
      rw [map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
      exact (W.realization_step_rank_eq_gaussian h b).symm), ((W.realization_mean_zero_and_norm h).2)]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure (continuous_pow _).aestronglyMeasurable hm]
    simpa [Function.comp_def, mul_pow] using
      (integrable_pow_standard_gaussian (2 * k)).const_mul (x.norm ^ (2 * k))
  · rw [integral_map hm (continuous_pow _).aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_const_mul, standard_gaussian_even_moment, mul_comm]
theorem digit_complement_input_admissible (I : Finset RichIndex) : (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I).HasFiniteFiltrationSupport := ⟨I, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩
/-- The complement filtration satisfies Gaussian even moment bounds and its squared norm is the entropy of the coordinate partition. -/
theorem digit_complement_moments_norm_sq (I : Finset RichIndex) : HasGaussianEvenMomentBounds (digitSupportComplement W I) ∧ radialNorm (digitSupportComplement W I) ^ 2 = H (restrictDigitCoordinates I) := by
  refine ⟨realization_has_gaussian_moment_bounds (digit_complement_input_admissible I), ?_⟩
  rw [← norm_sq_partitionFiltration (W := W) (⟨I, by intro ω ω' hω
                                                     grind [restrictDigitCoordinates]⟩), kernelPartitionFiltration, ker_restrict_digit_coordinates]
  exact congrArg (· ^ 2) (opposite_box_norm_pairing_dist (W.box_complement_of_support_pair I)).1
open ValuedFiltration in
/-- A rank-preserving order map preserving top transports both bounded slope ranges and slope-grid constraints. -/
theorem map_preserves_slope_range_grid {L L'} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : L →o L')
    statusFlagWeight ht {u} {δ R} :
    (HasBoundedSlopeRange u R → HasBoundedSlopeRange (mapValuationPreserving f statusFlagWeight ht u) R) ∧
      (HasSlopeGrid u δ R → HasSlopeGrid (mapValuationPreserving f statusFlagWeight ht u) δ R) := by
  have r : HasBoundedSlopeRange u R → HasBoundedSlopeRange (mapValuationPreserving f statusFlagWeight ht u) R := fun h ↦
    ⟨by rw [step_map_valuation_preserving, h.1, ht], fun a ha ↦ by
      rw [step_map_valuation_preserving, h.2 a ha]
      exact NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (by rw [statusFlagWeight, NormalizedCompleteValuedLattice.val_bot])⟩
  exact ⟨r, fun h ↦ ⟨fun a ↦ congrArg f (h.1 a), r h.2⟩⟩

end Model

variable {A : ArithmeticShukta}














variable {d : ShuktaDegree A} {C : ℝ}


namespace IsRat
variable {y : A.M.F} {R B : ℝ}







end IsRat


end Shukta.DigitFiltrations
end
end
end
end

section
@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone HasSpliceSupportBounds IndexedPartitionFiltration finitaryLinearAutomorphismGroup

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all := Function.Embedding.refl ℕ

def reindexSubspace (g : finitaryDigitAutomorphisms p) := asymptoticSlope p all g

theorem canonical_action_linear_digit (g : finitaryDigitAutomorphisms p) d :
    renameDigits (reindexSubspace g) (constraintProjection p all d) = constraintProjection p all (g.1 d) :=
  finitary_rename_digit_linear_form all hp.out.two_le g d

structure PreservesCellSteps (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

open Equiv in
theorem PreservesCellSteps.nonempty_of_construction i u u' : Nonempty (PreservesCellSteps i u u') := by
  induction i with
  | zero => exact ⟨⟨1, .of_forall fun _ ↦ rfl, by simp⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm ↦ ?_⟩⟩
    · filter_upwards [c.fin, eventually_swap_apply_eq_self (c.σ (u i)) (u' i)] with n hn hs
      simpa [Perm.mul_apply, hn] using hs
    rw [Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      apply swap_apply_of_ne_of_ne
      · exact fun h ↦ hm.ne (u.injective (c.σ.injective ((c.eq m hm).trans h)))
      · exact fun h ↦ hm.ne (u'.injective h)
    simp

/-- This promotes a finite permutation of the coordinate indices to a finitary linear automorphism. -/
def PreservesCellSteps.basisPermutationAction (c : PreservesCellSteps i u u') (p : ℕ) [Fact p.Prime] : finitaryDigitAutomorphisms p := finitaryPermutationAction c.σ c.fin

open Finsupp in
theorem PreservesCellSteps.basis_permutation_transport_vector (c : PreservesCellSteps i u u') {d} (h : HasInitialDigitSupport p i d) : (c.basisPermutationAction p).1
    (embedDigitVector u d) = embedDigitVector u' d := by
  simp [basisPermutationAction, finitaryPermutationAction, equivMapDomain_eq_mapDomain, embedDigitVector,
    ← mapDomain_comp]
  exact mapDomain_congr fun m hm ↦ c.eq m (Finset.mem_range.1 (h hm))

open Finsupp in
theorem PreservesCellSteps.basis_permutation_transport_dual (c : PreservesCellSteps i u u') {φ : DigitCovector p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    contragredientAction (c.basisPermutationAction p) (embedDigitCovector u φ) = embedDigitCovector u' φ := by
  let d := onFinset (Finset.range i) (fun l ↦ φ (e p l)) fun l hl ↦
    Finset.mem_range.2 (lt_of_not_ge fun hi ↦ hl (h l hi))
  have he : coordinateDualCovector d = φ := Finsupp.basisSingleOne.ext fun n ↦ by
    simp [coordinateDualCovector, d, e]
  have hd : HasInitialDigitSupport p i d := support_onFinset_subset
  rw [← he, ← coordinate_dual_embed, ← coordinate_dual_embed, ← c.basis_permutation_transport_vector hd]
  refine LinearMap.ext fun v ↦ ?_
  simp [basisPermutationAction, finitaryPermutationAction, coordinateDualCovector, domCongr_apply]
  rfl

omit hp in
theorem coordinate_index_injective : Function.Injective (digitCoordinate p) :=
  fun _ _ h ↦ congrArg Prod.snd h

open Finset in
theorem PreservesCellSteps.move (c : PreservesCellSteps i u u') : (coordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = coordPartition
    (prefixDigitCoordinates p u' i) ∧
    (complCoordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = complCoordPartition (prefixDigitCoordinates p u' i) := by
  classical
  let E := Equiv.ofInjective (digitCoordinate p) coordinate_index_injective
  let σ := c.σ.extendDomain E
  have hs (l : ℕ) : σ (digitCoordinate p l) = digitCoordinate p (c.σ l) :=
    Equiv.Perm.extendDomain_apply_image c.σ E l
  have hI : (prefixDigitCoordinates p u i).image σ = prefixDigitCoordinates p u' i := by
    rw [prefixDigitCoordinates, image_image, prefixDigitCoordinates]
    exact image_congr fun l hl ↦ by rw [Function.comp_apply, hs, c.eq l (mem_range.1 (mem_coe.1 hl))]
  obtain ⟨N, hN⟩ := (eventually_has_finite_support_bound (c.basisPermutationAction p)).exists
  have hR := (finitary_renaming_on_prefix_support all hp.out.two_le hN).renaming_inv
  let r := (reindexSubspace (c.basisPermutationAction p)).1.symm
  have h (ω ω' : DigitSampleSpace) n : r ω n = r ω' n ↔ ω (σ n) = ω' (σ n) := by
    by_cases hn : n ∈ Set.range (digitCoordinate p)
    · obtain ⟨l, rfl⟩ := hn
      have hσ (ω : DigitSampleSpace) : tensorFunctional p l (r ω) = tensorFunctional p (c.σ l) ω := by
        have he := congrFun (canonical_action_linear_digit (c.basisPermutationAction p) (e p l)) ω
        rw [basisPermutationAction, finitary_permutation_apply_basis] at he
        simpa [r, basisPermutationAction, e, digit_linear_form_single_one] using he
      rw [hs, ← SpecialFiberModel.modular_digit_eq_iff_coordinate_eq]
      simp only [hσ, SpecialFiberModel.modular_digit_eq_iff_coordinate_eq]
    have hf (ω) : r ω n = ω n :=
      complCoordPartition_iff.1 (hR.1 ω) n (by grind [prefixDigitCoordinates])
    rw [hf, hf, Equiv.Perm.extendDomain_apply_not_subtype c.σ E hn]
  dsimp only [r] at h
  rw [← hI]
  constructor <;> ext ω ω' <;> rw [partition_move_iff]
  · simp only [coordPartition_iff, forall_mem_image, h]
  · simp only [complCoordPartition_iff, h, ← σ.forall_congr_right
      (q := fun n ↦ n ∉ (prefixDigitCoordinates p u i).image σ → ω n = ω' n),
      σ.injective.mem_finset_image]

open Set in
omit hp in
theorem initial_coordinate_supports_disjoint (h : Disjoint (range u) (range u')) : Disjoint (prefixDigitCoordinates p u i)
    (prefixDigitCoordinates p u' i) := by
  simp only [prefixDigitCoordinates, ← Finset.disjoint_coe, Finset.coe_image, ← image_image]
  rw [disjoint_image_iff coordinate_index_injective]
  exact h.mono (image_subset_range _ _) (image_subset_range _ _)

theorem uniform_linear_digit_of_ne_zero ι {d : DigitVector p} (hd : d ≠ 0) : IsLocallyUniform (constraintProjection p ι d) := SpecialFiberModel.uniform_linear_digit_of_ne_zero hd

theorem initial_kernel_dependsOn_initial_coords ι (φ : DigitCovector p) : DependsOn (initialKernelEvaluation ι i φ)
    (prefixDigitCoordinates p ι i : Set RichIndex) :=
  fun _ _ h ↦ funext fun d ↦ digit_linear_form_depends_on_prefix ι d.2.1 h

open PartitionSupport in
theorem realization_truncate_eq_box_complement {K} [Field K] {W : FilteredSubspaceSystem K} {Y} {I} (h : Y.IsFinitelySupportedSubspace I) :
    W.F (.negUnitStepFiltration Y I) = W.F (.F Y) ⊞₂ digitSupportComplement W I := by
  have hx := isSupported_negUnitStep h
  have hl := W.lift 1 I _ hx
  have he : (negUnitStepFiltration Y I).lift 1 I = F Y := by
    funext t
    simp only [lift, truncateToFinset, negUnitStepFiltration, F, sub_le_iff_le_add]
    split_ifs <;> simp_all [coord_inf_complCoord_eq_bot, inf_complCoord_sup_coord_eq] <;> linarith
  rw [NNReal.coe_one, he, one_smul] at hl
  rw [hl, cone_box_comm (W.F (F (coordPartition I)))]
  exact ((partition_and_support_complement_opposite I).box_box_opposite_cancel fun a ↦
    generated_step_compatible_support_pair (RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))).symm

variable {W : PrimeFiberFilteredSystem p} (D : SingleDigitFiltrationSystem W)

theorem F_one_eq_base_image {d} (hd : d ≠ 0) : (D.B all).F 1 d = kernelPartitionFiltration W (constraintProjection p all d) := by
  rw [D.link all 1 d SpecialFiberModel.isDigitWeight_one hd, D.one _ (SpecialFiberModel.uniform_linear_digit_of_ne_zero hd)]

theorem smul_model_F_one_vector_action g {d} (hd : d ≠ 0) : reindexSubspace g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  rw [F_one_eq_base_image D hd, F_one_eq_base_image D (g.1.map_ne_zero_iff.2 hd),
    smul_partitionFiltration _ (SpecialFiberModel.linear_digit_variable_local d), canonical_action_linear_digit]

open LinearEquiv SpecialFiberModel DigitFrameOperations in
theorem smul_model_H_one_dual_action (g : finitaryDigitAutomorphisms p) {φ} (hφ : IsFiniteNonzeroCovector p φ) :
    reindexSubspace g • (D.B all).H 1 φ = (D.B all).H 1 (contragredientAction g φ) := by
  obtain ⟨i, hi, hg⟩ := ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_has_finite_support_bound g)).exists
  have hg' := inv_aut_supported_in_range hg
  have hact d ω := congrFun (canonical_action_linear_digit g d) ω
  simp only [Function.comp_apply] at hact
  have H := D.H_one_eq_initial_kernel_box_complement all
  rw [H φ i hi hφ.1, H _ i (fun l hl ↦ (congrArg φ (hg'.1 l hl)).trans (hi l hl))
      (hφ.contragredientAction g).1, smul_box_eq,
    smul_complement_of_supported_renaming (g := reindexSubspace g) (finitary_renaming_on_prefix_support all hp.out.two_le hg),
    smul_partitionFiltration _ ⟨_, initial_kernel_dependsOn_initial_coords all φ⟩]
  congr 1
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' hw ↦ ?_) (fun ω ω' hw ↦ ?_) <;> funext d
  · simpa only [initialKernelEvaluation, Function.comp_apply, hact] using
      congrFun hw ⟨g.1 d.1, initial_support_preserved_by_action hg d.2.1, by simpa using d.2.2⟩
  · simpa only [initialKernelEvaluation, Function.comp_apply, hact, apply_symm_apply] using
      congrFun hw ⟨g.1.symm d.1, initial_support_preserved_by_action hg' d.2.1, d.2.2⟩

/-- The family has a supported realization at the canonical embedding and is transported by the finite permutations matching initial coordinates. -/
structure HasInitialEmbeddingTransport (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  discretized_realization_degree_bound : ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : PreservesCellSteps i u u'), reindexSubspace (c.basisPermutationAction p) • y u = y u'

/-- A transport-compatible family has supported realizations at every embedding of the initial coordinates. -/
theorem HasInitialEmbeddingTransport.exists_supported_realization_at_embedding {y : (ℕ ↪ ℕ) → W.M.F} (h : HasInitialEmbeddingTransport i y) u :
    ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.discretized_realization_degree_bound
  obtain ⟨c⟩ := PreservesCellSteps.nonempty_of_construction i all u
  refine ⟨_, hx.move c.move.1 c.move.2, ?_⟩
  rw [← smul_realization_eq_realization_move _ ⟨_, hx⟩, hxy, h.carry]

open Finset Finsupp in
theorem eventually_F_one_has_embedding_transport {d : DigitVector p} (hd : d ≠ 0) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦ (D.B all).F 1
    (embedDigitVector u d) := by
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop d.support)] with i hdi
  refine ⟨⟨_, isSupported_stepFiltration (depends_on_iff_kernel_support.1
    (digit_linear_form_depends_on_prefix all hdi)), ?_⟩, fun u u' c ↦ ?_⟩
  · rw [show embedDigitVector all d = d from mapDomain_id]
    exact (F_one_eq_base_image D hd).symm
  · rw [smul_model_F_one_vector_action D _ (reindex_vector_ne_zero hd), c.basis_permutation_transport_vector hdi]

theorem eventually_H_one_has_embedding_transport {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦
    (D.B all).H 1 (embedDigitCovector u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i ht
  have hs := depends_on_iff_kernel_support.1 (initial_kernel_dependsOn_initial_coords (i := i) all φ)
  have he : embedDigitCovector all φ = φ := LinearMap.ext fun v ↦ by
    simpa only [show embedDigitVector all v = v from Finsupp.mapDomain_id] using
      embed_covector_apply_embed_vector all φ v
  refine ⟨⟨_, isSupported_negUnitStep hs, ?_⟩, fun u u' c ↦ ?_⟩
  · rw [he, D.H_one_eq_initial_kernel_box_complement all φ i ht hφ.1]
    exact realization_truncate_eq_box_complement hs
  · rw [smul_model_H_one_dual_action D _ (hφ.embedDigitCovector u), c.basis_permutation_transport_dual ht]

end Shukta.DigitFiltrations.DigitReplication
end
end
end

section
section
@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace Shukta.DigitFiltrations

/-- This multiplies the coordinate by the scale and divides by the prime power that returns a positive product to the prime interval. -/
def scaleModPrimePower (p : ℕ) c μ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace DigitReplication

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem one_lt_prime_real : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_scale_mod_prime (c : ℝ) : Measurable (scaleModPrimePower p c) := (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))


open Real in
theorem scale_mod_prime_mem_interval_of_pos (h : 0 < c * μ) : scaleModPrimePower p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := one_lt_prime_real
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊logb p (c * μ)⌋ := by positivity
  refine ⟨by rw [scaleModPrimePower, le_div_iff₀ hpos, one_mul, ← rpow_intCast,
    ← le_logb_iff_rpow_le hp1 h]
             bound, ?_⟩
  rw [scaleModPrimePower, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← rpow_intCast,
    ← rpow_add_one (by linarith), ← logb_lt_iff_lt_rpow hp1 h]
  simp

theorem isDigitWeight_comp_scale_mod_prime {γ : ℝ → ℝ≥0} (h : IsDigitWeight p γ) (hc : 0 < c) :
    IsDigitWeight p (γ ∘ scaleModPrimePower p c) := ⟨h.1.comp (measurable_scale_mod_prime c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩
                 exact ⟨_, scale_mod_prime_mem_interval_of_pos (mul_pos hc (lt_of_lt_of_le one_pos hμ.1)), rfl⟩)⟩

theorem map_scale_mod_prime_supported {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (scaleModPrimePower p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_scale_mod_prime c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ hInDigitInterval ↦ hμ (scale_mod_prime_mem_interval_of_pos (mul_pos hc (lt_of_lt_of_le one_pos (Set.mem_Ico.mp hInDigitInterval).1)))) h

theorem integrable_slope_product {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    Integrable (fun μ ↦ (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, hShiftNonneg⟩, ⟨shiftLevelAlt, hShiftNonnegAlt⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * shiftLevelAlt) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by bound] with μ hμ
  simp [norm_mul]
  gcongr <;> aesop

end DigitReplication

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.DigitReplication


variable {p : ℕ} [hp : Fact p.Prime]

instance fact_log_prime_pos : Fact (0 < Real.log p) := ⟨Real.log_pos one_lt_prime_real⟩

/-- This takes the real logarithm and views it modulo the logarithm of the prime. -/
def logToPrimeCircle (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)

/-- This exponentiates the representative in the fundamental interval of the logarithmic circle. -/
def expCircleRepresentative (p : ℕ) [Fact p.Prime] x :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)



open Real Set Measure in
/-- The logarithm pushes the logarithmic digit measure to Lebesgue measure restricted to the corresponding logarithmic interval. -/
theorem map_logDigitMeasure_log : (logDigitMeasure p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  rw [map_apply Real.measurable_log hs, restrict_apply hs, logDigitMeasure,
    withDensity_apply _ (Real.measurable_log hs),
    restrict_restrict (Real.measurable_log hs)]
  have hImageSetIdentity :
      Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hI⟩
      exact ⟨Real.log x, ⟨hx, log_nonneg hI.1, by simpa using log_lt_log (by grind) hI.2⟩, Real.exp_log (by grind)⟩
    · rintro ⟨t, ⟨ht, hPositiveOrNonneg, hRepresentativeConstraint⟩, rfl⟩
      exact ⟨by simp_all, Real.one_le_exp hPositiveOrNonneg,
        (Real.lt_log_iff_exp_lt (Nat.cast_pos.2 hp.out.pos)).1 (by simp_all)⟩
  have h1 (x : ℝ) : ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    simp [← ENNReal.ofReal_mul (Real.exp_pos x).le]
  rw [hImageSetIdentity, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_all


omit hp in
theorem log_measure_compl_interval : logDigitMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  unfold logDigitMeasure
  simp



end Shukta.DigitFiltrations.DigitReplication
end
end
@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {L : Type}

theorem linearIndependent_digit_basis_pair {i j} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u hThirdDirectionNe ↦ by
    simpa [e, h] using And.intro (congrArg (· i) hThirdDirectionNe) (congrArg (· j) hThirdDirectionNe)

theorem reference_line_compatible_of_le_two {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) i j : Y.IsParallelToDigitBasis i
    (X.f j) ∧ Y.IsParallelToDigitBasis i (X.h j) := by
  have hii : coordinateCovector p i (e p i) ≠ 0 := by simp
  refine ⟨h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) hii (digit_basis_vector_ne_zero j) ?_, h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) hii
      (coordinate_covector_is_finite j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t) {δ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p}
    (hδ : IsBlockDiagonalAction t Finset.univ δ)

include ht hδ

open LinearIndependent Set in
/-- Embedding vectors and functionals into one block yields the projective profile laws for the pulled-back block-diagonal action. -/
theorem block_embedded_profile_laws (X : ProjectiveDigitRealization a) l :
    IsProjectiveDigitRealization (a.comp δ) (fun d ↦ X.F (embedDigitVector (t l) d)) fun φ ↦ X.H (embedDigitCovector (t l) φ) := by
  have hEmbeddedFirstSecondNe := (t l).injective.ne zero_ne_one
  have hEmbeddedDualIndependent : LinearIndependent (ZMod p) ![coordinateCovector p (t l 0), coordinateCovector p (t l 1)] :=
    pair_iff.2 fun s u hThirdDirectionNe ↦ by
      simpa using
        And.intro (LinearMap.congr_fun hThirdDirectionNe (e p (t l 0))) (LinearMap.congr_fun hThirdDirectionNe (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y ↦ by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) ↦ Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, insert_subset_iff, singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · aesop
    · simpa using Submodule.sub_mem _ (m (mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [SubspaceSystemAction.filtration_action_comp, X.vector_equivariant _ _ (reindex_vector_ne_zero hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [SubspaceSystemAction.filtration_action_comp, X.covector_equivariant _ _ (hφ.embedDigitCovector _)]
    exact congrArg X.H (hδ.contragredientAction ht g l φ)
  · intro c d hc
    rw [map_smul, X.vector_smul_invariant _ _ hc]
  · intro c φ hc
    rw [show embedDigitCovector (t l) (c • φ) = c • embedDigitCovector (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.covector_smul_invariant c _ hc
  · simpa using X.realization_mean_zero_and_norm (digit_basis_vector_ne_zero (t l 0))
  · simpa using X.reversed_directions_are_opposite (coordinate_covector_is_finite (t l 0)) (by simp)
  · simpa using X.realizations_compatible_self.vector_pairing_eq_zero_of_independent (linearIndependent_digit_basis_pair hEmbeddedFirstSecondNe)
  · simpa using X.realizations_compatible_self.vector_dual_pairing_eq_if (coordinate_covector_is_finite (t l 1)) (digit_basis_vector_ne_zero (t l 0))
  · simpa using X.realizations_compatible_self.dual_pairing_eq_zero_of_independent (coordinate_covector_is_finite _) (coordinate_covector_is_finite _) hEmbeddedDualIndependent
  · simpa using X.vector_box_eq_of_span_eq (pair_add_left_iff.mpr (linearIndependent_digit_basis_pair hEmbeddedFirstSecondNe)) (span _ _)
  · rw [show embedDigitCovector (t l) (coordinateCovector p 0 + coordinateCovector p 1) = coordinateCovector p (t l 0) + coordinateCovector p (t l 1) by
      rfl]
    simpa using X.dual_box_eq_of_span_eq (⟨fun e0 ↦ by simpa using LinearMap.congr_fun e0 (e p (t l 0)),
      ((coordinate_covector_is_finite (p := p) (t l 0)).2.and (coordinate_covector_is_finite (p := p) (t l 1)).2).mono
          fun n hn ↦ by
        simp_all⟩) (coordinate_covector_is_finite _)
            (pair_add_left_iff.mpr hEmbeddedDualIndependent) (span _ _)

def initialIndicatorProfile (X : ProjectiveDigitRealization a) l := (block_embedded_profile_laws ht hδ X l).linearProductPullback

theorem initialIndicatorProfile_f (X : ProjectiveDigitRealization a) l i : (initialIndicatorProfile ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (embed_digit_vector_basis (t l) i)

theorem compatible_block_profiles {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) l l' : AreCompatibleRealizations (initialIndicatorProfile ht hδ X l)
    (initialIndicatorProfile ht hδ Y l') := by
  have key : ∀ j, (initialIndicatorProfile ht hδ Y l').IsParallelToDigitBasis 0 ((initialIndicatorProfile ht hδ X l).f j) ∧
      (initialIndicatorProfile ht hδ Y l').IsParallelToDigitBasis 0 ((initialIndicatorProfile ht hδ X l).h j) := fun j ↦ by
    simp [IsParallelToDigitBasis, initialIndicatorProfile_f]
    exact reference_line_compatible_of_le_two h _ _
  grind [AreCompatibleRealizations]

/-- Block profiles have the original pairing when their blocks agree and zero pairing for distinct blocks. -/
theorem pairing_block_profiles_eq_ite [DecidableEq L] {X Y : ProjectiveDigitRealization a} (h : AreCompatibleRealizations X Y) l l' :
    basisVectorPairing (initialIndicatorProfile ht hδ X l) (initialIndicatorProfile ht hδ Y l') = if l = l' then basisVectorPairing X Y else 0 := by
  simp [basisVectorPairing, initialIndicatorProfile_f]
  split_ifs with hl
  · subst hl
    exact h.vector_pairing_eq_basis_pairing (digit_basis_vector_ne_zero _)
  · exact h.vector_pairing_eq_zero_of_independent (linearIndependent_digit_basis_pair fun h' ↦ Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedMeasurableProfile (p := p) → X}
  (hf : ∀ γ γ', conePairing (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

/-- A map with the given weight-product pairing sends pointwise weight sums to convolution. -/
theorem weight_isometry_add_eq_box {γ γ' sumProfile} (h : ∀ μ, sumProfile.1 μ = γ.1 μ + γ'.1 μ) : f sumProfile = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : BoundedMeasurableProfile (p := p)) ↦ integrable_slope_product supp γ.2 γ'.2
  have g : ∀ γ₀ : BoundedMeasurableProfile, ∫ μ, (sumProfile.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ ↦ by
    rw [← integral_add (I _ _) (I _ _)]
    congr 1
    aesop
  have c : ∀ a b : BoundedMeasurableProfile (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    by grind
  refine MetricCone.ConeCalculus.eq_of_norm_sq_sum_le_pairing ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (pairing_sum_le_pairing_box _ _ _) two_pos.le))
  rw [radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self, ← cone_pairing_self]
  simp [hf, g, c γ sumProfile, c γ' sumProfile, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem weight_isometry_smul {c} {γ γ'} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]
    simp [h]
    ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]
    simp [h]
    ring
  refine MetricCone.ConeCalculus.eq_of_norm_sq_sum_le_pairing (le_of_eq ?_)
  rw [cone_pairing_smul_right, hf, radial_norm_smul, mul_pow, ← cone_pairing_self, ← cone_pairing_self, hf, hf, e1, e2]
  ring

end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

/-- This constructs a projective decomposition from mutually compatible weight profiles with the prescribed weight pairing and indicator property. -/
def decompositionOfWeightProfiles (P : BoundedMeasurableProfile (p := p) → ProjectiveDigitRealization a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', AreCompatibleRealizations (P γ) (P γ'))
    (hip : ∀ γ γ', basisVectorPairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (conv_triple_eq_self : ∀ (I : Set ℝ) (γ : BoundedMeasurableProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).IsSharpStar) :
    ProfileRepresentation (P (.const 1)) :=
  have hDualWeightPairing := fun γ γ' ↦ ((hc γ γ').dual_pairing_eq_basis_pairing (coordinate_covector_is_finite 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, filtrationEntropyProfile := P, cone_pairing_eq_joint_moment := hip, one := ⟨rfl, rfl⟩, indicator_profile_is_flat := conv_triple_eq_self
    add γ γ' _ h := ⟨hc γ γ', weight_isometry_add_eq_box supp hip h, weight_isometry_add_eq_box supp hDualWeightPairing h⟩
    smul _ _ _ h := ⟨weight_isometry_smul hip h, weight_isometry_smul hDualWeightPairing h⟩ }

variable [IsAlgClosed K]

open List in
/-- A duplicate-free list of mutually compatible profiles admits a convolution profile with additive pairings and the stated preservation of indicators. -/
private theorem exists_list_box_profile (hM : M.totalValuation = 1) (X₀ : ProjectiveDigitRealization a) (Y : L → ProjectiveDigitRealization a)
    (hY : ∀ i j, AreCompatibleRealizations (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : ProjectiveDigitRealization a, (∀ d, Z.F d = (l.map fun i ↦ (Y i).F d).foldr box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i ↦ (Y i).H φ).foldr box 0) ∧
      (∀ V : ProjectiveDigitRealization a, (∀ i ∈ l, AreCompatibleRealizations (Y i) V) → AreCompatibleRealizations Z V ∧ basisVectorPairing Z V =
          (l.map fun i ↦ basisVectorPairing (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → basisVectorPairing (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).IsSharpStar) →
          Z.IsSharpStar) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d ↦ by simp, fun φ ↦ by simp, fun V _ ↦ ⟨?_, ?_⟩, fun _ _ ↦
        is_sharp_star_zero_smul hM X₀⟩
    · simpa [AreCompatibleRealizations, IsParallelToDigitBasis] using ((realizations_compatible_self V).smul 0 1)
    simp [basisVectorPairing]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (nodup_cons.1 hl).2
    have hProfileCompatibility := hC (Y i) fun j _ ↦ hY j i
    have hs := is_box_of_box_realization hProfileCompatibility.1.symm
    refine ⟨(Y i).box Z hProfileCompatibility.1.symm, fun d ↦ by simp [hF], fun φ ↦ by simp [hH], fun V hV ↦ ?_,
        fun hOrthogonalPairings hSquaredNormDecomposition ↦ ?_⟩
    · have hCombinedProfilePairing := hC V fun j hj ↦ hV j (mem_cons_of_mem _ hj)
      refine ⟨hs.compat_of_isDominated (hV i mem_cons_self) hCombinedProfilePairing.1, ?_⟩
      rw [hs.basisVectorPairing (hV i mem_cons_self) hCombinedProfilePairing.1, hCombinedProfilePairing.2, map_cons, sum_cons]
    · refine IsSharpStar.joinVal hM hs ?_ (hSquaredNormDecomposition i mem_cons_self)
        (hU (fun j hj k hk ↦ hOrthogonalPairings j (mem_cons_of_mem _ hj) k (mem_cons_of_mem _ hk))
          fun j hj ↦ hSquaredNormDecomposition j (mem_cons_of_mem _ hj))
      have hVanishing : basisVectorPairing Z (Y i) = 0 := by
        rw [hProfileCompatibility.2]
        refine sum_eq_zero fun x hx ↦ ?_
        grind
      rw [basisVectorPairing, cone_pairing_comm]
      simpa

open Finset in
theorem exists_endomorphism_of_grade_components [Fintype L] (hM : M.totalValuation = 1) (X₀ : ProjectiveDigitRealization a) (Y : L → ProjectiveDigitRealization a)
    (hc : ∀ i j, AreCompatibleRealizations (Y i) (Y j)) : ∃ Z : ProjectiveDigitRealization a,
        (∀ d, Z.F d = finsetBoxFold univ fun i ↦ (Y i).F d) ∧
      (∀ φ, Z.H φ = finsetBoxFold univ fun i ↦ (Y i).H φ) ∧
      (∀ V, (∀ i, AreCompatibleRealizations (Y i) V) → AreCompatibleRealizations Z V ∧ basisVectorPairing Z V = ∑ i, basisVectorPairing (Y i) V) ∧
      ((∀ i j, i ≠ j → basisVectorPairing (Y i) (Y j) = 0) → (∀ i, (Y i).IsSharpStar) → Z.IsSharpStar) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := exists_list_box_profile hM X₀ Y hc univ.toList
      (nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV ↦ ?_, fun hOrthogonalPairings hSquaredNormDecomposition ↦ hU (fun i _ j _ hij ↦ hOrthogonalPairings i j hij)
      fun i _ ↦ hSquaredNormDecomposition i⟩
  simp_all

end Shukta.DigitFiltrations.DigitReplication
namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone ProjectiveDigitRealization

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {L : Type}

open RankedSubspaceSystem in
theorem map_filtration_finset_box {K} [Field K] {M N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h)
    (s : Finset L) (u : L → M.F) :
    mapFiltration φ h (finsetBoxFold s u) = finsetBoxFold s fun l ↦ mapFiltration φ h (u l) := by
  unfold finsetBoxFold
  induction s.toList <;> simp_all [map_filtration_zero, map_filtration_convolution]

theorem F_eq_weight_profile_image (B : DigitFiltrationModel p M) {γ} (hγ : IsDigitWeight p γ) d :
    B.F γ d = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).F d) := by
  grind [DigitFiltrationModel.F]

theorem H_eq_weight_profile_image (B : DigitFiltrationModel p M) {γ} (hγ : IsDigitWeight p γ) φ :
    B.H γ φ = RankedSubspaceSystem.mapFiltration B.φ (B.subspaceRank Unit) ((B.B.filtrationEntropyProfile ⟨γ, hγ⟩).H φ) := by
  grind [DigitFiltrationModel.H]

theorem exists_interval_subspace_order_map (B : DigitFiltrationModel p M) (ι : ℕ ↪ ℕ) : ∃ B' : DigitFiltrationModel p M, ∀ γ, IsDigitWeight p γ →
    (∀ d, B'.F γ d = B.F γ (embedDigitVector ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (embedDigitCovector ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.transportData ι, B.B.transportData B.mass ι, B.φ, B.subspaceRank⟩,
    fun γ hγ ↦ ⟨fun d ↦ ?_, fun φ ↦ ?_⟩⟩ <;>
  simp only [F_eq_weight_profile_image _ hγ, H_eq_weight_profile_image _ hγ, ProfileRepresentation.profile_reindex_apply B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

/-- This pulls a digit weight back along normalized prime scaling and multiplies its values by the reciprocal scale. -/
def rescaledDigitWeight {c : ℝ≥0} (hc : 0 < c) (γ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ scaleModPrimePower p c), (isDigitWeight_comp_scale_mod_prime (p := p) γ.2 hc).smul _⟩

open Real Set in
theorem rescaled_weight_indicator_formula {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedMeasurableProfile (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator toNNReal μ) {μ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (rescaledDigitWeight hc γ).1 μ = 0 ∨ ∃ n : ℤ, (rescaledDigitWeight hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [rescaledDigitWeight, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : scaleModPrimePower p c μ ∈ I
  · refine Or.inr ⟨-⌊logb p (c * μ)⌋, ?_⟩
    have hNormalizedWeightCondition : 0 ≤ scaleModPrimePower p c μ := by unfold scaleModPrimePower
                                                                         have := hμ.1
                                                                         positivity
    simp only [indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, coe_toNNReal _ hNormalizedWeightCondition]
    unfold scaleModPrimePower
    rw [zpow_neg]
    field_simp
  simp_all

theorem pairing_rescaled_digit_weights {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedMeasurableProfile (p := p)) m n :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (scaleModPrimePower p c) =
      n * ∫ μ, ((rescaledDigitWeight hc γ).1 μ * (rescaledDigitWeight hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ ↦ ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_scale_mod_prime (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp [rescaledDigitWeight, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, ← integral_const_mul]
  push_cast
  ring

open Finset in
/-- Disjoint blocks yield a digit model whose lines and hyperplanes are rescaled block convolutions of the original model at the transformed weights. -/
theorem exists_rescaled_block_digit_model (B : DigitFiltrationModel p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : DigitFiltrationModel p M, ∀ γ, IsDigitWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • finsetBoxFold univ fun l ↦ B.F (γ ∘ scaleModPrimePower p c) (embedDigitVector (t l) d)) ∧
      ∀ φ, IsFiniteNonzeroCovector p φ →
        B'.H γ φ = c⁻¹ • finsetBoxFold univ fun l ↦ B.H (γ ∘ scaleModPrimePower p c) (embedDigitCovector (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := real_ultralimit_compatible_bound (p := p) ht univ
  have := B.B.fin
  let Y : BoundedMeasurableProfile (p := p) → L → ProjectiveDigitRealization (B.a.comp δ) := fun γ l ↦
    initialIndicatorProfile ht hδ (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ)) l
  have hBlockProfilesMutuallyCompatible : ∀ γ γ' l l', (Y γ l).AreCompatibleRealizations (Y γ' l') := fun γ γ' l l' ↦
    compatible_block_profiles ht hδ (B.B.compat_of_isDominated _ _) l l'
  choose Z hCombinedLineFormula hCombinedHyperplaneFormula hCombinedProfilePairing hZU using fun γ ↦ exists_endomorphism_of_grade_components B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j ↦ hBlockProfilesMutuallyCompatible γ γ i j)
  have hProfileCompatibleWithCombined := fun γ γ' l ↦
    ((hCombinedProfilePairing γ' (Y γ l) fun j ↦ hBlockProfilesMutuallyCompatible γ' γ j l).1).symm
  have hZc := fun γ γ' ↦ (hCombinedProfilePairing γ (Z γ') (hProfileCompatibleWithCombined γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (scaleModPrimePower p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (BoundedMeasurableProfile.const 1), decompositionOfWeightProfiles Z m' (by simp [m', map_scale_mod_prime_supported B.B.supp hc']) hZc (by
    intro γ γ'
    have hl : ∀ l, (Y γ l).basisVectorPairing (Z γ') = (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ)).basisVectorPairing (B.B.filtrationEntropyProfile (rescaledDigitWeight hc γ')) :=
      fun l ↦ by
      rw [basisVectorPairing, cone_pairing_comm, ← basisVectorPairing, (hCombinedProfilePairing γ' (Y γ l) fun j ↦ hBlockProfilesMutuallyCompatible γ' γ j l).2]
      simp [Y, pairing_block_profiles_eq_ite ht hδ (B.B.compat_of_isDominated _ _), basisVectorPairing, cone_pairing_comm]
    rw [(hCombinedProfilePairing γ (Z γ') (hProfileCompatibleWithCombined γ γ')).2, pairing_rescaled_digit_weights hc γ γ' B.B.m]
    simp [hl, B.B.cone_pairing_eq_joint_moment])
      (fun I γ hγ ↦ hZU γ (fun i j hij ↦ by simp [Y, pairing_block_profiles_eq_ite ht hδ (B.B.compat_of_isDominated _ _), hij])
        fun i ↦ (B.B.image_is_flat_of_geometric_profile B.mass _ fun μ hμ ↦ rescaled_weight_indicator_formula hc hγ hμ).transportData B.mass (t i)),
      B.φ, B.subspaceRank⟩,
    fun γ hγ ↦ ⟨fun d hd ↦ ?_, fun φ hφ ↦ ?_⟩⟩ <;>
  have hNormalizedWeightCondition := isDigitWeight_comp_scale_mod_prime hγ hc' <;>
  have hRescaledDecompositionSmul := B.B.smul c⁻¹ ⟨γ ∘ scaleModPrimePower p c, hNormalizedWeightCondition⟩ (rescaledDigitWeight hc ⟨γ, hγ⟩) fun μ ↦ rfl
  · rw [F_eq_weight_profile_image _ hγ]
    refine (congrArg _ (hCombinedLineFormula ⟨γ, hγ⟩ d)).trans ?_
    simp [map_filtration_finset_box, smul_box_fold_finset, F_eq_weight_profile_image B hNormalizedWeightCondition]
    exact congrArg _ (funext fun l ↦ (congrArg _ (hRescaledDecompositionSmul.F (reindex_vector_ne_zero hd))).trans
      (RankedSubspaceSystem.map_filtration_smul _ _ _ _))
  · rw [H_eq_weight_profile_image _ hγ]
    refine (congrArg _ (hCombinedHyperplaneFormula ⟨γ, hγ⟩ φ)).trans ?_
    simp [map_filtration_finset_box, smul_box_fold_finset, H_eq_weight_profile_image B hNormalizedWeightCondition]
    exact congrArg _ (funext fun l ↦ (congrArg _ (hRescaledDecompositionSmul.H (hφ.embedDigitCovector _))).trans
      (RankedSubspaceSystem.map_filtration_smul _ _ _ _))

end Shukta.DigitFiltrations.DigitReplication
end
open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

section Graph

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}

/-- This is the rank of the join of matrix-column images of the selected filtration steps. -/
def matrixFiltrationJoinRank {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) :=
  RankedSubspaceSystem.subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((y i).step (a i)))

open RankedSubspaceSystem SubspaceSystem Set in
/-- Equality of all matrix filtration join ranks along a relation containing zero gives a common ranked model for the related filtrations. -/
theorem exists_common_model_of_join_rank (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → matrixFiltrationJoinRank v (fun i ↦ (z i).1) a = matrixFiltrationJoinRank v (fun i ↦ (z i).2) a) :
    ∃ (M₀ : RankedSubspaceSystem.{0} K) (φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem) (ψ : M₀.toSubspaceSystem.Hom N.toSubspaceSystem)
      (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := M) (φ.app Unit S) = subspaceRank S)
      (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := N) (ψ.app Unit S) = subspaceRank S),
      ∀ z ∈ R, ∃ x, mapFiltration φ hφ x = z.1 ∧ mapFiltration ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let small_bias_family : Set (M.Sub Unit) := range fun t : T ↦ t.1.1.1.step t.1.2
  let φ := M.generatedSubsystemInclusion small_bias_family
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen small_bias_family).Sub ι), subspaceRank (φ.app ι A) = subspaceRank A :=
    by aesop
  choose S hS using fun t : T ↦ (mem_range_gen_incl_iff M small_bias_family).2
    (isGeneratedSubspace_mem_closure M small_bias_family (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen small_bias_family).Sub Unit := fun o ↦ o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o ↦ o.elim ⊤ fun t ↦ t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen small_bias_family).generatedSubspaceClosure (range U) ι = univ := fun ι _ ↦
    gen_closure_eq_univ_of_surj_gens fun _ ⟨t, ht⟩ ↦ ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o ↦ o.elim (0, 0) fun t ↦ t.1.1
  let level : Option T → ℝ := fun o ↦ o.elim 0 fun t ↦ t.1.2
  have hSlopeFamilyProperties : ∀ o, pair o ∈ R := by rintro (_ | t)
                                                      exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, ValuedFiltration.zero_filtration_step] using φ.subspace_hom_app_top, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, ValuedFiltration.zero_filtration_step]
  obtain ⟨ψ, hMorphismsAgreeOnGenerators, hψ⟩ := exists_rank_preserving_hom (M.gen small_bias_family) N U V rfl rfl hgen (by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, Sub.localFiltrationBoxDefect (fun k ↦ t k i) (U (a i))), hom_map_iSup_eq]
    simp only [Hom.subspace_hom_app_vector_image, hU, hV]
    bound)
  refine ⟨M.gen small_bias_family, φ, ψ, hφ Unit, hψ Unit, fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_preimage_filtration_of_steps φ (hφ Unit) (y := z.1) fun a ↦ ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, ValuedFiltration.ext (funext fun a ↦ (congrArg (ψ.app Unit) (isometric_hom_le_iff φ (hφ Unit)
    ((congrArg (ValuedFiltration.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (hMorphismsAgreeOnGenerators (some ⟨(z, a), hz⟩)))⟩

end Graph

open RankedSubspaceSystem in
/-- The joint range of two rank-preserving filtration maps from a common system is a pair fiber cone. -/
theorem is_pair_fiber_cone_range_two_maps {p : ℕ} [Fact p.Prime] {M₀ M N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (φ : M₀.toSubspaceSystem.Hom M.toSubspaceSystem)
    (ψ : M₀.toSubspaceSystem.Hom N.toSubspaceSystem) (hφ) (hψ) :
    IsPairFiberCone (Set.range fun x ↦ (mapFiltration φ hφ x, mapFiltration ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (map_filtration_zero φ hφ) (map_filtration_zero ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (map_filtration_smul φ hφ c x) (map_filtration_smul ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨box x y, Prod.ext (map_filtration_convolution φ hφ x y) (map_filtration_convolution ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y ↦ by
      rw [Prod.dist_eq, (isometry_map_filtration φ hφ).dist_eq, (isometry_map_filtration ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v ↦ if h : v ∈ nodes then x v h else 0
    refine ⟨realPlaceFourierKernel p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [realPlaceFourierKernel, realPlaceFourierKernel, ← projective_conv_map_hom] <;>
      refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight <;>
      rw [Function.leftInverse_invFun (primePointEmbedding p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

open IndexedPartitionFiltration in
private theorem joinVal_eq_zero_of_all_zero {J} [DecidableEq J] s {x : J → IndexedPartitionFiltration RichIndex}
    (hx : ∀ i ∈ s, x i = inducedConstruction) : joinVal s x = inducedConstruction := by
  induction s using Finset.induction_on with
  | empty => exact joinVal_empty_eq_zero x
  | insert j s hj ih => rw [joinVal_insert_eq_add, hx j (Finset.mem_insert_self j s),
      ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi), add_zeroFiltration_right]

open IndexedPartitionFiltration in
private theorem joinVal_toFinset_eq_foldr {J} [DecidableEq J] (x : J → IndexedPartitionFiltration RichIndex) (l : List J)
    (hl : l.Nodup) : joinVal l.toFinset x = l.foldr (fun j y ↦ (x j).add y) inducedConstruction := by
  induction l with
  | nil => exact joinVal_empty_eq_zero x
  | cons j l ih => rw [List.toFinset_cons, joinVal_insert_eq_add, ih hl.of_cons, List.foldr_cons]

open List IndexedPartitionFiltration in
private theorem realization_foldr_add_eq_box {J : Type} [DecidableEq J] (x : J → IndexedPartitionFiltration RichIndex) (A : J → Finset RichIndex)
    (hx : ∀ j, (x j).IsSupportedFiltration (A j)) (hA : Pairwise fun i j ↦ Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y ↦ (x j).add y) inducedConstruction) =
      (l.map fun j ↦ W.F (x j)).foldr box 0 := by
  induction l with
  | nil => exact W.realization_zero_test_function
  | cons j l ih =>
    have hj := (nodup_cons.1 hl).1
    rw [foldr_cons, W.add _ _ _ _ (hx j) (by
      rw [← joinVal_toFinset_eq_foldr x l hl.of_cons]
      exact isSupported_joinVal_disjoint _ x A (fun i _ ↦ hx i) fun i _ k _ ne ↦ hA ne) (Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi ↦ hA fun e ↦ hj (e ▸ mem_toFinset.1 hi)), ih hl.of_cons, map_cons,
      foldr_cons]

/-- Realization sends the join of finitely many disjointly supported inputs to the convolution of their realizations. -/
theorem realization_joinVal_eq_box {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration RichIndex) (A : J → Finset RichIndex)
    (h : ∀ j, (x j).IsSupportedFiltration (A j)) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    W.F (IndexedPartitionFiltration.joinVal s x) = finsetBoxFold s fun j ↦ W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [joinVal_toFinset_eq_foldr x _ s.nodup_toList, realization_foldr_add_eq_box x A h hd _ s.nodup_toList]
  rfl

open IndexedPartitionFiltration Finset in
theorem joinVal_univ_eq_single_of_zero {J} [Fintype J] [DecidableEq J] j {x : J → IndexedPartitionFiltration RichIndex}
    (h : ∀ i ≠ j, x i = inducedConstruction) : joinVal univ x = x j := by
  rw [← insert_erase (mem_univ j), joinVal_insert_eq_add,
    joinVal_eq_zero_of_all_zero _ fun i hi ↦ h i (ne_of_mem_erase hi), add_zeroFiltration_right]

open IndexedPartitionFiltration Function in
/-- A power with one active component realizes the normalized convolution of that component's replicated translates. -/
theorem realization_power_eq_normalized_box {m : ℕ} (c : ReplicationScheme m) (j : Fin m) {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration (c.I j)) :
    W.F (c.pow (update (fun _ ↦ .inducedConstruction) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • finsetBoxFold Finset.univ fun k ↦ c.g j k • W.F x := by
  have hPowerOrMembershipBound : c.pow (update (fun _ ↦ inducedConstruction) j x) =
      (joinVal Finset.univ fun k ↦ x.move (c.g j k).1).scaleFiltration (1 / √(c.q j : ℝ)) := by
    rw [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal, joinVal_univ_eq_single_of_zero j fun i hi ↦ ?_]
    · rw [update_self, listAdd_ofFn_eq_joinVal]
    · rw [update_of_ne hi, listAdd_ofFn_eq_joinVal]
      simp only [zeroFiltration_move_eq]
      rw [joinVal_eq_zero_of_all_zero _ fun _ _ ↦ rfl, zeroFiltration_scale_eq
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have hMovedInputSupported := fun k ↦
    hx.move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k)
  have hd : Pairwise fun k k' ↦ Disjoint (c.I' j k) (c.I' j k') := fun k k' ne ↦
    c.disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e ↦ ne (by simp_all)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [hPowerOrMembershipBound, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, isSupported_joinVal_disjoint _ _ _ (fun k _ ↦ hMovedInputSupported k) fun k _ k' _ ne ↦ hd ne⟩,
    realization_joinVal_eq_box _ _ (c.I' j) hMovedInputSupported hd]
  congr 2
  funext k
  exact (smul_realization_eq_realization_move (c.g j k) ⟨_, hx⟩).symm

open Fintype in
/-- This builds finite replication data from disjoint source supports and disjoint transported copies indexed by an arbitrary finite type. -/
private noncomputable def replicationDataOfIndexedBlocks {σ : Type} [Fintype σ] {I : σ → Finset RichIndex}
    (hI : Pairwise fun α β ↦ Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → DigitRenamingGroup}
    {I' : ∀ α, Fin (q α) → Finset RichIndex}
    (hg : ∀ α k, (coordPartition (I α)).move (g α k).1 = coordPartition (I' α k) ∧
      (complCoordPartition (I α)).move (g α k).1 = complCoordPartition (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) ↦ Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    ReplicationScheme (card σ) where
  I j := I ((equivFin σ).symm j)
  disjoint_base_supports j j' ne := hI ((equivFin σ).symm.injective.ne ne)
  q j := q ((equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  move_coordPartition_eq j k := (hg _ k).1
  move_complCoord_eq j k := (hg _ k).2
  disjoint_copies := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e ↦ ne ?_
    simp_all

open IndexedPartitionFiltration Function in
/-- Normalized convolution of disjoint translated copies preserves the matrix join ranks of the associated family of filtration steps. -/
theorem matrix_join_rank_eq_of_replication {σ : Type} [Fintype σ] {I : σ → Finset RichIndex}
    (disjoint_base_supports : Pairwise fun α β ↦ Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → DigitRenamingGroup} {I' : ∀ α, Fin (q α) → Finset RichIndex}
    (move_coordPartition_eq : ∀ α k, (coordPartition (I α)).move (g α k).1 = coordPartition (I' α k) ∧
      (complCoordPartition (I α)).move (g α k).1 = complCoordPartition (I' α k))
    (disjoint_copies : Pairwise fun a b : Σ α, Fin (q α) ↦ Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) a
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, IsSupportedFiltration x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun k ↦ g α k • W.F x)) :
    matrixFiltrationJoinRank v (fun i ↦ (z i).1) a = matrixFiltrationJoinRank v (fun i ↦ (z i).2) a := by
  classical
  set c := replicationDataOfIndexedBlocks disjoint_base_supports pos move_coordPartition_eq disjoint_copies
  have hExistsSupportedComponents : ∀ i, ∃ x : Fin (Fintype.card σ) → IndexedPartitionFiltration RichIndex, (∀ j, (x j).IsSupportedFiltration (c.I j)) ∧
      z i = (W.F (listAddFiltration (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with hVanishing | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ ↦ inducedConstruction, fun _ ↦ isSupported_zeroFiltration, ?_⟩
      rw [hVanishing, c.replication_pow_zero.1, c.replication_pow_zero.2, W.realization_zero_test_function]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨update (fun _ ↦ inducedConstruction) j x, fun j' ↦ ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, isSupported_zeroFiltration]
        simpa
      · rw [hzi, listAdd_ofFn_eq_joinVal, joinVal_univ_eq_single_of_zero j fun i hi ↦ update_of_ne hi _ _,
          update_self, realization_power_eq_normalized_box c j hx]
        rfl
  choose x hx hzx using hExistsSupportedComponents
  simp [hzx]
  exact (W.power c v x a hx).symm

end Power

end Shukta.DigitFiltrations.DigitReplication
end
end
end
end

section
@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

variable {p : ℕ} [Fact p.Prime]

open Nat in
theorem exists_disjoint_coordinate_embeddings L [Finite L] : ∃ t : L → ℕ ↪ ℕ, HasLeaveOneOutProjection t := by
  obtain ⟨f, hf⟩ := exists_injective_nat L
  refine ⟨fun l ↦ ⟨pair (f l), fun _ _ h ↦ (pair_eq_pair.1 h).2⟩, fun _ _ hab ↦ Set.disjoint_left.2 ?_⟩
  rintro _ ⟨_, h⟩ ⟨_, rfl⟩
  exact hab (hf (pair_eq_pair.1 h).1)

theorem HasLeaveOneOutProjection.injective_app_of_rank_preserving {L} {t : L → ℕ ↪ ℕ} (h : HasLeaveOneOutProjection t) :
    Function.Injective fun l ↦ t l 0 := fun _ _ e ↦
  by_contra fun hab ↦ Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : PrimeFiberFilteredSystem p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : HasLeaveOneOutProjection s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : HasLeaveOneOutProjection t)

include hq hs ht

open RankedSubspaceSystem NNReal IsDigitWeight in
theorem exists_common_model_for_digit_replication [DecidableEq σ] (D : SingleDigitFiltrationSystem W) :
    ∃ (M₀ : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubspaceSystem.Hom W.M.toSubspaceSystem)
    (hφ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (φ.app Unit S) = subspaceRank S)
    (hψ : ∀ S : M₀.Sub Unit, subspaceRank (M := W.M) (ψ.app Unit S) = subspaceRank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsDigitWeight p γ} → M₀.F), ValuedFiltration.IsCompatibleOppositeFamily x x' ∧ ∀ α γ,
      mapFiltration φ hφ (x (α, γ)) = D.specialFiberSingleDigitFiltration γ.1 (tensorFunctional p (s α 0)) ∧ mapFiltration ψ hψ (x (α, γ)) =
        (sqrt (q α))⁻¹ • finsetBoxFold Finset.univ fun l ↦
          D.specialFiberSingleDigitFiltration (γ.1 ∘ scaleModPrimePower p √(q α)) (tensorFunctional p (t ⟨α, l⟩ 0)) := by
  let replicatedPair (a : σ) (y : (ℕ ↪ ℕ) → W.M.F) :=
    (y (s a), (sqrt (q a))⁻¹ • finsetBoxFold Finset.univ fun l ↦ y (t ⟨a, l⟩))
  let R := {z | ∀ᶠ i in atTop, z = (0, 0) ∨
    ∃ a y, HasInitialEmbeddingTransport i y ∧ z = replicatedPair a y}
  obtain ⟨M, f, g, hf, hg, hR⟩ := exists_common_model_of_join_rank R
    (Eventually.of_forall fun _ ↦ .inl rfl) fun {_ _} _ _ v z a hz ↦ by
    -- Use one cutoff for every column of the matrix.
    obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
    refine matrix_join_rank_eq_of_replication
      (fun _ _ h ↦ initial_coordinate_supports_disjoint (hs h)) hq
      (fun a k ↦ (PreservesCellSteps.nonempty_of_construction i (s a) (t ⟨a, k⟩)).some.move (p := p))
      (fun _ _ h ↦ initial_coordinate_supports_disjoint (ht h)) v z a fun k ↦ ?_
    rcases hi k with h | ⟨a, y, hy, hk⟩
    · exact .inl h
    obtain ⟨x, hx, hxy⟩ := hy.exists_supported_realization_at_embedding (s a)
    refine .inr ⟨a, x, hx, ?_⟩
    simp only [hk, replicatedPair, hxy, hy.carry]
  simp only [← Prod.mk.injEq] at hR
  have transportMem a y hy :=
    hR (replicatedPair a y) (Eventually.mono hy fun _ h ↦ .inr ⟨a, y, h, rfl⟩)
  let B := D.B all
  choose A hAF hAH using fun a ↦ exists_interval_subspace_order_map B (s a)
  have sqrtPos a : 0 < sqrt (q a) := by simpa using hq a
  choose C hCF hCH using fun a ↦
    letI := Fin.pos_iff_nonempty.1 (hq a)
    exists_rescaled_block_digit_model B (ht.comp_of_injective (sigma_mk_injective (i := a))) (sqrtPos a)
  have lift a γ (hγ : IsDigitWeight p γ) :=
    (A a).profile_pair_mem_closed_conv_cone (C a) (is_pair_fiber_cone_range_two_maps f g hf hg) 1 0
      (fun d hd ↦ by
        have h : d ≠ 0 := by simpa [HasInitialDigitSupport] using hd
        erw [hAF a 1 SpecialFiberModel.isDigitWeight_one, hCF a 1 SpecialFiberModel.isDigitWeight_one _ h]
        exact transportMem a _ (eventually_F_one_has_embedding_transport D h))
      (fun k hk _ ↦ by
        erw [hAH a 1 SpecialFiberModel.isDigitWeight_one, hCH a 1 SpecialFiberModel.isDigitWeight_one _ hk]
        exact transportMem a _ (eventually_H_one_has_embedding_transport D hk)) hγ
  simp +contextual only [Subgroup.coe_one, LinearEquiv.coe_one, id_eq, hAF, hAH, Set.mem_range, Prod.mk.injEq] at lift
  let J := σ × {γ // IsDigitWeight p γ}
  choose x hLine hCopies using fun (j : J) ↦ (lift j.1 j.2.1 j.2.2).1 (e p 0) (digit_basis_vector_ne_zero 0)
  choose y hHyperplane _ using fun (j : J) ↦
    (lift j.1 j.2.1 j.2.2).2 (coordinateCovector p 0) (coordinate_covector_is_finite 0) nofun
  simp only [embed_digit_vector_basis, embed_coordinate_covector] at hLine hHyperplane
  have basis {γ} (hγ : IsDigitWeight p γ) n :=
    (D.link all γ _ hγ (digit_basis_vector_ne_zero n)).trans
      (congrArg (D.specialFiberSingleDigitFiltration γ) (digit_linear_form_single_one all n))
  have hn := hs.injective_app_of_rank_preserving
  obtain ⟨K, -, hK, hsplit⟩ := B.flat_reindex_sumSumSumComm (fun a ↦ e p (s a 0))
    (fun a ↦ coordinateCovector p (s a 0)) (fun _ ↦ coordinate_covector_is_finite _)
    (fun a b ↦ by simp [coordinate_covector_apply_basis, hn.eq_iff])
  refine ⟨M, f, g, hf, hg, x, y, ?_, fun a j ↦ ⟨(hLine (a, j)).trans (basis j.2 _), ?_⟩⟩
  · have opp (i : J) : ValuedFiltration.IsOppositeFiltration (x i) (y i) := by
      apply (isometric_hom_orthog_iff f hf).1
      rw [hLine, hHyperplane]
      exact B.opposite_pairs i.2.2 (coordinate_covector_is_finite _) (by simp)
    refine ⟨opp, fun i j ↦ ?_⟩
    have o := (isometric_hom_orthog_iff f hf).2 (opp i)
    -- The first map preserves the pairings that characterize splitting.
    have split z (hz : mapFiltration f hf z ∈ K) :=
      ((opp i).is_split_along_iff_pairing_sum_zero z).2 (by
        simpa only [← hLine i, ← hHyperplane i, o.is_split_along_iff_pairing_sum_zero, isometric_hom_map_innerProd_eq]
          using hsplit _ i.1 i.2.2 _ hz)
    exact ⟨split _ (hLine j ▸ (hK _ _ j.2.2).1), split _ (hHyperplane j ▸ (hK _ _ j.2.2).2)⟩
  · rw [hCopies, hCF a j.1 j.2 _ (digit_basis_vector_ne_zero 0)]
    simp only [B, embed_digit_vector_basis, basis (isDigitWeight_comp_scale_mod_prime j.2 (coe_pos.2 (sqrtPos a)))]
    simp

end Shukta.DigitFiltrations.DigitReplication
end
end
end
