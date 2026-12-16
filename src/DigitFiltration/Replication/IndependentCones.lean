module

public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Equivariance.RayEquivalence

/-! Proves orthogonality and product convolution identities for independent replication-bounded digit filtrations and constructs their common flat cones. -/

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
  have hScalarNeZero : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hScalarNeZero.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt hScalarNeZero.le
  have := h N (by exact_mod_cast hScalarNeZero)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 hScalarNeZero)]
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
    | zero => simp [iteratedBoxSum, radialNorm]
    | succ n ih =>
      refine (pow_left_inj₀ (radial_norm_nonneg _) (mul_nonneg (radial_norm_nonneg x) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
      rw [iteratedBoxSum, radial_norm_sq_box, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
  have e : ∀ i, conePairing p (g i • x) = conePairing x p := fun i => by rw [cone_pairing_comm, ← pairing_smul_eq (g i) x p, hp]
  refine nonpos_of_linear_le_sqrt (D := radialNorm x * radialNorm p) fun N _ => ?_
  have h₁ := sum_pairing_le_iterated_box_pairing p (fun i => g i • x) N
  have h₂ := abs_cone_pairing_le_mul_norm p (iteratedBoxSum (fun i => g i • x) N)
  rw [b] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (conePairing p (iteratedBoxSum (fun i => g i • x) N))]
/-- The norm of a convolution of disjoint supported renamings of a replication-bounded element grows at most with the square root of their number. -/
theorem norm_renamed_box_fold_le {I σ J} (h : IsDisjointBlockCopySequence ∅ I σ J) {x : X} (hN : IsNonpositiveOnFixedPoints x)
    (hx : IsFixedOffCoordinates I x) {N : ℕ} (pos : 0 < N) :
    radialNorm (iteratedBoxSum (fun i => σ i • x) N) ≤ radialNorm x * √N := by
  have hm := dist_sq_average_swaps_le h (u := x) (by simpa using hx) pos
  rw [proj_empty_support_eq_global_proj hx, (nonpositive_on_fixed_iff_proj_eq_zero x).1 hN, ← radialNorm, averageBoxPrefix, radial_norm_smul] at hm
  have hScalarNeZero : (0 : ℝ) < N := by exact_mod_cast pos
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
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, by simp, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (generating_steps_mono_support (by simp) hU),
        b.mono fun _ hU => .gen (generating_steps_mono_support (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨σ, J, hc, hJ⟩ := exists_fresh_disjoint_copy_sequence (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := exists_integrated_rank_norm_bound S
  have e (i : ℕ) : integratedFiltrationRank (σ i • x) S = integratedFiltrationRank x S := by
    have k : centeredRankIntegrand (σ i • x) ((W.act.hom (σ i)).app ι S) = centeredRankIntegrand x S := funext fun a => by
      rw [centeredRankIntegrand, centeredRankIntegrand, step_smul_action, ← SubspaceSystem.Hom.subspace_hom_app_pow, ← SubspaceSystem.Hom.subspace_hom_app_inf, W.subspace_action_preserves_rank, W.subspace_action_preserves_rank]
    rw [SubspaceSystem.Hom.subspace_hom_agree_on_generated (W.act.hom (σ i)) (ψ := SubspaceSystem.Hom.identityHom _)
      (fun U hU => action_fixes_steps_of_disjoint_support (hc.is_convergent_basis_average i).renaming.1 (Finset.disjoint_union_left.2 ⟨hd, hJ i⟩) hU) hw] at k
    simp only [integratedFiltrationRank, ← k]; rfl
  have h₁ (N : ℕ) : N * integratedFiltrationRank x S ≤ integratedFiltrationRank (iteratedBoxSum (fun i => σ i • x) N) S := by
    induction N with
    | zero =>
      have : integratedFiltrationRank (0 : 𝔽) S = 0 := by
        cases isEmpty_or_nonempty ι
        · simp [integratedFiltrationRank, centeredRankIntegrand_eq_zero_of_isEmpty]
        · rw [integrated_rank_eq_card_mul_pairing, radial_norm_eq_zero_iff.1 ((norm_normalizedPowerFiltration ι 0).trans (radial_norm_eq_zero_iff.2 rfl)), cone_pairing_zero_right, mul_zero]
      simp [iteratedBoxSum, this]
    | succ n ih => rw [iteratedBoxSum]; push_cast; linarith [integrated_rank_add_le_box (iteratedBoxSum (fun i => σ i • x) n) (σ n • x) S, e n]
  refine nonpos_of_linear_le_sqrt (D := C * radialNorm x) fun N hScalarNeZero => ?_
  linarith [h₁ N, hfv (iteratedBoxSum (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (norm_renamed_box_fold_le hc hN hx hScalarNeZero) hC]
/-- For a replication-bounded supported filtration, orthogonality to every away generator forces zero integrated rank on each away generated subspace. -/
theorem inner_eq_zero_of_step_inner_zero {I : Finset RichIndex} {x y : 𝔽} (hN : IsNonpositiveOnFixedPoints x) (hx : IsFixedOffCoordinates I x)
    (ind : ∀ U ∈ generatorsAwayFrom W I, ∀ a, subspaceRank (U ⊓ x.step a) = subspaceRank U * subspaceRank (x.step a)) (hy : IsGeneratedAwayFiltration W I y) : conePairing x y = 0 :=
  pairing_zero_of_generated_rank_zero hN.slopeMoment (fun _ hS => integrated_rank_zero_of_generators hN.slopeMoment (fun _ _ _ h => integrated_rank_nonpos_of_away hN hx h) (fun U hU => by
    have e : ∀ a, centeredRankIntegrand x U a = subspaceRank U * centeredRankIntegrand x (⊤ : 𝕊 Unit) a := fun a => by
      simp only [centeredRankIntegrand, SubspaceSystem.Sub.subspace_pow_unit_eq, top_inf_eq, ind U hU, rank_top_eq_card_mul_system_rank, Fintype.card_unit, Nat.cast_one,
        one_mul, W.mass]
      split_ifs <;> ring
    have e' : integratedFiltrationRank x U = subspaceRank U * integratedFiltrationRank x (⊤ : 𝕊 Unit) := by simp only [integratedFiltrationRank, e, integral_const_mul]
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
  have hl : jointSlopeMeasure x y = bivariateGaussianLaw p q r :=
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
  · have e (s t : Set ℝ) : (fun z : ℝ × ℝ => (p * z.1, 0 * z.1 + r * z.2)) ⁻¹' (s ×ˢ t) = ((p * ·) ⁻¹' s) ×ˢ ((r * ·) ⁻¹' t) := by ext; simp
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
    | zero => exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, by rw [W.realization_zero_test_function]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (x.move (g n).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (d n)
      · rw [W.add _ _ _ _ hy (hgx n) (d n), ← hy', ← hC]; rfl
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
  rw [inf_comm, mul_comm]; exact rank_inf_realization_steps_of_disjoint h hx' hd a b

/-- This constructs a unit-subspace indicator filtration shifted by the negative rank of that subspace. -/
def centeredIndicator (U : 𝕊 Unit) : 𝔽 := (ValuedFiltration.unitStep U).translateLevels (-subspaceRank U)

private theorem pairing_indicator_centeredIndicator (U V : 𝕊 Unit) :
    conePairing (ValuedFiltration.unitStep U) (centeredIndicator V) = subspaceRank (U ⊓ V) - subspaceRank U * subspaceRank V := by
  rw [centeredIndicator, pairing_translate_right, pairing_unit_step_unit_step, slope_moment_unit_step]
  change val (U ⊓ V) + -subspaceRank V * val U = val (U ⊓ V) - val U * subspaceRank V; ring

theorem smul_centeredIndicator (g : DigitRenamingGroup) (U : 𝕊 Unit) : g • centeredIndicator U = centeredIndicator ((W.act.hom g).app Unit U) :=
  ValuedFiltration.ext <| funext fun a => by
    simp only [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_step, centeredIndicator, step_translate_levels, step_unit_step,
      W.subspace_action_preserves_rank g Unit U]
    split_ifs <;> first | rfl | exact SubspaceSystem.Hom.subspace_hom_app_top _ | exact SubspaceSystem.Hom.subspace_hom_app_bot _

theorem pairing_centeredIndicator_eq_sub (U : 𝕊 Unit) (y : 𝔽) :
    conePairing (centeredIndicator U) y = conePairing (ValuedFiltration.unitStep U) y - subspaceRank U * y.slopeMoment := by
  rw [centeredIndicator, pairing_translate_left]; ring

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
      rw [hz]; exact (supported_centered_step_indicator (realization_supported_of_input_support (hgx _)) a).complCoordPartition (shift_scale_tendsto_atTop (by omega))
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
    rw [centeredIndicator, integrated_rank_shifted_indicator] at this; linarith
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X)| ≤ _ :=
    (ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans (ContinuousValuedLattice.valuation_distance_inf_inf_le S B X)
  have h2 : |subspaceRank S - subspaceRank B| ≤ _ := ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance S B
  rw [lt_div_iff₀ (by positivity)] at hd
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg l), abs_sub (subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X)) ((subspaceRank S - subspaceRank B) * l), abs_mul (subspaceRank S - subspaceRank B) l,
    congrArg abs (show subspaceRank (S ⊓ X) - subspaceRank S * l = subspaceRank (S ⊓ X) - subspaceRank (B ⊓ X) - (subspaceRank S - subspaceRank B) * l by
      rw [word B hB]; ring)]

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
  simp [smul_box_smul_same, ← Pi.add_apply] at P
  refine ⟨Set.range F, ⟨⟨0, finset_box_fold_eq_zero fun _ _ ↦ by simp⟩, ?_, ?_, ?_⟩,
    fun i ↦ ?_, ?_⟩ <;> simp [F, P, (P _ 0).1, cone_pairing_smul_right, add_mul, Finset.sum_add_distrib]
  · exact fun a c ↦ ⟨a • c, by simp [smul_box_fold_finset, mul_smul]⟩
  · classical
    refine ⟨Pi.single i 1, ?_⟩
    rw [(C i).finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ i) ⟨1, 0, by simp⟩
      (by simp +contextual)]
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
theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ h => h
theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  fun _ _ h => congrArg Prod.fst h
theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  fun _ _ h => congrArg Prod.snd h
theorem determined_by_of_comp (f : Γ → Δ) (Z : DigitSampleSpace → Γ) : IsDeterminedBy (fun ω => f (Z ω)) Z :=
  fun _ _ => congrArg f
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
      exact DigitProbabilityLemmas.fin_prob_congr fun ω => by simpa [Bool.forall_bool] using And.comm⟩
  ⟨g, I true, I false, hI (by decide), hRenamedCoordinateSupport true, hRenamedCoordinateSupport false⟩

variable [Fintype Γ]

theorem exists_renaming_of_fiber_card_eq {E E' : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E') (h : Indep E Z)
    (h' : Indep E' Z) : ∃ g : DigitRenamingGroup, renameDigits g E = E' ∧ renameDigits g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (Loc.commonRefinement h.1 h.2.1) (Loc.commonRefinement h'.1 h'.2.1)
    fun c => by simp only [commonRefinement, Prod.ext_iff]; rw [h.2.2, h'.2.2, hE.2, hPointwiseCompatibility.2]
  exact ⟨g, by simpa [funext_iff, Prod.ext_iff, forall_and, commonRefinement, renameDigits] using hg⟩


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
    rw [dist_sq_eq_norm_sq_sub_pairing]; linarith [e _ hp, h₂ u hu, cone_pairing_comm (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

theorem norm_sq_eq_proj_norm_sq_add_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radialNorm z ^ 2 = radialNorm (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing]; linarith [(proj_closed_cone_properties h hc z).2.1]

end Cone

section Hull

variable {X : Type} [MulAction DigitRenamingGroup X] [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [IsIsometricSMul DigitRenamingGroup X]
  [SMulCommClass DigitRenamingGroup ℝ≥0 X] {Δ : Type}




private def disjointSupportStabilizer (Z : DigitSampleSpace → Δ) (I₀ : Finset RichIndex) : Subgroup DigitRenamingGroup where
  carrier := {g | ∃ J : Finset RichIndex, renameDigits g Z = Z ∧ Renaming g.1 J ∧ Disjoint J I₀}
  mul_mem' := fun {g h} ⟨J, hRenamedVariableEq, hFirstLocalRenaming, hgd⟩ ⟨J', hSecondRenamingFixesVariable, hSecondLocalRenaming, hSecondSupportDisjoint⟩ =>
    ⟨J ∪ J', show renameDigits g (renameDigits h Z) = Z by rw [hSecondRenamingFixesVariable, hRenamedVariableEq],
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
    · simp only [D, Set.ofPred_forall]; exact isClosed_iInter fun h => isClosed_iInter fun _ =>
        hC.closed.preimage (isometry_smul X h).continuous
    · rw [smul_geodesic_interpolate h x y ht]; exact hC.convex _ (hx h hH) _ (hy h hH) t ht
  have hfix : proj D (proj F u) ∈ F := fun h hH => by
    rw [isometry_proj_eq_proj_image (isometry_smul X h) hD, show (fun z => h • z) '' D = D from Set.ext fun z =>
      ⟨fun ⟨w, hw, e⟩ k hk => e ▸ (smul_smul k h w).symm ▸ hw _ (H.mul_mem hk hH),
        fun hz => ⟨h⁻¹ • z, fun k hk => (smul_smul k h⁻¹ z) ▸ hz _ (H.mul_mem hk (H.inv_mem hH)),
          smul_inv_smul h z⟩⟩, (proj_mem_closed_geodesic_convex hF u) h hH]
  rw [← eq_proj_of_dist_le hF hfix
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
  have hy' : IsGeneratedAwayFiltration W I y := hy.complCoordPartition hd
  have hK := (is_closed_cone_generated_away (W := W) I).1.is_nonempty_closed_geodesic_convex (is_closed_cone_generated_away I).2
  have D {v v'} (a : IsGeneratedAwayFiltration W I v) (b : IsGeneratedAwayFiltration W I v') : dist (x ⊞₂ v) (x ⊞₂ v') = dist v v' :=
    (box_dist_assoc_of_away (B := ⟨1, I⟩) hN (by simpa [DigitBlock.IsFinitelySupportedSubspace] using hx) (by simpa [DigitBlock.IsOffDivisor] using a)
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
    rw [cone_pairing_comm u (x ⊞₂ w), cone_pairing_comm u (x ⊞₂ w'), cone_pairing_comm u] at this; rw [e]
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
  · have := pairing_sum_le_pairing_box (x ⊞₂ projGloballyFixed y) x y; have := pairing_sum_le_pairing_box x x (projGloballyFixed y); have := pairing_sum_le_pairing_box y x (projGloballyFixed y)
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
  have r := step ⟨m.1, (shift m.2 m.4 f).1, m.3.mono (determined_by_refl _) fun _ _ e => by simp_all [commonRefinement], (shift m.2 m.4 f).2⟩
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
  nlinarith [show 0 ≤ dist x a from dist_nonneg, dist_sq_eq_norm_sq_sub_pairing x a,
    OrthogonalFiltrationGeometry.pairing_box_translate_expand x y a b,
    sq_nonneg (dist x a - dist (x ⊞₂ b) p), pow_le_pow_left₀ (radial_norm_nonneg _) hA 2,
    pairing_eq_zero_of_disjoint_support hd hN hx hb, pairing_eq_zero_of_disjoint_support hd hN₀ ha hb,
    pairing_eq_zero_of_disjoint_support hd hN₀ ha hy, cone_pairing_comm y a]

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
  have e := proj_eq_self_of_mem_closed_convex
    ((fixed_over_variable_is_closed_cone _).elim IsBoxCone.is_nonempty_closed_geodesic_convex) f₁
  simpa [projFixedOverVariable, e, n₁] using dist_proj_joint_box_le_of_indep h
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
/-- For an equivariant family and a context-fixed reference, the shear bound for one independent uniform input implies the bound for all such inputs. -/
theorem approx_shift_of_one_uniform_witness {δ : ℝ} {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : DigitSampleSpace → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : IsFixedOverVariable Z y) {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : HasApproxShiftInvariance δ x Z f y := by
  intro E' u i
  rcases StabilizerProjection.exists_renaming_of_fiber_card_eq hE u hi i with ⟨g, rfl, e⟩
  rw [← dist_smul g] at h
  simp_all [smul_box_eq, hx _ _ (shift hE hi f).1, hx _ _ hE, hy g e, funext_iff, Function.comp_def]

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
  simpa using h E u i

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
  exact t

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
      all_goals first | assumption | simp [IsDeterminedBy]; grind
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