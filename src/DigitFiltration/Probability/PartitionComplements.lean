module

public import DigitFiltration.Profiles.FiberFieldExpansion

/-! Expresses extended partition filtrations through support complements and proves additivity of block pairings under stabilizer fixedness. -/

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type}

section HasApproximateDigitReductions

variable {I J : Finset RichIndex}

private theorem coordinate_partitionFiltration_eq I : kernelPartitionFiltration W (restrictDigitCoordinates I) = W.F (IndexedPartitionFiltration.F (coordPartition I)) := by
  rw [kernelPartitionFiltration, ker_restrict_digit_coordinates]

section
local notation "FlatLocus" => Shukta.MetricCone.FlatLocus

open IndexedPartitionFiltration in
private theorem realization_compatible_disjoint_pair {I D : Finset RichIndex} {x} (hx : x.IsSupportedFiltration I)
    (h : Disjoint I D) : FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates D)) (digitSupportComplement W D) (W.F x) := by
  rw [coordinate_partitionFiltration_eq]
  show conePairing (W.F x) (W.F (F (coordPartition D))) + conePairing (W.F x) (W.F (negUnitStepFiltration ⊤ D)) = 0
  rw [W.realizations_orthogonal_of_disjoint hx (isSupported_stepFiltration le_rfl) h, W.realizations_orthogonal_of_disjoint hx (isSupported_negUnitStep le_top) h, add_zero]

private theorem partition_compatible_of_disjoint {I D : Finset RichIndex} (h : Disjoint I D) :
    FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates D)) (digitSupportComplement W D) (kernelPartitionFiltration W (restrictDigitCoordinates I)) :=
  coordinate_partitionFiltration_eq (W := W) I ▸ realization_compatible_disjoint_pair (IndexedPartitionFiltration.isSupported_stepFiltration le_rfl) h

end

theorem partition_union_eq_box_of_disjoint (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) = kernelPartitionFiltration W (restrictDigitCoordinates I) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates J) := by
  rw [← (partition_joint_eq_box_of_indep (indep_of_disjoint_coordinate_support (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I)
    (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates J) hd)).1, kernelPartitionFiltration, kernelPartitionFiltration, ker_joint_eq_inf, ker_restrict_digit_coordinates, ker_restrict_digit_coordinates, ker_restrict_digit_coordinates, coordinate_setoid_union_eq_inf]

open IndexedPartitionFiltration in
theorem complement_union_eq_box_of_disjoint (hd : Disjoint I J) : digitSupportComplement W (I ∪ J) = digitSupportComplement W I ⊞₂ digitSupportComplement W J := by
  refine (congrArg W.F (funext fun t ↦ ?_)).trans <|
    W.add I J _ _ (isSupported_negUnitStep le_top) (isSupported_negUnitStep le_top) hd
  simp only [negUnitStepFiltration, add, agreeOutside_union_eq_sup]; split_ifs <;> first | rfl | simp

theorem partition_and_support_complement_opposite I : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) :=
  coordinate_partitionFiltration_eq (W := W) I ▸ W.box_complement_of_support_pair I

theorem complement_eq_partition_box_union (hd : Disjoint I J) : digitSupportComplement W I = kernelPartitionFiltration W (restrictDigitCoordinates J) ⊞₂ digitSupportComplement W (I ∪ J) := by
  rw [complement_union_eq_box_of_disjoint hd, cone_box_comm]
  exact (FlatLocus.box_cancel_opposite_translation ((cone_box_comm _ _).trans (partition_and_support_complement_opposite J))
    (realization_compatible_disjoint_pair (IndexedPartitionFiltration.isSupported_negUnitStep le_top) hd).symm).symm

/-- A partition filtration is recovered by pairing the extended partition with the complement of the added coordinates. -/
theorem partition_filtration_eq_box_complement (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) ⊞₂ digitSupportComplement W J := by
  rw [partition_union_eq_box_of_disjoint hd]; exact (FlatLocus.box_cancel_opposite_translation (partition_and_support_complement_opposite J) (partition_compatible_of_disjoint hd)).symm

open IndexedPartitionFiltration in
theorem generated_step_compatible_support_pair {S} (h : S ∈ W.M.generatedSubspaceClosure (supportedStepSet HasFiniteFiltrationSupport W.F I) Unit) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  rw [coordinate_partitionFiltration_eq]
  refine RankedSubspaceSystem.compatible_of_mem_generated_closure (W.box_complement_of_support_pair I) (W.realization_mean_zero_and_norm ⟨I, isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [add_zeroFiltration_right] using
    W.disjoint_sum_balanced_on_support hx (isSupported_zeroFiltration (I := ∅)) (Finset.disjoint_empty_right I) a

theorem away_subspace_compatible_support_pair {S} (h : IsGeneratedAwaySubspace W I S) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  rw [coordinate_partitionFiltration_eq]
  refine RankedSubspaceSystem.compatible_of_mem_generated_closure (W.box_complement_of_support_pair I) (W.realization_mean_zero_and_norm ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [IndexedPartitionFiltration.add_comm', IndexedPartitionFiltration.add_zeroFiltration_right] using W.disjoint_sum_balanced_on_support (IndexedPartitionFiltration.isSupported_zeroFiltration (I := I)) hx hd a

open Finset RankedSubspaceSystem in
theorem IsFixedOffCoordinates.pairwise_split [W.IsDense] {y : W.M.F} (h : IsFixedOffCoordinates I y) :
    ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) y := by
  obtain ⟨α, α₀, α₁⟩ := FilteredSubspaceSystem.IsDense.has_nontrivial_field_element W
  rw [(partition_and_support_complement_opposite I).is_split_along_iff_flat_locus]
  refine (isClosed_flat_locus _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨J, z, hz, -, supportSubspaceClass⟩ := exists_finite_step_support_approx y (half_pos hε)
  have hID : Disjoint I (J \ I) := disjoint_sdiff
  have hDifferenceSupportOpposite := partition_and_support_complement_opposite (W := W) (J \ I)
  have hReversedComplementPair := (cone_box_comm _ _).trans hDifferenceSupportOpposite
  have hUnionDiffOpposite := partition_and_support_complement_opposite (W := W) (I ∪ J \ I)
  have pm := partition_union_eq_box_of_disjoint (W := W) hID ▸ FlatLocus.box hDifferenceSupportOpposite (partition_compatible_of_disjoint hID) (mem_flat_locus_of_box_eq_zero hDifferenceSupportOpposite)
  have pm' := complement_union_eq_box_of_disjoint (W := W) hID ▸
    FlatLocus.box hDifferenceSupportOpposite (realization_compatible_disjoint_pair (IndexedPartitionFiltration.isSupported_negUnitStep le_top) hID) (mem_flat_locus_of_box_eq_zero hReversedComplementPair).symm
  have hSubspaceComparison := proj_flat_locus_preserves_compat α₀ α₁ hDifferenceSupportOpposite
    (coordinate_partitionFiltration_eq (W := W) _ ▸ (W.realization_mean_zero_and_norm ⟨_, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩).1) hUnionDiffOpposite
    (hDifferenceSupportOpposite.is_split_along_iff_flat_locus.2 pm) (hDifferenceSupportOpposite.is_split_along_iff_flat_locus.2 pm') (away_subspace_compatible_support_pair <| IsFixedOffCoordinates.complCoordPartition h hID.symm ·)
  have hCombinedPairRelations := box_opposite_pairs_in_common_flat hReversedComplementPair hUnionDiffOpposite pm.symm pm'.symm
  have pairwise_split := (show ValuedFiltration.IsOppositeFiltration _ _ from hCombinedPairRelations.1).is_split_along_iff_flat_locus.2
    (hCombinedPairRelations.2 _ (hDifferenceSupportOpposite.is_split_along_iff_flat_locus.1 hSubspaceComparison).symm (proj_mem_closed_geodesic_convex (closed_geodesic_convex_flat_locus hUnionDiffOpposite) y))
  rw [← partition_filtration_eq_box_complement hID, cone_box_comm, ← complement_eq_partition_box_union hID] at pairwise_split
  refine ⟨_, (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 pairwise_split, (dist_proj_le_dist_of_mem (closed_geodesic_convex_flat_locus hUnionDiffOpposite) y
    (hUnionDiffOpposite.is_split_along_iff_flat_locus.1 fun t ↦ generated_step_compatible_support_pair (generated_subspace_closure_mono (generating_steps_mono_support ?_)
      (generated_subspace_mem_closure (supportSubspaceClass t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [union_sdiff_self_eq_union]; exact subset_union_right

end HasApproximateDigitReductions

namespace DigitBlock

private theorem move_bot_setoid (g : DigitRenamingGroup) : (⊥ : ConstraintTerm RichIndex).move g.1 = ⊥ :=
  Setoid.ext fun a b ↦ by rw [ConstraintTerm.move]; simp

private theorem move_top_setoid (g : DigitRenamingGroup) : (⊤ : ConstraintTerm RichIndex).move g.1 = ⊤ :=
  Setoid.ext fun a b ↦ by rw [ConstraintTerm.move]

theorem Is.top {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : B.top W = kernelPartitionFiltration W Z := by
  simp only [DigitBlock.top, kernelPartitionFiltration, show Setoid.ker Z = B.quadraticEnergyBound from h]

theorem partition_filtration_eq_box_complement (B : DigitBlock) : B.top W = B.g • kernelPartitionFiltration W (restrictDigitCoordinates B.I) := by
  rw [smul_partitionFiltration B.g (DigitProbabilityLemmas.local_restrict_digit_coordinates B.I)]
  simp only [top, kernelPartitionFiltration, ker_rename_digits, ker_restrict_digit_coordinates, quadraticEnergyBound]

theorem opposite_pairs (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
  (partition_filtration_eq_box_complement (W := W) B) ▸ opposite_smul_action B.g (partition_and_support_complement_opposite B.I)

theorem move_block_filtration_pair g (B : DigitBlock) :
    (B.move g).top W = g • B.top W ∧ (B.move g).negateInput W = g • B.negateInput W := by
  simp [partition_filtration_eq_box_complement, negateInput, move, mul_smul]

theorem block_complement_eq_of_support_eq {B B' : DigitBlock} (h : B.offBlockSetoid = B'.offBlockSetoid) : B.negateInput W = B'.negateInput W := by
  simp only [negateInput, digitSupportComplement]; repeat rw [smul_realization_eq_realization_move _ ⟨_, IndexedPartitionFiltration.isSupported_negUnitStep le_top⟩]
  congr 1; funext t; simp only [IndexedPartitionFiltration.move, IndexedPartitionFiltration.negUnitStepFiltration, top_inf_eq]
  split_ifs <;> first | exact h | rw [move_bot_setoid, move_bot_setoid] | rw [move_top_setoid, move_top_setoid]

theorem generated_away_iff_of_block_eq {B B' : DigitBlock} (h : B.quadraticEnergyBound = B'.quadraticEnergyBound) (h' : B.offBlockSetoid = B'.offBlockSetoid) y :
    B.IsOffDivisor W y ↔ B'.IsOffDivisor W y := by
  suffices ∀ {B B' : DigitBlock}, B.quadraticEnergyBound = B'.quadraticEnergyBound → B.offBlockSetoid = B'.offBlockSetoid → IsOffDivisor W B y → IsOffDivisor W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' statusFlagWeight hc hy
  have back {V U} (e : ConstraintTerm.move B.g.1 V = ConstraintTerm.move B'.g.1 U) : ConstraintTerm.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (ConstraintTerm.move (B'.g⁻¹).1) e).trans (congrArg (ConstraintTerm.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [IsOffDivisor, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    IsGeneratedAwayFiltration.move (back statusFlagWeight) (back hc) hy

theorem finitely_supported_top (B : DigitBlock) : B.IsFinitelySupportedSubspace (B.top W) ∧ B.IsFinitelySupportedSubspace (B.negateInput W) := by
  simp only [IsFinitelySupportedSubspace, partition_filtration_eq_box_complement, negateInput, inv_smul_smul, kernelPartitionFiltration, ker_restrict_digit_coordinates, digitSupportComplement]
  exact ⟨realization_supported_of_input_support (IndexedPartitionFiltration.isSupported_stepFiltration le_rfl), realization_supported_of_input_support (IndexedPartitionFiltration.isSupported_negUnitStep le_top)⟩

theorem IsSplitCodimOne.symm {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.IsSplitCodimOne B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem IsSplitCodimOne.endpointBounds {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.negateInput W = B₁.negateInput W ⊞₂ B₂.negateInput W ∧ B₁.negateInput W = B₂.top W ⊞₂ B.negateInput W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : DigitBlock} {I : Finset RichIndex} (statusFlagWeight : C.quadraticEnergyBound = ({ g := g, I := I } : DigitBlock).quadraticEnergyBound) :
      C.top W = g • kernelPartitionFiltration W (restrictDigitCoordinates I) := by simp only [top, statusFlagWeight]; exact partition_filtration_eq_box_complement _
  have neg {C : DigitBlock} {I : Finset RichIndex} (hc : C.offBlockSetoid = ({ g := g, I := I } : DigitBlock).offBlockSetoid) :
      C.negateInput W = g • digitSupportComplement W I := block_complement_eq_of_support_eq hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, partition_union_eq_box_of_disjoint hd, smul_box_eq]
  · rw [neg h', neg h₁', neg h₂', complement_union_eq_box_of_disjoint hd, smul_box_eq]
  · rw [neg h₁', top h₂, neg h', complement_eq_partition_box_union hd, smul_box_eq]


theorem IsSplitCodimOne.complCoordPartition {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B.IsOffDivisor W y) :
    B₁.IsOffDivisor W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (generated_away_iff_of_block_eq h₁ h₁' y).2
    (IsGeneratedAwayFiltration.mono ((generated_away_iff_of_block_eq h h' y).1 hy) Finset.subset_union_left)

theorem is_closed_cone_away_from_block (B : DigitBlock) : IsBoxCone {y | B.IsOffDivisor W y} ∧ IsClosed {y | B.IsOffDivisor W y} := by
  obtain ⟨cone, closed⟩ := is_closed_cone_generated_away (W := W) B.I
  refine ⟨⟨?_, fun c x hx ↦ ?_, fun x hx y hy ↦ ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (digit_smul_zero (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (action_commutes_with_weight_smul W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (smul_box_eq B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem compatible_of_inverse_action {B : DigitBlock} {y : W.M.F}
    (h : ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates B.I)) (digitSupportComplement W B.I) (B.g⁻¹ • y)) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y := by
  have activeFiberSum := opposite_compatible_smul_action B.g h
  rwa [smul_inv_smul, ← partition_filtration_eq_box_complement] at activeFiberSum

theorem compatible_of_generated_away_block {B : DigitBlock} {y} (h : B.IsOffDivisor W y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  compatible_of_inverse_action fun a ↦ away_subspace_compatible_support_pair (h a)

end DigitBlock

variable [W.IsDense]

theorem DigitBlock.IsSplitCodimOne.generated_away_of_split_other_block {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B₂.IsFinitelySupportedSubspace y) :
    B₁.IsOffDivisor W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (DigitBlock.generated_away_iff_of_block_eq h₁ h₁' y).2 (IsFixedOffCoordinates.complCoordPartition ((DigitBlock.partition_iff_of_coordPartition h₂ h₂' y).1 hy) hd)

theorem IsFixedOverVariable.complCoordPartition {Z : DigitSampleSpace → Γ} {y} (h : IsFixedOverVariable Z y) {B : DigitBlock} (integerNodeProjectiveConv : B.IsLocalOffBlock Z) : B.IsOffDivisor W y := by
  obtain ⟨⟨J, shift_scale_tendsto_atTop⟩, hle⟩ := DigitProbabilityLemmas.move_block_inv_eq_base B ▸ DigitProbabilityLemmas.local_off_moved_block integerNodeProjectiveConv B.g⁻¹
  have dep :=
    depends_on_iff_kernel_support.2 (agreeOn_sdiff_eq_sup J B.I ▸ sup_le (depends_on_iff_kernel_support.1 shift_scale_tendsto_atTop) hle)
  exact IsFixedOffCoordinates.complCoordPartition (fun k I' hr hdis ↦
    IsFixedOverVariable.smul h B.g⁻¹ k (Renaming.rename_eq_of_disjoint_support hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem DigitBlock.compatible_of_block_supported {B : DigitBlock} {y : W.M.F} (h : B.IsFinitelySupportedSubspace y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  DigitBlock.compatible_of_inverse_action (IsFixedOffCoordinates.pairwise_split h)

open DigitBlock in
/-- Pairing with the partition filtration distributes over convolution for filtrations fixed by the indicated partition. -/
theorem DigitBlock.pairing_partition_box_eq_add {B : DigitBlock} {x y} (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsFinitelySupportedSubspace y) :
    conePairing (B.top W) (x ⊞₂ y) = conePairing (B.top W) x + conePairing (B.top W) y :=
  ValuedFiltration.IsOppositeFiltration.pairing_box_eq_add_of_flat_locus (opposite_pairs B) (compatible_of_block_supported hx) (compatible_of_block_supported hy)

theorem pairing_partition_box_eq_add [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) {x y : W.M.F} (hx : IsFixedOverVariable E x)
    (hy : IsFixedOverVariable E y) :
    conePairing (kernelPartitionFiltration W E) (x ⊞₂ y) = conePairing (kernelPartitionFiltration W E) x + conePairing (kernelPartitionFiltration W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE <| indep_of_disjoint_coordinate_support
    (Z' := fun _ ↦ ()) (I' := ∅) hI (fun _ _ _ ↦ rfl) I.disjoint_empty_right
  rw [← DigitBlock.Is.top hB]
  exact DigitBlock.pairing_partition_box_eq_add (IsFixedOverVariable.on hx hB.ge) (IsFixedOverVariable.on hy hB.ge)

end Shukta.DigitFiltrations
