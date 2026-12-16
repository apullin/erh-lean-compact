module

public import Shukta.DigitFiltration.Profiles.FiberFieldExpansion

/-! Expresses extended partition filtrations through support complements and proves additivity of block pairings under stabilizer fixedness. -/

@[expose] public section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space IndexedPartitionFiltration RankedSubspaceSystem DigitProbabilityLemmas

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} {I J : Finset RichIndex}

private theorem realization_compatible_disjoint_pair {x} (hx : x.IsSupportedFiltration I) (h : Disjoint I J) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates J)) (digitSupportComplement W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.realizations_orthogonal_of_disjoint hx (isSupported_stepFiltration le_rfl) h) (W.realizations_orthogonal_of_disjoint hx (isSupported_negUnitStep le_top) h)).trans (add_zero 0)

theorem partition_union_eq_box_of_disjoint (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) = kernelPartitionFiltration W (restrictDigitCoordinates I) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates J) := by
  simpa [kernelPartitionFiltration, ker_joint_eq_inf, ker_restrict_digit_coordinates, coordinate_setoid_union_eq_inf] using (partition_joint_eq_box_of_indep
    (indep_of_disjoint_coordinate_support (depends_on_restrict_digit_coordinates I) (depends_on_restrict_digit_coordinates J) hd)).1

theorem complement_union_eq_box_of_disjoint (hd : Disjoint I J) : digitSupportComplement W (I ∪ J) = digitSupportComplement W I ⊞₂ digitSupportComplement W J := by
  refine (congrArg W.F ?_).trans <| W.add I J _ _ (isSupported_negUnitStep le_top) (isSupported_negUnitStep le_top) hd
  funext; simp [negUnitStepFiltration, add, agreeOutside_union_eq_sup]; split_ifs <;> simp

theorem partition_and_support_complement_opposite I : ValuedFiltration.IsOppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) :=
  W.box_complement_of_support_pair I

theorem complement_eq_partition_box_union (hd : Disjoint I J) : digitSupportComplement W I = kernelPartitionFiltration W (restrictDigitCoordinates J) ⊞₂ digitSupportComplement W (I ∪ J) := by
  rw [complement_union_eq_box_of_disjoint hd, cone_box_comm]
  exact (FlatLocus.box_cancel_opposite_translation ((cone_box_comm _ _).trans (partition_and_support_complement_opposite J))
    (realization_compatible_disjoint_pair (isSupported_negUnitStep le_top) hd).symm).symm

/-- A partition filtration is recovered by pairing the extended partition with the complement of the added coordinates. -/
theorem partition_filtration_eq_box_complement (hd : Disjoint I J) : kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates (I ∪ J)) ⊞₂ digitSupportComplement W J := by
  rw [partition_union_eq_box_of_disjoint hd]; exact (FlatLocus.box_cancel_opposite_translation (partition_and_support_complement_opposite J) (realization_compatible_disjoint_pair (isSupported_stepFiltration le_rfl) hd)).symm

theorem generated_step_compatible_support_pair {S} (h : S ∈ W.M.generatedSubspaceClosure (supportedStepSet HasFiniteFiltrationSupport W.F I) Unit) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  refine compatible_of_mem_generated_closure (partition_and_support_complement_opposite I) (W.realization_mean_zero_and_norm ⟨I, isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro _ ⟨x, a, -, hx, rfl⟩
  exact add_zeroFiltration_right x ▸ W.disjoint_sum_balanced_on_support hx isSupported_zeroFiltration disjoint_bot_right a

theorem away_subspace_compatible_support_pair {S} (h : IsGeneratedAwaySubspace W I S) :
    ValuedFiltration.IsSplitElement (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) S := by
  refine compatible_of_mem_generated_closure (partition_and_support_complement_opposite I) (W.realization_mean_zero_and_norm ⟨I, isSupported_stepFiltration le_rfl⟩).1 ?_ h
  rintro _ ⟨_, hd, x, a, -, hx, rfl⟩
  exact (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.2 (realization_compatible_disjoint_pair hx hd.symm) a

theorem IsFixedOffCoordinates.pairwise_split [W.IsDense] {y : W.M.F} (h : IsFixedOffCoordinates I y) :
    ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) y := by
  obtain ⟨α, α₀, α₁⟩ := FilteredSubspaceSystem.IsDense.has_nontrivial_field_element W
  rw [(partition_and_support_complement_opposite I).is_split_along_iff_flat_locus]
  refine (isClosed_flat_locus _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨J, z, hz, -, hJ⟩ := exists_finite_step_support_approx y (half_pos hε)
  have hd : Disjoint I (J \ I) := disjoint_sdiff_self_right
  have o := partition_and_support_complement_opposite (W := W) (J \ I)
  have o' := (cone_box_comm _ _).trans o
  have u := partition_and_support_complement_opposite (W := W) (I ∪ J \ I)
  have pm := partition_union_eq_box_of_disjoint (W := W) hd ▸ FlatLocus.box o (realization_compatible_disjoint_pair (isSupported_stepFiltration le_rfl) hd) (mem_flat_locus_of_box_eq_zero o)
  have pm' := complement_union_eq_box_of_disjoint (W := W) hd ▸ FlatLocus.box o (realization_compatible_disjoint_pair (isSupported_negUnitStep le_top) hd) (mem_flat_locus_of_box_eq_zero o').symm
  have := (box_opposite_pairs_in_common_flat o' u pm.symm pm'.symm).2 _ (o.is_split_along_iff_flat_locus.1 (proj_flat_locus_preserves_compat α₀ α₁ o (W.realization_mean_zero_and_norm ⟨_, isSupported_stepFiltration le_rfl⟩).1 u
    (o.is_split_along_iff_flat_locus.2 pm) (o.is_split_along_iff_flat_locus.2 pm') (away_subspace_compatible_support_pair <| h.complCoordPartition hd.symm ·))).symm (proj_mem_closed_geodesic_convex (closed_geodesic_convex_flat_locus u) y)
  rw [← partition_filtration_eq_box_complement hd, cone_box_comm, ← complement_eq_partition_box_union hd] at this
  exact ⟨_, this, (dist_proj_le_dist_of_mem (closed_geodesic_convex_flat_locus u) y (u.is_split_along_iff_flat_locus.1 fun t ↦ generated_step_compatible_support_pair
    (generated_subspace_closure_mono (generating_steps_mono_support (by simp)) (generated_subspace_mem_closure (hJ t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩

namespace DigitBlock

theorem Is.top {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : B.top W = kernelPartitionFiltration W Z :=
  (congrArg (W.F ∘ F) h).symm

theorem partition_filtration_eq_box_complement (B : DigitBlock) : B.top W = B.g • kernelPartitionFiltration W (restrictDigitCoordinates B.I) :=
  (smul_partitionFiltration B.g (local_restrict_digit_coordinates B.I)).symm

theorem opposite_pairs (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_smul_action B.g (partition_and_support_complement_opposite B.I)

theorem move_block_filtration_pair g (B : DigitBlock) :
    (B.move g).top W = g • B.top W ∧ (B.move g).negateInput W = g • B.negateInput W := by
  simp [partition_filtration_eq_box_complement, negateInput, move, mul_smul]

theorem block_complement_eq_of_support_eq {B B' : DigitBlock} (h : B.offBlockSetoid = B'.offBlockSetoid) : B.negateInput W = B'.negateInput W := by
  simp [negateInput, digitSupportComplement, smul_realization_eq_realization_move _ ⟨_, isSupported_negUnitStep le_top⟩]
  congr 1; funext; simp [IndexedPartitionFiltration.move, negUnitStepFiltration]
  split_ifs <;> simp_all [offBlockSetoid, PartitionSupport.partition_move_bot, PartitionSupport.partition_move_top]

theorem generated_away_iff_of_block_eq {B B'} (h : quadraticEnergyBound B' = quadraticEnergyBound B) (h' : offBlockSetoid B' = offBlockSetoid B) {y}
    (hy : B.IsOffDivisor W y) : B'.IsOffDivisor W y := by
  have back {V U} (e : ConstraintTerm.move B'.g.1 U = ConstraintTerm.move B.g.1 V) : ConstraintTerm.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg _ e).symm.trans (HasSpliceSupportBounds.partition_move_symm_move _ U)
  simpa [IsOffDivisor, smul_smul] using hy.move (back h) (back h')

theorem finitely_supported_top (B : DigitBlock) : B.IsFinitelySupportedSubspace (B.top W) ∧ B.IsFinitelySupportedSubspace (B.negateInput W) := by
  simp [IsFinitelySupportedSubspace, partition_filtration_eq_box_complement, negateInput]
  exact ⟨realization_supported_of_input_support (isSupported_stepFiltration le_rfl), realization_supported_of_input_support (isSupported_negUnitStep le_top)⟩

theorem IsSplitCodimOne.symm {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.IsSplitCodimOne B₂ B₁ :=
  let ⟨g, I, J, hd, h⟩ := h
  ⟨g, J, I, hd.symm, by simp_all [Finset.union_comm]⟩

theorem IsSplitCodimOne.endpointBounds {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.negateInput W = B₁.negateInput W ⊞₂ B₂.negateInput W ∧ B₁.negateInput W = B₂.top W ⊞₂ B.negateInput W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  simp [top, *, block_complement_eq_of_support_eq h', block_complement_eq_of_support_eq h₁', block_complement_eq_of_support_eq h₂']
  simp [← top.eq_1, partition_filtration_eq_box_complement, negateInput, ← smul_box_eq, ← partition_union_eq_box_of_disjoint hd,
    ← complement_union_eq_box_of_disjoint hd, ← complement_eq_partition_box_union hd]

theorem IsSplitCodimOne.complCoordPartition {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B.IsOffDivisor W y) :
    B₁.IsOffDivisor W y :=
  let ⟨_, _, _, _, h₁, h₁', _, _, h, h'⟩ := h
  generated_away_iff_of_block_eq h₁ h₁' ((generated_away_iff_of_block_eq h.symm h'.symm hy).mono le_sup_left)

theorem is_closed_cone_away_from_block (B : DigitBlock) : IsBoxCone {y | B.IsOffDivisor W y} ∧ IsClosed {y | B.IsOffDivisor W y} := by
  obtain ⟨⟨⟩, h⟩ := is_closed_cone_generated_away (W := W) B.I
  exact ⟨by constructor <;> simp_all [IsOffDivisor, digit_smul_zero, smul_comm, smul_box_eq], h.preimage (continuous_const_smul _)⟩

theorem compatible_of_generated_away_block {B : DigitBlock} {y} (h : B.IsOffDivisor W y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_compatible_smul_action B.g fun a ↦ away_subspace_compatible_support_pair (h a)

end DigitBlock

variable [W.IsDense]

theorem DigitBlock.IsSplitCodimOne.generated_away_of_split_other_block {B B₁ B₂ : DigitBlock} (h : B.IsSplitCodimOne B₁ B₂) {y : W.M.F} (hy : B₂.IsFinitelySupportedSubspace y) :
    B₁.IsOffDivisor W y :=
  let ⟨_, _, _, hd, h₁, h₁', h₂, h₂', _⟩ := h
  generated_away_iff_of_block_eq h₁ h₁' (((partition_iff_of_coordPartition h₂ h₂' y).1 hy).complCoordPartition hd)

theorem IsFixedOverVariable.complCoordPartition {Z : DigitSampleSpace → Γ} {y} (h : IsFixedOverVariable Z y) {B : DigitBlock} (integerNodeProjectiveConv : B.IsLocalOffBlock Z) : B.IsOffDivisor W y :=
  let ⟨⟨_, hJ⟩, hle⟩ := move_block_inv_eq_base B ▸ local_off_moved_block integerNodeProjectiveConv B.g⁻¹
  ((h.smul B.g⁻¹).fixed_off_of_depends_on (depends_on_iff_kernel_support.2 (agreeOn_sdiff_eq_sup _ _ ▸ sup_le (depends_on_iff_kernel_support.1 hJ) hle))).complCoordPartition disjoint_sdiff_self_right

theorem DigitBlock.compatible_of_block_supported {B : DigitBlock} {y : W.M.F} (h : B.IsFinitelySupportedSubspace y) : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y :=
  by simpa [partition_filtration_eq_box_complement, negateInput] using opposite_compatible_smul_action B.g h.pairwise_split

/-- Pairing with the partition filtration distributes over convolution for filtrations fixed by the indicated partition. -/
theorem DigitBlock.pairing_partition_box_eq_add {B : DigitBlock} {x y} (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsFinitelySupportedSubspace y) :
    conePairing (B.top W) (x ⊞₂ y) = conePairing (B.top W) x + conePairing (B.top W) y :=
  (opposite_pairs B).pairing_box_eq_add_of_flat_locus (compatible_of_block_supported hx) (compatible_of_block_supported hy)

theorem pairing_partition_box_eq_add [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) {x y : W.M.F} (hx : IsFixedOverVariable E x)
    (hy : IsFixedOverVariable E y) :
    conePairing (kernelPartitionFiltration W E) (x ⊞₂ y) = conePairing (kernelPartitionFiltration W E) x + conePairing (kernelPartitionFiltration W E) y := by
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up (exists_uniform_indep_of_local Unit hE.1).choose_spec.2.symm
  rw [← hB.top]
  exact DigitBlock.pairing_partition_box_eq_add (hx.on hB.ge) (hy.on hB.ge)

end Shukta.DigitFiltrations
