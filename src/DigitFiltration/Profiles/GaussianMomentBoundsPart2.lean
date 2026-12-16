module

public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Equivariance.PrimePowerActions

/-! Derives Gaussian even-moment bounds for weighted digit sums and controls shifted stabilizer projections and interval restrictions. -/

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
theorem is_box_cone_of_additive_cone (h : IsFlatSubcone 𝒦) : IsBoxCone 𝒦 := h.is_box_cone_of_additive_cone
@[simp] theorem finset_box_fold_empty (u : σ → X) : finsetBoxFold ∅ u = 0 := by simp
theorem finset_box_fold_congr_on (h : ∀ i ∈ s, u i = v i) : finsetBoxFold s u = finsetBoxFold s v := DigitFiltrations.finset_box_fold_congr_on h
theorem box_interchange_of_pairing_representers (h : IsFlatSubcone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := h.box_translate_swap_middle hx hy hz hw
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
