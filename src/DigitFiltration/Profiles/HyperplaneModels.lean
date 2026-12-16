module

public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Replication.IndependentCones
import Filtration.Partition.EntropyInputs

/-! Constructs equivariant hyperplane filtrations from finite kernel partitions and transports weighted digit models between embeddings. -/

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

theorem fiber_dist_le_sum_entries_dist (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (realPlaceFourierKernel p N z s) (realPlaceFourierKernel p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (dist_projective_conv_le p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (primePointEmbedding p).injective _]

theorem fiber_congr_on_finset (h : ∀ v ∈ N, z v = z' v) (s) : realPlaceFourierKernel p N z s = realPlaceFourierKernel p N z' s := by
  refine projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  simp only [Function.leftInverse_invFun (primePointEmbedding p).injective w, h w hw]

open ValuedFiltration Finset in
theorem fiber_box_smul_opposite {n n' : M.F} (hn : IsOppositeFiltration n n') (hk : ∀ v ∈ N, IsSplitAlongFiltration n n' (z v))
    c (s) :
    realPlaceFourierKernel p N (fun v ↦ z v ⊞₂ c • n) s = realPlaceFourierKernel p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (primePointEmbedding (K := PrimeFieldClosure p) p),
      IsSplitAlongFiltration n n' (z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
    rintro _ statusFlagWeight; obtain ⟨w, hw, rfl⟩ := mem_map.1 statusFlagWeight
    simpa [Function.leftInverse_invFun (primePointEmbedding p).injective w] using hk w hw
  unfold realPlaceFourierKernel
  rw [projective_conv_box_smul_common p _ _ _ hn hk' fun _ ↦ c]
  simp [sum_const, card_map, nsmul_eq_mul]

end SpecialFiberModel

open SpecialFiberModel

variable {W : PrimeFiberFilteredSystem p}

theorem smul_fiber_eq_fiber_smul (g : DigitRenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • realPlaceFourierKernel p N z s = realPlaceFourierKernel p N (fun v ↦ g • z v) s :=
  (projective_conv_map_hom _ _ _ _ (W.act.hom g) (W.subspace_action_preserves_rank g Unit)).symm

theorem is_fiber_cone_common_fixed (S : Set DigitRenamingGroup) : IsFiberCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(common_fixed_set_is_closed_cone S).1, (common_fixed_set_is_closed_cone S).2, fun N z s hz g hg ↦ by
    rw [smul_fiber_eq_fiber_smul]; exact fiber_congr_on_finset N (fun v statusFlagWeight ↦ hz v statusFlagWeight g hg) s⟩

theorem is_fiber_cone_variable_fixed {Γ} (Z : DigitSampleSpace → Γ) : IsFiberCone {y : W.M.F | IsFixedOverVariable Z y} :=
  is_fiber_cone_common_fixed {g | renameDigits g Z = Z}

/-- An independent uniform partition term passes through the fiber operation with its scale multiplied by the number of inputs. -/
theorem fiber_box_indep_scaled_partition [W.IsDense] {Γ Δ} [Fintype Γ] {T : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hT : IsLocallyUniform T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (c : ℝ≥0) (s) :
    realPlaceFourierKernel p N (fun v ↦ y v ⊞₂ c • kernelPartitionFiltration W T) s = realPlaceFourierKernel p N y s ⊞₂ ((N.card : ℝ≥0) * c) • kernelPartitionFiltration W T := by
  obtain ⟨B, hB, hoff⟩ := hT.exists_lift_of_slice_tuple_mem_up h
  rw [← hB.top (W := W)]
  exact fiber_box_smul_opposite N (DigitBlock.opposite_pairs B) (fun v statusFlagWeight ↦ DigitBlock.compatible_of_generated_away_block ((hy v statusFlagWeight).complCoordPartition hoff)) c s

open Set Metric in
/-- The graph of limits along a sequence of actions is a pair fiber cone. -/
theorem SpecialFiberModel.is_pair_fiber_cone_action_limit (g : ℕ → DigitRenamingGroup) :
    IsPairFiberCone {q : W.M.F × W.M.F | Tendsto (fun n ↦ g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h ↦ ?_, fun x x' y y' hx hy ↦ ?_, ?_, fun N z z' s h ↦ ?_⟩
  · simpa only [mem_ofPred_eq, digit_smul_zero] using tendsto_const_nhds
  · simp only [mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((continuous_cone_smul.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hx.add hy)
    rw [smul_box_eq]; exact dist_box_le_sum_dist _ _ _ _
  · refine isClosed_of_closure_subset fun q hq ↦ tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨q', hq', hd⟩ := mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using tendsto_finsetSum N fun v statusFlagWeight ↦ tendsto_iff_dist_tendsto_zero.1 (h v statusFlagWeight))
    rw [smul_fiber_eq_fiber_smul]; exact fiber_dist_le_sum_entries_dist N _ _ s

namespace DigitFiltrationModel

variable (B : DigitFiltrationModel p W.M) (g : DigitRenamingGroup)

theorem rank_preserved_by_moved_digit_model ι [Fintype ι] (S : B.M₀.Sub ι) :
    RankedSubspaceSystem.subspaceRank (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = RankedSubspaceSystem.subspaceRank S :=
  (W.subspace_action_preserves_rank g ι _).trans (B.subspaceRank ι S)

def move : DigitFiltrationModel p W.M := { B with φ := (W.act.hom g).comp B.φ, subspaceRank := B.rank_preserved_by_moved_digit_model g }

theorem stepFiltration_move_eq (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F; split_ifs; exacts [rfl, (digit_smul_zero g).symm]

theorem move_digitModel_H (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H; split_ifs; exacts [rfl, (digit_smul_zero g).symm]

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
  simp only [HasPrimeSupportInClosedInterval, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem digit_coordinate_finset_union (s t : Finset ℕ) : replicatedSupport p ι (s ∪ t) = replicatedSupport p ι s ∪ replicatedSupport p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem replicatedSupport_disjoint {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (replicatedSupport p ι s) (replicatedSupport p ι t) :=
  (Finset.disjoint_image fun _ _ hab ↦ ι.injective (congrArg Prod.snd hab)).2 h

theorem linear_digit_eq_linearCombination (d : DigitVector p) ω :
    constraintProjection p ι d ω = Finsupp.linearCombination (ZMod p) (fun l ↦ tensorFunctional p (ι l) ω) d := rfl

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
  Finsupp.sum_congr fun l hl ↦ by rw [h l hl]

theorem linear_digit_dependsOn_support {d : DigitVector p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (constraintProjection p ι d) (replicatedSupport p ι s : Set RichIndex) := fun _ _ h' ↦ linear_digit_eq_of_agree_on_support fun _ hl ↦
  modular_digit_eq_iff_coordinate_eq.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem linear_digit_variable_local (d : DigitVector p) : Loc (constraintProjection p ι d) := ⟨_, linear_digit_dependsOn_support (subset_refl _)⟩

theorem kernel_evaluation_dependsOn_support (s : Finset ℕ) (φ : DigitCovector p) :
    DependsOn (digitEvaluationFamily ι (hyp s φ)) (replicatedSupport p ι s : Set RichIndex) :=
  fun _ _ h ↦ funext fun d ↦ linear_digit_dependsOn_support d.2.1 h

theorem linear_digit_agreement_of_mem_span {S : Set (DigitVector p)} {ω ω'} (h : ∀ d ∈ S, constraintProjection p ι d ω = constraintProjection p ι d ω')
    {d} (hd : d ∈ Submodule.span (ZMod p) S) : constraintProjection p ι d ω = constraintProjection p ι d ω' := by
  rw [linear_digit_eq_linearCombination, linear_digit_eq_linearCombination]
  exact LinearMap.eqOn_span' (fun x hx ↦ by rw [← linear_digit_eq_linearCombination, ← linear_digit_eq_linearCombination]; exact h x hx) hd

theorem partition_eq_of_subset_span_singleton {S : Set (DigitVector p)} {d} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : kernelPartitionFiltration W (digitEvaluationFamily ι S) = kernelPartitionFiltration W (constraintProjection p ι d) :=
  partitionFiltration_eq_of_mutual_factor (fun _ _ hω ↦ funext fun x ↦ linear_digit_agreement_of_mem_span (S := {d}) (by simpa using hω) (h x.2))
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
    simp only [commonRefinement, Prod.mk.injEq] at hω
    funext ⟨d, hKernelVectorSupport, hFunctionalVanishes⟩
    have hsplit := filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l ↦ ¬ l ∈ s).support ⊆ t := fun l hl ↦ by
      rw [support_filter, mem_filter] at hl
      exact (mem_union.1 (hKernelVectorSupport hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl ↦ by rw [support_filter, mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, dual_apply_zero_of_support fun l hl ↦ h l (hd₂ hl), add_zero, hFunctionalVanishes] at this
    show constraintProjection p ι d ω = constraintProjection p ι d ω'
    rw [← hsplit, congrFun (hom_eval_add ι _ _) ω, congrFun (hom_eval_add ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (linear_digit_eq_of_agree_on_support fun l hl ↦ (coord_partition_eq_iff_digits_eq ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [commonRefinement, Prod.mk.injEq]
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
    HasPrimeSupportInClosedInterval t φ := fun l hl ↦ h l fun hls ↦ hl (hst hls)

theorem eventually_dual_supported_range {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) :
    ∀ᶠ n in atTop, HasPrimeSupportInClosedInterval (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.2
  exact eventually_atTop.2 ⟨N, fun n hn l hl ↦ hN l (by simp at hl; omega)⟩

open Finset in
private theorem exists_initial_support_of_finite_support {s : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) :
    ∃ n, HasPrimeSupportInClosedInterval (range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl ↦
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hl))⟩

theorem HasPrimeSupportInClosedInterval.valid_of_supported_dual_ne_zero {s : Finset ℕ} {φ : DigitCovector p} (h : HasPrimeSupportInClosedInterval s φ) (h₀ : φ ≠ 0) : IsFiniteNonzeroCovector p φ :=
  let ⟨n, hn⟩ := exists_initial_support_of_finite_support h
  ⟨h₀, eventually_atTop.2 ⟨n, fun m hm ↦ hn m (by simpa using hm)⟩⟩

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
      · subst hm; simpa [coordinateCovector] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h ↦ hm (by simpa using d.2.1 h)
    simp [digitEvaluationFamily, hd, constraintProjection]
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

theorem generated_subspace_action_eq_smul (g : finitaryDigitAutomorphisms p) (y : W.M.F) : (generated_subspace_action W ι).actOnFiltration2 g y = reindexSubspace ι g • y := rfl

open Finset Finsupp in
theorem initial_support_preserved_by_action {g : finitaryLinearAutomorphismGroup (ZMod p)} {n : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) {d} (hd : HasInitialDigitSupport p n d) :
    HasInitialDigitSupport p n (g.1 d) := by
  have hle : supported (ZMod p) (ZMod p) (↑(range n) : Set ℕ) ≤
      (supported (ZMod p) (ZMod p) (↑(range n) : Set ℕ)).comap
        ((g : DigitVector p ≃ₗ[ZMod p] DigitVector p) : DigitVector p →ₗ[ZMod p] DigitVector p) := by
    nth_rw 1 [supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ ↦
      e ▸ coe_subset.2 (hg.2 l (mem_range.1 hl))
  exact coe_subset.1 (hle ((mem_supported _ _).2 (coe_subset.2 hd)))

/-- Acting by a finitary automorphism on a hyperplane filtration transforms the functional by precomposition with its inverse. -/
theorem smul_hyperplaneFiltration_dual_action [W.IsDense] (g : finitaryDigitAutomorphisms p) {φ} (hφ : IsFiniteNonzeroCovector p φ) :
    reindexSubspace ι g • hyperplaneFiltration W ι φ = hyperplaneFiltration W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show finitaryDigitAutomorphisms p ≤ finitaryLinearAutomorphismGroup (ZMod p) from fun _ h ↦ h)
  obtain ⟨n, hg, hg', hn⟩ := ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (inc g)).and
    ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (inc g⁻¹)).and (eventually_dual_supported_range hφ))).exists
  have hn' : HasPrimeSupportInClosedInterval (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl ↦ by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [hyperplane_eq_finite_of_supported hn, hyperplane_eq_finite_of_supported hn', smul_hyperplane_realization, finiteHyperplaneFiltration,
    smul_complement_of_supported_renaming (g := reindexSubspace ι g) (I := replicatedSupport p ι (Finset.range n)) (finitary_renaming_on_prefix_support ι two_le_residue_prime hg)]
  congr 1
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ funext fun d ↦ ?_) (fun ω ω' h ↦ funext fun d ↦ ?_)
  · have key := congrFun h ⟨g.1 d.1, initial_support_preserved_by_action hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (linear_digit_action_eq (ι := ι) g d.1)
    simp only [digitEvaluationFamily, renameDigits, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, initial_support_preserved_by_action hg' d.2.1, d.2.2⟩
    have e := congrFun (linear_digit_action_eq (ι := ι) g (g.1.symm d.1))
    simp only [digitEvaluationFamily, renameDigits, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem hyperplaneFiltration_smul_nonzero {c : ZMod p} (hc : c ≠ 0) (φ : DigitCovector p) : hyperplaneFiltration W ι (c • φ) = hyperplaneFiltration W ι φ := by
  have hs : {n | HasPrimeSupportInClosedInterval (Finset.range n) (c • φ)} = {n | HasPrimeSupportInClosedInterval (Finset.range n) φ} := by
    ext n; simp [HasPrimeSupportInClosedInterval, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s ↦ by ext d; simp [hyp, hc]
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
  partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ by simp only [h]) fun _ _ h ↦ mul_left_cancel₀ hc h

theorem partition_linear_digit_add_box {d d' : DigitVector p} (h : LinearIndependent (ZMod p) ![d, d']) :
    kernelPartitionFiltration W (constraintProjection p ι (d + d')) ⊞₂ kernelPartitionFiltration W (constraintProjection p ι d') =
      kernelPartitionFiltration W (constraintProjection p ι d) ⊞₂ kernelPartitionFiltration W (constraintProjection p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_of_independent_vectors (ι := ι) h')).2.2).1,
    ← (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_of_independent_vectors (ι := ι) h)).2.2).1]
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' e ↦ ?_) (fun ω ω' e ↦ ?_) <;>
    simp only [commonRefinement, Prod.mk.injEq, hom_eval_add] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

/-- A functional supported on two coordinates has filtration equal to the line of a kernel generator convolved with the coordinate complement. -/
theorem hyperplane_eq_line_box_complement {φ : DigitCovector p} (hφ : HasPrimeSupportInClosedInterval {0, 1} φ) {d : DigitVector p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    hyperplaneFiltration W ι φ = kernelPartitionFiltration W (constraintProjection p ι d) ⊞₂ digitSupportComplement W (replicatedSupport p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have hUniformFamilyEstimate : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h ↦ by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← hUniformFamilyEstimate]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans hUniformFamilyEstimate.symm⟩
  rw [hyperplane_eq_finite_of_supported hφ, finiteHyperplaneFiltration, partition_eq_of_subset_span_singleton hd hsub]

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
  have hA := hyperplane_eq_line_box_complement (W := W) (ι := ι) (φ := coordinateCovector p 0 + coordinateCovector p 1) (fun l hl ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hl
      simp [coordinateCovector, Ne.symm hl.1, Ne.symm hl.2]) ⟨partialInput, by simp [coordinateCovector, e]⟩ fun a b h ↦ ⟨a, by
      simp [coordinateCovector, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := hyperplane_eq_line_box_complement (W := W) (ι := ι) (d := e p 0) ((dual_coordinate_supported_singleton 1).mono (by simp))
    ⟨s0, by simp [coordinateCovector, e]⟩ fun a b h ↦ ⟨a, by simp [coordinateCovector, e] at h; simp [h]⟩
  have hC := hyperplane_eq_line_box_complement (W := W) (ι := ι) (d := e p 1) ((dual_coordinate_supported_singleton 0).mono (by simp))
    ⟨s1, by simp [coordinateCovector, e]⟩ fun a b h ↦ ⟨b, by simp [coordinateCovector, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 linearIndependent_digit_basis_pair
  have opposite_pairs := partition_and_support_complement_opposite (W := W) (replicatedSupport p ι {0, 1})
  have h := (cone_box_comm _ _).trans opposite_pairs
  have par := fun {y : W.M.F} (hy : IsFixedOffCoordinates (replicatedSupport p ι {0, 1}) y) ↦
    MetricCone.FlatLocus.symm ((opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 hy.pairwise_split)
  rw [hA, hB, hC, box_interchange_of_pairing_representers h (par (linear_digit_partition_supported partialInput)) (par (linear_digit_partition_supported s0)),
    box_interchange_of_pairing_representers h (par (linear_digit_partition_supported s1)) (par (linear_digit_partition_supported s0)),
    partition_linear_digit_add_box hi, digit_linear_form_smul, partition_mul_nonzero_eq (neg_ne_zero.2 one_ne_zero)]

def linearProductPullback (W : PrimeFiberFilteredSystem p) [W.IsDense] (ι : ℕ ↪ ℕ) : ProjectiveDigitRealization (generated_subspace_action W ι) where
  F d := kernelPartitionFiltration W (constraintProjection p ι d)
  H := hyperplaneFiltration W ι
  vector_equivariant g d _ := by rw [generated_subspace_action_eq_smul, smul_partitionFiltration _ (linear_digit_variable_local d), linear_digit_action_eq]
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
      ext; simp [replicatedSupport, exists_iff]
    rw [this]
    exact DigitBlock.block_complement_eq_of_support_eq offBlockSetoid
theorem exists_finitary_equiv_basis_zero {d} (hd : d ≠ 0) : ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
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
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := support_nonempty_iff.2 hd
      have h0 := notMem_support_iff.1 fun h ↦
        (mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [model_F_one_eq_digit_partition ne, smul_partitionFiltration _ (linear_digit_variable_local _)]
    have hDigitEquivarianceCondition : ∀ ω, constraintProjection p ι d (g.1.symm ω) = constraintProjection p ι d ω := fun ω ↦
      linear_digit_eq_of_agree_on_support fun l hl ↦ modular_digit_eq_iff_coordinate_eq.2 (congrFun (hI.renaming_inv.1 ω) ⟨_, eventually_preserved_condition l (hd' l hl)⟩)
    refine congrArg (kernelPartitionFiltration W) (funext fun ω ↦ ?_)
    have h₁ := congrFun hg ω
    simp only [renameDigits, Function.comp_apply, hom_eval_add, digit_linear_form_smul] at h₁ ⊢
    rw [h₁, hDigitEquivarianceCondition]
  · obtain ⟨n, hn⟩ := (eventually_dual_supported_range hφ).exists
    have hs : HasPrimeSupportInClosedInterval (Ico i n) φ := fun l hl ↦ (lt_or_ge l i).elim (hFunctionalVanishingPrefix l) fun h ↦
      hn l fun h' ↦ hl (mem_Ico.2 ⟨h, mem_range.1 h'⟩)
    rintro g rfl
    rw [model_H_one_eq_finite_hyperplane hφ.1 hs]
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
  · have hd : d ≠ 0 := fun h ↦ hd (by simp [HasInitialDigitSupport, h])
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
  have line : ∀ v, projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projectiveDigitVector v := fun v ↦ by
    induction v using OnePoint.rec <;> rfl
  refine measure_eq_of_fiber_norm_sq_le _ _ ?_ fun l ↦ le_of_eq ?_
  · have h := (profile_representation W ι').vector_pairing_eq_basis_pairing isDigitWeight_one isDigitWeight_one (digit_basis_vector_ne_zero 0)
    rw [move _ (digit_basis_vector_ne_zero 0) h₀, pairing_smul_eq, vector_pairing_eq_basis_pairing _ isDigitWeight_one isDigitWeight_one (digit_basis_vector_ne_zero 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [fiberNormSq, line, radialNorm]
    rw [← _root_.dist_smul (g n) _ 0, digit_smul_zero, smul_fiber_eq_fiber_smul]
    simp only [move _ (projective_vector_ne_zero _) (hn _), smul_comm (g n) l]
/-- Weighted line filtrations from different embeddings are transport realizations of the same fundamental weighted digit. -/
theorem F_eq_transport_from_base_digit (ι ι' : ℕ ↪ ℕ) {d} (hd : d ≠ 0) :
    (profile_representation W ι').F γ d = extendOnVariableOrbit (constraintProjection p ι (e p 0)) ((profile_representation W ι).F γ (e p 0)) (constraintProjection p ι' d) := by
  obtain ⟨h, rfl⟩ := exists_finitary_equiv_basis_zero hd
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
