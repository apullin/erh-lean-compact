module

public import Filtration.Partition.EntropyInputs
public import Filtration.Partition.QuantileGeometry
public import RankedSubspace.IndependentSublattices
import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.OppositePairings

/-! Develops isometric group actions on filtered subspace systems and describes the generated subspaces and Gaussian ranks of realized steps. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

open RankedSubspaceSystem in
structure FilteredSubspaceSystem (K : Type) [Field K] where
  M : RankedSubspaceSystem.{0} K
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration RichIndex → M.F
  act : SubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) M.toSubspaceSystem
  subspace_action_preserves_rank : ∀ g ι [Fintype ι] (S : M.Sub ι), subspaceRank (M := M) ((act.hom g).app ι S) = subspaceRank S
  realization_step_equivariant : ∀ (g : finiteRenamingGroup RichIndex) (x : IndexedPartitionFiltration RichIndex) a, x.HasFiniteFiltrationSupport → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport F
  normal : ∀ x x' : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport → ∃ p q r, ∀ a b,
    subspaceRank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTailProb p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : IndexedPartitionFiltration RichIndex), ξ ≠ 0 → x.HasFiniteFiltrationSupport → F (x.scaleFiltration ξ) = ξ • F x
  add : ∀ I I' (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → F (x.lift ϱ I) = (ϱ • F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ F x
  common_lift_preserves_distance : ∀ (ϱ : ℝ≥0) I (x x' : IndexedPartitionFiltration RichIndex), x.IsSupportedFiltration I → x'.IsSupportedFiltration I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ), (∀ i j, (x i j).IsSupportedFiltration (c.I j)) →
    subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((F (c.pow (x i))).step (a i))) =
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r ↦ v r i)
        ((F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i)))

namespace FilteredSubspaceSystem
variable {K : Type} [Field K] (A : FilteredSubspaceSystem K)
/-- Acts on a filtration by applying the rank-preserving symmetry to each step. -/
def actOnFiltration g y := RankedSubspaceSystem.mapFiltration (A.act.hom g) (A.subspace_action_preserves_rank g Unit) y
/-- The step of a transformed filtration is obtained by acting on the original step subspace. -/
theorem filtration_action_step g y a : (A.actOnFiltration g y).step a = (A.act.hom g).app Unit (y.step a) :=
  rfl
/-- The identity symmetry fixes every filtration. -/
theorem filtration_action_one y : A.actOnFiltration 1 y = y := ValuedFiltration.ext (funext fun _ ↦ A.act.one Unit _)
/-- The action of a product of symmetries is the composition of their actions on filtrations. -/
theorem filtration_action_mul g h y : A.actOnFiltration (g * h) y = A.actOnFiltration g (A.actOnFiltration h y) :=
  ValuedFiltration.ext (funext fun _ ↦ A.act.mul g h Unit _)
instance : MulAction (finiteRenamingGroup RichIndex) A.M.F where
  smul := A.actOnFiltration
  one_smul := A.filtration_action_one
  mul_smul := A.filtration_action_mul
/-- The scalar-action notation for the symmetry group is given by its filtration action. -/
theorem smul_eq_act_on_filtration g y : g • y = A.actOnFiltration g y := rfl
/-- Each symmetry acts isometrically on the filtration space. -/
theorem filtration_action_isometry g : Isometry (A.actOnFiltration g) := RankedSubspaceSystem.isometry_map_filtration _ _
instance : IsIsometricSMul (finiteRenamingGroup RichIndex) A.M.F := ⟨A.filtration_action_isometry⟩
/-- Acting on the filtration of an admissible test function realizes the moved test function. -/
theorem act_on_realized_test_function g {x} (h : x.HasFiniteFiltrationSupport) : A.actOnFiltration g (A.F x) = A.F (x.move g.1) :=
  ValuedFiltration.ext (funext fun a ↦ A.realization_step_equivariant g x a h)
/-- Every symmetry fixes the zero filtration. -/
theorem filtration_action_zero g : A.actOnFiltration g 0 = 0 := RankedSubspaceSystem.map_filtration_zero _ _
/-- The symmetry action distributes over the binary box operation on filtrations. -/
theorem filtration_action_box g y z : A.actOnFiltration g (y ⊞₂ z) = A.actOnFiltration g y ⊞₂ A.actOnFiltration g z :=
  RankedSubspaceSystem.map_filtration_convolution _ _ y z
/-- The symmetry action commutes with scaling by a nonnegative real. -/
theorem filtration_action_nnreal_smul g (ξ : ℝ≥0) y : A.actOnFiltration g (ξ • y) = ξ • A.actOnFiltration g y :=
  RankedSubspaceSystem.map_filtration_smul _ _ ξ y
/-- The symmetry action commutes with shifts of the filtration parameter. -/
theorem filtration_action_shift g y c : A.actOnFiltration g (y.translateLevels c) = (A.actOnFiltration g y).translateLevels c :=
  rfl
/-- Acting by a symmetry leaves the mean of the filtration unchanged. -/
theorem filtration_action_preserves_mean g y : (A.actOnFiltration g y).slopeMoment = y.slopeMoment := by
  unfold actOnFiltration RankedSubspaceSystem.mapFiltration
  exact ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ y
/-- Acting simultaneously on two filtrations leaves their inner product unchanged. -/
theorem filtration_action_preserves_inner g y z : conePairing (A.actOnFiltration g y) (A.actOnFiltration g z) = conePairing y z :=
  RankedSubspaceSystem.map_filtration_pairing _ _ y z
/-- Collects the step subspaces of filtrations realized by admissible test functions. -/
def generatingFiltrationSteps := {U | ∃ x a, IndexedPartitionFiltration.HasFiniteFiltrationSupport x ∧ U = (A.F x).step a}
/-- Asserts that a subspace is generated from admissible realization steps using the subspace operations. -/
def IsGeneratedSubspace {ι} [Fintype ι] (S : A.M.Sub ι) := SubspaceSystem.IsGeneratedSubspace A.generatingFiltrationSteps ι S
/-- The distinguished zero test function realizes the zero filtration. -/
theorem realization_zero_test_function : A.F IndexedPartitionFiltration.inducedConstruction = 0 := (HasGaussianPairLaw.gaussianPairLaw_summary A.mass isAdmissibleClass_finiteSupport A.chain).1
/-- The top subspace occurs as a step of an admissible filtration. -/
theorem top_mem_generating_filtration_steps : ⊤ ∈ A.generatingFiltrationSteps :=
  ⟨_, 0, ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩, by simp [A.realization_zero_test_function, ValuedFiltration.zero_filtration_step]⟩
/-- The bottom subspace occurs as a step of an admissible filtration. -/
theorem bot_mem_generating_filtration_steps : ⊥ ∈ A.generatingFiltrationSteps :=
  ⟨_, 1, ⟨∅, IndexedPartitionFiltration.isSupported_zeroFiltration⟩, by simp [A.realization_zero_test_function, ValuedFiltration.zero_filtration_step]⟩
/-- A system morphism carries generated subspaces into those generated by the target family if it carries each source generator into that family. -/
private theorem generated_subspace_map_of_generators {𝒰 𝒰' : Set (A.M.Sub Unit)} (φ : A.M.toSubspaceSystem.Hom A.M.toSubspaceSystem)
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒰')
    {ι : Type} [Fintype ι] {S : A.M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : SubspaceSystem.IsGeneratedSubspace 𝒰' ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (h _ hU)
  | bot => rw [SubspaceSystem.Hom.subspace_hom_app_bot]
           exact .bot _
  | inf _ _ a b => rw [SubspaceSystem.Hom.subspace_hom_app_inf]
                   exact a.inf b
  | sup _ _ a b => rw [SubspaceSystem.Hom.subspace_hom_app_sup]
                   exact a.sup b
  | map t _ a => rw [SubspaceSystem.Hom.app_map_eq]
                 exact a.map t
  | comap t _ a => rw [SubspaceSystem.Hom.app_pullback_eq]
                   exact a.comap t
/-- The symmetry action carries generated subspaces to generated subspaces. -/
theorem IsGeneratedSubspace.generated_subspace_action {A : FilteredSubspaceSystem K} {ι : Type} [Fintype ι] {S} (h : A.IsGeneratedSubspace S) g :
    A.IsGeneratedSubspace ((A.act.hom g).app ι S) :=
  generated_subspace_map_of_generators A (𝒰 := A.generatingFiltrationSteps) (𝒰' := A.generatingFiltrationSteps) _
    (fun _ ⟨x, a, hx, e⟩ ↦ ⟨_, a, hx.move g.2, by rw [e]
                                                  exact A.realization_step_equivariant g x a hx⟩) h
private abbrev IsGeneratedOnSupport (I : Finset RichIndex) {ι} [Fintype ι] (S : A.M.Sub ι) :=
  SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport A.F I) ι S
private theorem IsGeneratedOnSupport.mono {A : FilteredSubspaceSystem K} {I J : Finset RichIndex} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.IsGeneratedOnSupport I S) (le : I ⊆ J) : A.IsGeneratedOnSupport J S :=
  generated_subspace_map_of_generators A (𝒰 := supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport A.F I) (𝒰' := supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport A.F J) (SubspaceSystem.Hom.identityHom _)
     (fun _ ⟨x, a, hx, hxI, e⟩ ↦ ⟨x, a, hx, hxI.isSupported_subset_mono le, e⟩) h
open SubspaceSystem Finset in
/-- Every generated subspace can be generated using test functions supported on some finite set. -/
private theorem IsGeneratedSubspace.exists_support_of_generated_subspace {A : FilteredSubspaceSystem K} {ι} [Fintype ι] {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) :
    ∃ I, A.IsGeneratedOnSupport I S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, e⟩ := hU
              exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    obtain ⟨I, a⟩ := a
    obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, IsGeneratedSubspace.inf (a.mono subset_union_left) (b.mono subset_union_right)⟩
  | sup _ _ a b =>
    obtain ⟨I, a⟩ := a
    obtain ⟨J, b⟩ := b
    exact ⟨I ∪ J, IsGeneratedSubspace.sup (a.mono subset_union_left) (b.mono subset_union_right)⟩
  | map t _ a => obtain ⟨I, a⟩ := a
                 exact ⟨I, IsGeneratedSubspace.map t a⟩
  | comap t _ a => obtain ⟨I, a⟩ := a
                   exact ⟨I, IsGeneratedSubspace.comap t a⟩
/-- An admissible test function realizes a centered filtration with the same norm. -/
theorem realization_mean_zero_and_norm {x} (h : x.HasFiniteFiltrationSupport) : (A.F x).slopeMoment = 0 ∧ radialNorm (A.F x) = x.norm :=
  ((HasGaussianPairLaw.gaussianPairLaw_summary A.mass isAdmissibleClass_finiteSupport A.chain).2.1 x h).imp_right And.left
/-- The rank of a step of an admissible realization is the Gaussian tail at that level with scale given by the test function norm. -/
theorem realization_step_rank_eq_gaussian {x} (h : x.HasFiniteFiltrationSupport) b : RankedSubspaceSystem.subspaceRank ((A.F x).step b) = gaussianTailProb x.norm b :=
  ((HasGaussianPairLaw.gaussianPairLaw_summary A.mass isAdmissibleClass_finiteSupport A.chain).2.1 x h).2.2.1 b
/-- For compatible test functions on a common finite support, the realized inner product equals their support pairing. -/
theorem realization_inner_eq_support_pairing {I : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (h : IndexedPartitionFiltration.IsChainCompatible I x x') :
    conePairing (A.F x) (A.F x') = IndexedPartitionFiltration.filtrationInnerProd I x x' :=
  ((HasGaussianPairLaw.gaussianPairLaw_summary A.mass isAdmissibleClass_finiteSupport A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
/-- Realized filtrations of test functions on disjoint supports have zero inner product. -/
theorem realizations_orthogonal_of_disjoint {I I' : Finset RichIndex} {x x'} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : conePairing (A.F x) (A.F x') = 0 := by
  have e := congrArg (radialNorm · ^ 2) (A.add I I' x x' h h' hd)
  simp [radial_norm_sq_box, (A.realization_mean_zero_and_norm ⟨_, h.add h' hd⟩).2, (A.realization_mean_zero_and_norm ⟨I, h⟩).2, (A.realization_mean_zero_and_norm ⟨I', h'⟩).2,
  IndexedPartitionFiltration.norm_sq_add_disjoint h h' hd] at e
  linarith
/-- The realizations of the two canonical test functions for a finite support have box sum zero. -/
theorem box_complement_of_support_pair I : ValuedFiltration.IsOppositeFiltration (A.F (IndexedPartitionFiltration.F (coordPartition I))) (A.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)) := by
  have e := A.lift 1 I _ (IndexedPartitionFiltration.isSupported_negUnitStep le_top)
  rw [NNReal.coe_one, IndexedPartitionFiltration.negUnitStep_top_lift_one, A.realization_zero_test_function, one_smul] at e
  exact e.symm
/-- Each step of the realization of a disjointly supported sum has canceling pairings against the canonical complementary pair for the first support. -/
theorem disjoint_sum_balanced_on_support {I I' : Finset RichIndex} {x x' : IndexedPartitionFiltration RichIndex} (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : ValuedFiltration.IsSplitAlongFiltration (A.F (IndexedPartitionFiltration.F (coordPartition I))) (A.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ I)) (A.F (x.add x')) := by
  rw [(A.box_complement_of_support_pair I).is_split_along_iff_flat_locus, A.add I I' x x' h h' hd]
  have c := h.chainCompatible_lift_and_steps (ϱ := 0) (shiftLevelAlt := 0) le_rfl le_rfl
  rw [h.lift_zero_eq_self] at c
  refine FlatLocus.box (A.box_complement_of_support_pair I) ?_ ?_
  · show conePairing _ _ + conePairing _ _ = 0
    rw [A.realization_inner_eq_support_pairing c.2.1, A.realization_inner_eq_support_pairing c.2.2, IndexedPartitionFiltration.filtrationInnerProd_symm I x, IndexedPartitionFiltration.filtrationInnerProd_symm I x,
      IndexedPartitionFiltration.innerProd_negUnitStep_top h, add_neg_cancel]
  · show conePairing _ _ + conePairing _ _ = 0
    rw [A.realizations_orthogonal_of_disjoint h' c.2.1.2.1 hd.symm, A.realizations_orthogonal_of_disjoint h' c.2.2.2.1 hd.symm, add_zero]
/-- The squared distance between realizations of comparable supported inputs equals the difference of their support statistics. -/
private theorem realization_dist_sq_of_le {I} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') :
    dist (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) ^ 2 = partitionEntropy I Y - partitionEntropy I Y' := by
  have c := IndexedPartitionFiltration.chainCompatible_and_innerProd_step h le
  have c₁ := IndexedPartitionFiltration.chainCompatible_and_innerProd_step h le_rfl
  have c₂ := IndexedPartitionFiltration.chainCompatible_and_innerProd_step (h.trans le) le_rfl
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, A.realization_inner_eq_support_pairing c.1, A.realization_inner_eq_support_pairing c₁.1, A.realization_inner_eq_support_pairing c₂.1, c.2, c₁.2, c₂.2]
  ring
/-- If the support statistic of the meet is additive, the two realized filtrations have zero inner product. -/
private theorem realizations_orthogonal_of_inf_add {I : Finset RichIndex} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I)
    (e : partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') : conePairing (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) = 0 := by
  obtain ⟨k, I', hd, e, on⟩ := IndependentDecoupling.exists_disjoint_decoupling_renaming h h' e
  rw [← A.filtration_action_preserves_inner k, A.act_on_realized_test_function k ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration h⟩, A.act_on_realized_test_function k ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration h'⟩, IndexedPartitionFiltration.stepFiltration_move_eq, IndexedPartitionFiltration.stepFiltration_move_eq, e]
  exact A.realizations_orthogonal_of_disjoint (IndexedPartitionFiltration.isSupported_stepFiltration h) (IndexedPartitionFiltration.isSupported_stepFiltration on) hd
/-- The distance between two realizations is bounded by the sum of the square roots of the statistic differences to their meet. -/
theorem realization_dist_le_inf_stat {I} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I) :
    dist (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) ≤
      √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y) := by
  have integerNodeProjectiveConv := le_inf h h'
  calc _ ≤ dist (A.F (IndexedPartitionFiltration.F (Y ⊓ Y'))) (A.F (IndexedPartitionFiltration.F Y)) +
        dist (A.F (IndexedPartitionFiltration.F (Y ⊓ Y'))) (A.F (IndexedPartitionFiltration.F Y')) := dist_triangle_left _ _ _
    _ = _ := by
      rw [← A.realization_dist_sq_of_le integerNodeProjectiveConv inf_le_left, ← A.realization_dist_sq_of_le integerNodeProjectiveConv inf_le_right, Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq dist_nonneg, add_comm]
/-- The squared distance is twice the meet statistic minus the two individual statistics for comparable inputs or an additive meet statistic. -/
theorem realization_dist_sq_eq_inf_stat {I : Finset RichIndex} {Y Y'} (h : Y.IsFinitelySupportedSubspace I) (h' : Y'.IsFinitelySupportedSubspace I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ partitionEntropy I (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I Y') :
    dist (A.F (IndexedPartitionFiltration.F Y)) (A.F (IndexedPartitionFiltration.F Y')) ^ 2 = 2 * partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y - partitionEntropy I Y' := by
  rcases hc with le | le | e
  · rw [inf_eq_left.2 le, A.realization_dist_sq_of_le h le]
    ring
  · rw [inf_eq_right.2 le, dist_comm, A.realization_dist_sq_of_le h' le]
    ring
  · rw [dist_sq_eq_norm_sq_sub_pairing, A.realizations_orthogonal_of_inf_add h h' e, e, (A.realization_mean_zero_and_norm ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration h⟩).2,
      (A.realization_mean_zero_and_norm ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration h'⟩).2, (IndexedPartitionFiltration.isSupported_stepFiltration h).norm_sq_eq_innerProd,
      (IndexedPartitionFiltration.isSupported_stepFiltration h').norm_sq_eq_innerProd, (IndexedPartitionFiltration.chainCompatible_and_innerProd_step h le_rfl).2, (IndexedPartitionFiltration.chainCompatible_and_innerProd_step h' le_rfl).2]
    ring
open IndexedPartitionFiltration Finset in
/-- A centered finite-range filtration with generated steps has a translate at squared distance twice its squared norm. -/
private theorem exists_translate_dist_sq_eq_two_norm_sq (prod : HasIndependentSupports HasFiniteFiltrationSupport A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (supportSubspaceClass : ∀ a, A.IsGeneratedSubspace (y.step a)) (mean : y.slopeMoment = 0) : ∃ g, dist y (A.actOnFiltration g y) ^ 2 = 2 * radialNorm y ^ 2 := by
  have : ∀ U : Set.range y.step, ∃ I, A.IsGeneratedOnSupport I U.1 := fun ⟨_, a, e⟩ ↦ by subst e
                                                                                         exact (supportSubspaceClass a).exists_support_of_generated_subspace
  choose J shift_scale_tendsto_atTop using this
  have := fin.fintype
  obtain ⟨I', g, hd, -, h₁, h₂⟩ := IndependentDecoupling.exists_disjoint_copy_renaming (univ.sup J)
  have hy (a : ℝ) :=
    (shift_scale_tendsto_atTop ⟨_, a, rfl⟩).mono (le_sup (mem_univ _))
  have zero (I : Finset RichIndex) (a : ℝ) : A.IsGeneratedOnSupport I ((0 : A.M.F).step a) := by
    rw [← A.realization_zero_test_function]
    exact .gen ⟨_, a, ⟨∅, isSupported_zeroFiltration⟩, isSupported_zeroFiltration, rfl⟩
  have hz' (a : ℝ) : A.IsGeneratedOnSupport I' ((A.actOnFiltration g y).step a) :=
    A.generated_subspace_map_of_generators (𝒰 := supportedStepSet HasFiniteFiltrationSupport A.F (univ.sup J)) (𝒰' := supportedStepSet HasFiniteFiltrationSupport A.F I') (A.act.hom g)
      (fun _ ⟨x, b, hx, hxI, e⟩ ↦ ⟨_, b, hx.move g.2, hxI.move h₁ h₂,
      by rw [e]
         exact A.realization_step_equivariant g x b hx⟩) (hy a)
  have := RankedSubspaceSystem.Indep.dist_sq_convolve_eq_add_of_indep (z := 0) (y' := 0) (HasIndependentSupports.indep_generated_of_disjoint_supports prod hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _)
    (SubspaceSystem.isClosedFamily_generatedSubspaces _) A.mass hy (zero _) (zero _) hz' (by rw [mean, ValuedFiltration.slope_moment_zero])
  rw [box_zero_right, box_zero_left] at this
  refine ⟨g, this.trans ?_⟩
  have e : dist 0 (A.actOnFiltration g y) = radialNorm y := by rw [dist_comm, ← A.filtration_action_zero g]
                                                               exact (A.filtration_action_isometry g).dist_eq y 0
  rw [e]
  show radialNorm y ^ 2 + radialNorm y ^ 2 = _
  ring
open ValuedFiltration in
theorem centered_filtration_eq_zero_of_fixed (prod : HasIndependentSupports IndexedPartitionFiltration.HasFiniteFiltrationSupport A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.IsGeneratedSubspace S' ∧ ContinuousValuedLattice.valuationDistance S S' < ε)
    (y : A.M.F) (h : ∀ g : finiteRenamingGroup RichIndex, A.actOnFiltration g y = y) : y.centerBySlopeMoment = 0 := by
  have hm : totalValuation (A.M.Sub Unit) = 1 := A.mass
  have fix (g : finiteRenamingGroup RichIndex) : A.actOnFiltration g y.centerBySlopeMoment = y.centerBySlopeMoment := by
    show A.actOnFiltration g (y.translateLevels _) = y.translateLevels _
    rw [filtration_action_shift, h]
  have D := dense_finite_range_steps_in_dense_set (𝒟 := {S | A.IsGeneratedSubspace S}) (.gen A.top_mem_generating_filtration_steps) (.bot _) (fun _ a _ b ↦ a.sup b) dense
  have key (ε : ℝ) (hε : 0 < ε) : radialNorm y.centerBySlopeMoment < 3 * ε := by
    obtain ⟨z, hz, fin, supportSubspaceClass⟩ := Metric.dense_iff.1 D y ε hε
    obtain ⟨g, hg⟩ := A.exists_translate_dist_sq_eq_two_norm_sq (y := z.centerBySlopeMoment) prod
      (fin.subset (Set.range_subset_iff.2 fun a ↦ Set.mem_range_self _)) (fun a ↦ supportSubspaceClass _) (centered_mean_eq_zero hm z)
    have d := (centered_dist_le_dist hm z y).trans_lt hz
    have e := (A.filtration_action_isometry g).dist_eq y.centerBySlopeMoment z.centerBySlopeMoment
    rw [fix] at e
    have t := dist_triangle z.centerBySlopeMoment y.centerBySlopeMoment (A.actOnFiltration g z.centerBySlopeMoment)
    have t' := dist_triangle y.centerBySlopeMoment z.centerBySlopeMoment 0
    have n : radialNorm z.centerBySlopeMoment ≤ 2 * dist z.centerBySlopeMoment y.centerBySlopeMoment := by
      nlinarith [dist_nonneg (x := z.centerBySlopeMoment) (y := A.actOnFiltration g z.centerBySlopeMoment), dist_comm y.centerBySlopeMoment z.centerBySlopeMoment]
    linarith [dist_comm y.centerBySlopeMoment z.centerBySlopeMoment, (show dist z.centerBySlopeMoment 0 = radialNorm z.centerBySlopeMoment from rfl),
      (show dist y.centerBySlopeMoment 0 = radialNorm y.centerBySlopeMoment from rfl)]
  refine radial_norm_eq_zero_iff.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) dist_nonneg)
  linarith [key (ε / 3) (by positivity)]
end FilteredSubspaceSystem

structure ClosedSubspaceSystem extends ShiftedLatticeSystem.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toSubspaceSystem.Sub ι)
  lattice_le_closed : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_comap_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.pullbackTensorValuation t ∈ C ι
  directSum_mem_closed : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.degree_direct_sum_of_generated T ∈ C (ι ⊕ κ)
  approx_tensor_pow : ℝ → ∀ {ι : Type} [Fintype ι], toSubspaceSystem.Sub ι → toSubspaceSystem.Sub ι
  shift_mem_closed : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ∈ C ι
  shift_eq_lattice_shift_neg : ∀ t {ι} [Fintype ι] (A : L ι), approx_tensor_pow t A.1 = (shift (-t) ι A).1
  shift_le_self_of_nonneg : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ≤ S
  shift_sup_base_eq : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, approx_tensor_pow t S ⊔ approx_tensor_pow φ (o.pow ι) = approx_tensor_pow t (S ⊔ approx_tensor_pow (φ - t) (o.pow ι))
  truncateAtLevel_mem_lattice : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ approx_tensor_pow φ (o.pow ι) ∈ L ι
  rel_eq_iSup_truncate : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ approx_tensor_pow φ (o.pow ι)) (T ⊔ approx_tensor_pow φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toSubspaceSystem.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ approx_tensor_pow n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ approx_tensor_pow n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ ↦
    rel A (approx_tensor_pow (-φ) (o.pow ι)) + rel (approx_tensor_pow φ (o.pow ι)) A) atTop (𝓝 0)

namespace ClosedSubspaceSystem
variable (T : ClosedSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub ι := T.toSubspaceSystem.Sub ι
abbrev X := T.toShiftedLatticeSystem.X
/-- Predicate characterizing a closed subspace below the base power whose meets with positive shifts equal its own shifts. -/
def IsSaturatedSubspace S :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.approx_tensor_pow t (T.o.pow ι) = T.approx_tensor_pow t S
def endomorphismRank S := (T.rel S (T.approx_tensor_pow 1 (T.o.pow ι))).toReal
/-- Real-valued antisymmetric difference of forward and backward relative ranks between two subspaces. -/
def signedRelRank (S S' : T.toSubspaceSystem.Sub ι) := (T.rel S S').toReal - (T.rel S' S).toReal
/-- Joins a subspace with the base power shifted to a given real level. -/
def truncateAtLevel (φ : ℝ) (S : T.Sub ι) := S ⊔ T.approx_tensor_pow φ (T.o.pow ι)
def local_scalar_map_eq_valuation_shift (S : T.Sub ι) φ := (T.rel S (T.approx_tensor_pow φ (T.o.pow ι))).toReal
/-- Predicate asserting that a closed subspace is the greatest lower bound of a set within the closed family. -/
def IsClosedInf (s : Set (T.Sub ι)) (S : T.Sub ι) :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
/-- Predicate asserting that a closed subspace is the least upper bound of a set within the closed family. -/
def IsClosedSup (s : Set (T.Sub ι)) (S : T.Sub ι) :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
/-- Infimum of a set of subspaces inside the closed subspace family, returning bottom if none exists. -/
def closedInf (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsClosedInf s S then h.choose else ⊥
open Classical in
/-- Supremum of a set of subspaces inside the closed subspace family, returning bottom if none exists. -/
def closedSup (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.IsClosedSup s S then h.choose else ⊥
/-- Smallest saturated closed subspace containing a given closed subspace below the base power. -/
def saturateSubspace (S : T.Sub ι) : T.Sub ι := T.closedSup (Set.range fun t : ℝ≥0 ↦ T.o.pow ι ⊓ T.approx_tensor_pow (-t) S)
/-- Predicate asserting that multiplication by a nonzero integer shifts closed subspaces by its p-adic valuation. -/
def IsPadicScalingAt (ℓ : ℕ) := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubspaceSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.approx_tensor_pow (padicValInt ℓ q) S
/-- Predicate asserting that multiplication by every nonzero integer fixes all closed subspaces. -/
def IsScalarInvariant := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubspaceSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end ClosedSubspaceSystem

end Shukta
end
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.ClosedSystemBasic
open ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

private theorem lattice_shift_zero_eq A : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])

theorem shift_eq_lattice_shift_of_mem t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S = (T.shift (-t) ι ⟨S, hS⟩).1 :=
  T.shift_eq_lattice_shift_neg t ⟨S, hS⟩
theorem shift_mem_lattice t (hS : S ∈ T.L ι) : T.approx_tensor_pow t S ∈ T.L ι :=
  shift_eq_lattice_shift_of_mem t hS ▸ (T.shift (-t) ι ⟨S, hS⟩).2
theorem shift_add_lattice s t (hS : S ∈ T.L ι) : T.approx_tensor_pow (s + t) S = T.approx_tensor_pow s (T.approx_tensor_pow t S) := by
  rw [shift_eq_lattice_shift_of_mem _ hS, shift_eq_lattice_shift_of_mem s (shift_mem_lattice t hS), neg_add, T.shift_add]
  congr 2
  exact Subtype.ext (shift_eq_lattice_shift_of_mem t hS).symm
theorem shift_zero_lattice (hS : S ∈ T.L ι) : T.approx_tensor_pow 0 S = S := by
  rw [shift_eq_lattice_shift_of_mem 0 hS, neg_zero]
  exact congrArg Subtype.val (lattice_shift_zero_eq ⟨S, hS⟩)
theorem shift_mono_lattice t (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') :
    T.approx_tensor_pow t S ≤ T.approx_tensor_pow t S' := by
  rw [shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hS']
  simp_all
theorem rel_shift_lattice_eq t (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.rel (T.approx_tensor_pow t S) (T.approx_tensor_pow t S') = T.rel S S' := by
  rw [shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hS']
  exact T.rel_shift_invariant _ _ _ _
theorem shift_map_sup_lattice t g (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.approx_tensor_pow t (S.map g ⊔ B) = (T.approx_tensor_pow t S).map g ⊔ T.approx_tensor_pow t B := by
  rw [shift_eq_lattice_shift_of_mem t (T.map_sup_mem_lattice g S hS B hB), shift_eq_lattice_shift_of_mem t hS, shift_eq_lattice_shift_of_mem t hB]
  exact T.shift_map_sup_eq (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem shift_base_pow_mem_lattice φ : T.approx_tensor_pow φ (T.o.pow ι) ∈ T.L ι :=
  shift_mem_lattice φ (T.base_pow_mem_lattice ι)
theorem shift_shift_base_pow (t φ : ℝ) : T.approx_tensor_pow t (T.approx_tensor_pow (φ - t) (T.o.pow ι)) = T.approx_tensor_pow φ (T.o.pow ι) := by
  rw [← shift_add_lattice _ _ (T.base_pow_mem_lattice ι), add_sub_cancel]
theorem shift_base_pow_anti {φ φ'} (h : φ ≤ φ') : T.approx_tensor_pow φ' (T.o.pow ι) ≤ T.approx_tensor_pow φ (T.o.pow ι) := by
  rw [← shift_shift_base_pow φ φ']
  exact shift_mono_lattice φ (shift_base_pow_mem_lattice _) (T.base_pow_mem_lattice ι) (T.shift_le_self_of_nonneg _ (sub_nonneg.2 h) _ (T.lattice_le_closed ι (T.base_pow_mem_lattice ι)))
theorem map_shift_base_pow_le φ (g : Matrix κ ι ℤ) :
    (T.approx_tensor_pow φ (T.o.pow ι)).map g ≤ T.approx_tensor_pow φ (T.o.pow κ) := by
  simpa [sup_eq_right.2 (SubspaceSystem.Sub.matrix_map_pow_le g T.o)] using
    (shift_map_sup_lattice φ g (T.base_pow_mem_lattice ι) (T.base_pow_mem_lattice κ)).ge

theorem truncateAtLevel_mem_lattice_of_closed φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ S ∈ T.L ι :=
  T.truncateAtLevel_mem_lattice φ S hS
theorem le_truncateAtLevel φ (S : T.Sub ι) : S ≤ T.truncateAtLevel φ S :=
  le_sup_left
theorem shift_base_pow_le_truncate φ (S : T.Sub ι) : T.approx_tensor_pow φ (T.o.pow ι) ≤ T.truncateAtLevel φ S :=
  le_sup_right
theorem truncateAtLevel_mono_subspace φ (h : S ≤ S') : T.truncateAtLevel φ S ≤ T.truncateAtLevel φ S' :=
  sup_le_sup_right h _
theorem truncateAtLevel_anti_level {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ' S ≤ T.truncateAtLevel φ S :=
  sup_le_sup_left (shift_base_pow_anti h) S
theorem truncateAtLevel_idem_of_le {φ φ'} (h : φ ≤ φ') (S : T.Sub ι) : T.truncateAtLevel φ (T.truncateAtLevel φ' S) = T.truncateAtLevel φ S := by
  simp [truncateAtLevel, sup_assoc, sup_eq_right.2 (shift_base_pow_anti h)]
theorem truncateAtLevel_shift_eq t φ (hS : S ∈ T.C ι) : T.truncateAtLevel φ (T.approx_tensor_pow t S) = T.approx_tensor_pow t (T.truncateAtLevel (φ - t) S) :=
  T.shift_sup_base_eq t φ S hS
theorem truncateAtLevel_map_eq φ g (S : T.Sub ι) :
    T.truncateAtLevel φ (S.map g) = (T.truncateAtLevel φ S).map g ⊔ T.approx_tensor_pow φ (T.o.pow κ) := by
  simp [truncateAtLevel, SubspaceSystem.Sub.subspace_map_sup, sup_assoc, sup_eq_right.2 (map_shift_base_pow_le φ g)]
theorem rel_eq_iSup_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.truncateAtLevel n S) (T.truncateAtLevel n S') := by
  rw [T.rel_eq_iSup_truncate S hS S' hS']
  exact iSup_congr fun n ↦ by
    rw [truncateAtLevel, truncateAtLevel, ← T.rel_sup_right_eq (S ⊔ _), sup_sup_sup_comm, sup_idem]
theorem rel_truncateAtLevel_mono (S S' : T.Sub ι) :
    Monotone fun φ : ℝ ↦ T.rel (T.truncateAtLevel φ S) (T.truncateAtLevel φ S') := fun φ φ' h ↦ by
  dsimp only
  rw [← truncateAtLevel_idem_of_le h S, ← truncateAtLevel_idem_of_le h S']
  exact T.rel_sup_sup_le _ _ _
/-- A closed subspace bounded by all integer-level truncations of another closed subspace is bounded by it. -/
theorem le_of_forall_le_nat_truncate (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.truncateAtLevel n S') : S ≤ S' :=
  T.strict <| (rel_eq_iSup_nat_truncate hS hS').trans <|
    ENNReal.iSup_eq_zero.2 fun n ↦ T.rel_eq_zero_of_le (sup_le (h n) (shift_base_pow_le_truncate _ _))
/-- Two closed subspaces with identical truncations at every real level are equal. -/
theorem eq_of_forall_truncateAtLevel_eq (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.truncateAtLevel φ S = T.truncateAtLevel φ S') :
    S = S' :=
  le_antisymm (le_of_forall_le_nat_truncate hS hS' fun n ↦ h n ▸ le_truncateAtLevel _ _)
    (le_of_forall_le_nat_truncate hS' hS fun n ↦ h n ▸ le_truncateAtLevel _ _)
end Shukta.ClosedSystemBasic
end
end
end
