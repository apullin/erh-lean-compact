module

public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.MeasuredCells
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.ConvolutionMoments
public import Filtration.Valued.SlopeMeasures

/-! Constructs complete strict ranked ultraproducts, transports componentwise morphisms and actions, and computes associated graded meet ranks. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
universe u
namespace Shukta
namespace AssociatedGradedCalculus
open CompleteRelativeRankSystem
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem
variable {R : Type} [CommRing R] {M N : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section UnitSubquotient
variable {b a : M.Sub Unit} {h : b ≤ a}
def strictThresholdStep (X : (M.unitSubquotientSystem b a h).Sub ι) : M.Sub ι := limitComparison (lift X)

theorem lifted_subspace_inf (X Y : (M.unitSubquotientSystem b a h).Sub ι) : strictThresholdStep (X ⊓ Y) = strictThresholdStep X ⊓ strictThresholdStep Y :=
  (congrArg limitComparison (ranked_lift_inf X Y)).trans (drop_unit_coordinate_inf _ _)








theorem rank_unit_subquotient_eq_lift_sub (X : (M.unitSubquotientSystem b a h).Sub ι) : subspaceRank X = subspaceRank (strictThresholdStep X) - subspaceRank (M := M) (b.pow ι) :=
  (rank_lift_sub_rank_lower X).trans (by rw [strictThresholdStep, ← drop_unit_coordinate_replicate b, rank_limit_of_antitone_subspaces, rank_limit_of_antitone_subspaces])

theorem lift_unit_projection_eq_clamp (S : M.Sub ι) : strictThresholdStep (unitSubquotientProjection h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show limitComparison (lift (transportData h (relative_rank_ne_top _ _) (S.pullbackTensorValuation (reindexMatrix R fun i => (i, ()))))) = _
  rw [ranked_lift_project_eq_clamp, drop_unit_coordinate_sup, drop_unit_coordinate_inf, drop_insert_unit_coordinate, drop_unit_coordinate_replicate, drop_unit_coordinate_replicate]
end UnitSubquotient

variable (C : M.FiniteSubspaceChain)

/-- Clamps a subspace between the replicated endpoints of a chain layer to represent its subquotient image. -/
def gradedSlice (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

theorem lift_graded_subspace_eq_product (S : M.Sub ι) : lift (C.associatedGradedSubspace ι S) = unitPaddedProduct (gradedSlice C S) := by
  ext x
  simp [FiniteSubspaceChain.mem_lift_graded_subspace_iff, mem_unit_padded_product_iff, gradedSlice]

theorem rank_associated_graded_subspace (S : M.Sub ι) : subspaceRank (C.associatedGradedSubspace ι S) = subspaceRank S := C.inducedRankedMorphism.preserves_subspace_rank ι S

/-- A complementary pair remains complementary after passing to the associated graded system when it splits each chain term. -/
theorem isCompl_graded_of_chain_split {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.associatedGradedSubspace Unit X) (C.associatedGradedSubspace Unit Y) := by
  have hGradedJoinTop : C.associatedGradedSubspace Unit X ⊔ C.associatedGradedSubspace Unit Y = ⊤ := by
    refine injective_ranked_lift ?_
    erw [ranked_lift_sup, lift_graded_subspace_eq_product, lift_graded_subspace_eq_product, ← unit_padded_product_sup, ranked_lift_top, replicate_product_eq_unit_padded_pow]
    refine congrArg unitPaddedProduct (funext fun j => ?_)
    simp [gradedSlice, subspace_pow_unit_eq]
    refine le_antisymm (by simp [C.anti j.castSucc_le_succ]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := subspace_rank_modular (M := C.gradedTarget) (C.associatedGradedSubspace Unit X) (C.associatedGradedSubspace Unit Y)
  have e2 := subspace_rank_modular (M := M) X Y
  rw [hGradedJoinTop, rank_associated_graded_subspace, rank_associated_graded_subspace, ← C.inducedRankedMorphism.image_top_eq_top Unit, C.inducedRankedMorphism.preserves_subspace_rank] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, subspace_rank_bot] at e2
  exact ⟨disjoint_iff.2 (eq_of_le_of_rank_ge bot_le (by simp_all [subspaceRank])).symm,
    codisjoint_iff.2 hGradedJoinTop⟩

def lift (X : C.gradedTarget.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteRelativeRankSystem.lift X
/-- The rank of a graded subspace is the sum of its lifted component ranks after subtracting the lower endpoint ranks. -/
theorem rank_graded_eq_sum_of_lift_components {X : C.gradedTarget.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = unitPaddedProduct Y) :
    subspaceRank X = ∑ j, (subspaceRank (Y j) - subspaceRank (M := M) ((C.c j.succ).pow ι)) :=
  (rank_lift_sub_rank_lower X).trans (by
    rw [show CompleteRelativeRankSystem.lift X = unitPaddedProduct Y from h, replicate_product_eq_unit_padded_pow, rank_unit_padded_product, rank_unit_padded_product, Finset.sum_sub_distrib])
end AssociatedGradedCalculus
namespace RankedSubspaceSystem
open ValuedFiltration
variable {R : Type} [CommRing R] {M N : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open MetricCone
namespace RankPreservingSubspaceMorphism
variable (d : RankPreservingSubspaceMorphism M N)
@[simp] theorem filtration_action_step2 (x : M.F) (a : ℝ) : (d.actOnFiltration2 x).step a = d.gradedTarget Unit (x.step a) := rfl
include d in
theorem totalValuation : N.totalValuation = M.totalValuation := by
  rw [RankedSubspaceSystem.totalValuation, RankedSubspaceSystem.totalValuation, ← d.image_top_eq_top Unit, d.preserves_subspace_rank]
theorem morphism_image_bot : d.gradedTarget ι ⊥ = ⊥ := by
  by_contra hSideCondition
  have hlt := strictMono_subspace_rank (bot_lt_iff_ne_bot.2 hSideCondition)
  simp [d.preserves_subspace_rank, subspace_rank_bot] at hlt
theorem morphism_matrix_map_of_left_inverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : d.gradedTarget κ (A.map t) = (d.gradedTarget ι A).map t :=
  (eq_of_le_of_rank_ge (d.map_le t A) (by simp [d.preserves_subspace_rank, rank_matrix_map_of_trivial_kernel (SubspaceSystem.Sub.matrix_comap_bot_of_left_inverse h')])).symm
theorem lipschitz_filtration_morphism : LipschitzWith 1 d.actOnFiltration2 :=
  lipschitzWith_map_valuation_preserving _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit)
theorem pairing_opposite_add_nonpos (x y : M.F) : conePairing x y ≤ conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) :=
  (pairing_le_map_and_radial_norm_eq _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x y).1
theorem morphism_filtration_norm (x : M.F) : radialNorm (d.actOnFiltration2 x) = radialNorm x :=
  (pairing_le_map_and_radial_norm_eq _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x x).2
theorem morphism_filtration_slope_measure (x : M.F) : (d.actOnFiltration2 x).slopeMeasure = x.slopeMeasure :=
  slope_measure_map_valuation_preserving _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x
theorem morphism_filtration_first_moment (x : M.F) : (d.actOnFiltration2 x).slopeMoment = x.slopeMoment :=
  slope_moment_map_valuation_preserving _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x
theorem filtration_morphism_smul (t : ℝ≥0) (x : M.F) : d.actOnFiltration2 (t • x) = t • d.actOnFiltration2 x :=
  map_valuation_preserving_smul _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) t x
theorem filtration_action_zero2 : d.actOnFiltration2 0 = 0 :=
  map_valuation_preserving_zero _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit)
theorem filtration_action_convolution {x y : M.F} (h : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) = conePairing x y) :
    d.actOnFiltration2 (x ⊞₂ y) = d.actOnFiltration2 x ⊞₂ d.actOnFiltration2 y :=
  map_box_of_pairing_eq _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) x y h
/-- A ranked morphism preserves an opposite pair of filtrations when it preserves their mutual distance. -/
theorem opposite_morphism_of_dist_eq {x x' : M.F} (h : ValuedFiltration.IsOppositeFiltration x x') (e : dist (d.actOnFiltration2 x) (d.actOnFiltration2 x') = dist x x') :
    ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x') :=
  IsOppositeFiltration.mapValuationPreserving _ (d.preserves_subspace_rank Unit) (d.image_top_eq_top Unit) h e
end RankPreservingSubspaceMorphism

namespace FiniteSubspaceChain
variable (C : M.FiniteSubspaceChain)
theorem successor_step_le_bound (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti j.castSucc_le_succ
theorem rank_graded_inf_eq_sum_quotients (S T : M.Sub ι) : subspaceRank (C.associatedGradedSubspace ι S ⊓ C.associatedGradedSubspace ι T) =
    ∑ j, subspaceRank (unitSubquotientProjection (C.successor_step_le_bound j) ι S ⊓ unitSubquotientProjection (C.successor_step_le_bound j) ι T) := by
  open AssociatedGradedCalculus in
  exact (rank_lift_sub_rank_lower _).trans (by
    erw [CompleteRelativeRankSystem.ranked_lift_inf, lift_graded_subspace_eq_product, lift_graded_subspace_eq_product, ← unit_padded_product_inf, replicate_product_eq_unit_padded_pow, rank_unit_padded_product, rank_unit_padded_product, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [rank_unit_subquotient_eq_lift_sub, lifted_subspace_inf, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp]
      rfl)
theorem exists_equivariant_group_action {G : Type} [Group G] (a : SubspaceSystemAction G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : SubspaceSystemAction G C.gradedTarget, C.inducedRankedMorphism.IsEquivariantSubspaceMap a b ∧
      ∀ g ι [Fintype ι] S, CompleteRelativeRankSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteRelativeRankSystem.lift S) := by
  open AssociatedGradedCalculus SubspaceSystem SubspaceSystem.Sub in
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.indexedSubspaceProduct fun j => C.c (f j)) =
      Sub.indexedSubspaceProduct fun j => C.c (f j) := fun g f => by rw [Hom.subspace_hom_app_indexed_product]
                                                                     simp_all
  obtain ⟨b, hb⟩ := SubspaceSystem.SubspaceSystemAction.exists_induced_subquotient_map a.toSubspaceSystemAction C.chain_lower_product_le_upper (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (rank_lift_sub_rank_lower _).trans ((congrArg (· - _) ((congrArg subspaceRank (hb g ι S)).trans
    (a.subspaceRank g _ _))).trans (rank_lift_sub_rank_lower S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine CompleteRelativeRankSystem.injective_ranked_lift ((lift_graded_subspace_eq_product C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (lift_graded_subspace_eq_product C A).symm).trans (hb g ι _).symm)))
  simp only [hom_app_unit_padded_product, gradedSlice, Hom.subspace_hom_app_sup, Hom.subspace_hom_app_inf, Hom.subspace_hom_app_pow, h]
  rfl
theorem opposite_graded_filtration_of_compatible {n n' : M.F} (h : IsOppositeFiltration n n') (hc : ∀ j, IsSplitElement n n' (C.c j)) :
    IsOppositeFiltration (C.associatedGradedFiltration n) (C.associatedGradedFiltration n') := by
  open AssociatedGradedCalculus in
  refine is_opposite_of_isCompl_on_dense (by
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := n.slopeMeasure) (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
    simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ) fun a ha => ?_
  simp [FiniteSubspaceChain.associatedGradedFiltration]
  exact isCompl_graded_of_chain_split C (h.isCompl_steps_of_atomless_level ha) fun j => (h.is_split_element_iff_step_decomposition _).1 (hc j) a ha
end FiniteSubspaceChain

section UnitSubquotient
variable {b a : M.Sub Unit} (h : b ≤ a)
open RankedSubquotientCalculus SubspaceSystem.Sub
@[simp] theorem project_filtration_step (x : M.F) (c : ℝ) : (projectFiltrationToSubquotient h x).step c = unitSubquotientProjection h Unit (x.step c) := rfl
theorem surjective_unit_subquotient_projection : Function.Surjective (unitSubquotientProjection h ι) :=
  fun T => ⟨strictThresholdStep T, unit_projection_lift_eq T⟩
theorem unit_projection_le_iff_inf_le_sup {S T : M.Sub ι} :
    unitSubquotientProjection h ι S ≤ unitSubquotientProjection h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← lifted_subspace_le_iff, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp]
  simp
theorem unit_projection_inf_of_lower_le {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    unitSubquotientProjection h ι (S ⊓ T) = unitSubquotientProjection h ι S ⊓ unitSubquotientProjection h ι T := by
  have hb := le_inf hT (subspace_coordinate_power_mono h)
  apply injective_lifted_subspace
  rw [lifted_subspace_inf, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, sup_eq_left.2 hb,
    inf_inf_distrib_right, sup_comm _ (b.pow ι), sup_comm _ (b.pow ι), sup_inf_assoc_of_le _ hb]
theorem unit_projection_sup_of_le_upper {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    unitSubquotientProjection h ι (S ⊔ T) = unitSubquotientProjection h ι S ⊔ unitSubquotientProjection h ι T := by
  apply injective_lifted_subspace
  rw [lifted_subspace_sup, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, inf_eq_left.2 hT, sup_comm S T,
    sup_inf_assoc_of_le S hT, sup_comm T, sup_sup_distrib_right]
theorem unit_projection_matrix_map_of_le_upper (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    unitSubquotientProjection h κ (S.map t) = (unitSubquotientProjection h ι S).map t := by
  refine le_antisymm ?_ (by
    rw [← lifted_subspace_le_iff, lift_map_eq_map_sup_bot, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, subspace_map_sup]
    exact sup_le (sup_le (le_sup_of_le_left (le_inf (subspace_map_mono t inf_le_left) ((subspace_map_mono t inf_le_right).trans (matrix_map_pow_le t a)))) (le_sup_of_le_right (matrix_map_pow_le t b))) le_sup_right)
  rw [← lifted_subspace_le_iff, lift_map_eq_map_sup_bot, lift_unit_projection_eq_clamp, lift_unit_projection_eq_clamp, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (subspace_map_mono t le_sup_left)) _
theorem lipschitz_project_filtration : LipschitzWith 1 (projectFiltrationToSubquotient h) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [projectFiltrationToSubquotient] using dist_map_valuation_controlled_le (unitSubquotientProjection h Unit) 1 (val_subquotient_projection_sub_le h) (unit_subquotient_projection_top h Unit)
      (unit_subquotient_projection_bot h Unit) x y
end UnitSubquotient
end RankedSubspaceSystem
namespace UltraproductCalculus
section
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeRankSubspaceSystem.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem

theorem tendsto_ennreal_limUnder_ultrafilter (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

/-- Defines relative rank between product subspaces as the ultrafilter limit of the coordinatewise relative ranks. -/
def ultrafilterProductRel (A B : (indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (productSubspaceComponent A i) (productSubspaceComponent B i)

theorem tendsto_rel_to_ultrafilter_product_rel (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (ultrafilterProductRel 𝒰 M (assembleSubspaces S) (assembleSubspaces T))) := by
  simpa only [ultrafilterProductRel, product_components_assemble] using tendsto_ennreal_limUnder_ultrafilter 𝒰 fun i => (M i).rel (S i) (T i)

private theorem ultrafilter_product_rel_eq_of_tendsto {A B : (indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (productSubspaceComponent A i) (productSubspaceComponent B i)) 𝒰 (𝓝 a)) :
    ultrafilterProductRel 𝒰 M A B = a :=
  tendsto_nhds_unique (tendsto_ennreal_limUnder_ultrafilter 𝒰 _) h

private theorem product_components_mono {A B : (indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι} (h : A ≤ B) :
    productSubspaceComponent A ≤ productSubspaceComponent B :=
  assembled_subspaces_le_iff.1 (by rwa [assemble_product_components, assemble_product_components])

theorem is_relative_rank_ultrafilter_product : IsRelativeRank (indexedSubspaceProduct fun i => (M i).toSubspaceSystem) (ultrafilterProductRel 𝒰 M) where
  rel_eq_zero_of_le h := ultrafilter_product_rel_eq_of_tendsto 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).rel_eq_zero_of_le (product_components_mono M h i)).symm
  rel_eq_rel_inf_right A B := by
    rw [← assemble_product_components A, ← assemble_product_components B, ← assemble_subspaces_inf]
    simp [ultrafilterProductRel, product_components_assemble, RelativeRankSubspaceSystem.rel_eq_rel_inf_right]
  rel_add hCB hBA := ultrafilter_product_rel_eq_of_tendsto 𝒰 M <| ((tendsto_ennreal_limUnder_ultrafilter 𝒰 _).add (tendsto_ennreal_limUnder_ultrafilter 𝒰 _)).congr
    fun i => ((M i).rel_add (product_components_mono M hCB i) (product_components_mono M hBA i)).symm
  rel_map t A B := by
    rw [← assemble_product_components A, ← assemble_product_components B, ← assemble_subspaces_matrix_map, ← assemble_subspaces_matrix_comap, ← assemble_subspaces_sup]
    simp [ultrafilterProductRel, product_components_assemble, RelativeRankSubspaceSystem.rel_map]

abbrev pre : RelativeRankSubspaceSystem.{u} R :=
  RelativeRankSubspaceSystem.ofSubspaceFamily (indexedSubspaceProduct fun i => (M i).toSubspaceSystem) (ultrafilterProductRel 𝒰 M) (is_relative_rank_ultrafilter_product 𝒰 M)

def sym (N : RelativeRankSubspaceSystem.{u} R) (A B : N.toSubspaceSystem.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem symm_rel_triangle (N : RelativeRankSubspaceSystem.{u} R) (A B C : N.toSubspaceSystem.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.rel_triangle_bound A B C) (N.rel_triangle_bound C B A)).trans_eq (by ring)

theorem tendsto_symm_rel_ultrafilter (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (assembleSubspaces S) (assembleSubspaces T))) :=
  (tendsto_rel_to_ultrafilter_product_rel 𝒰 M S T).add (tendsto_rel_to_ultrafilter_product_rel 𝒰 M T S)

theorem symm_rel_limit_le_of_tail_le {N : RelativeRankSubspaceSystem.{u} R} {T : ℕ → N.toSubspaceSystem.Sub ι} {B : N.toSubspaceSystem.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (symm_rel_triangle N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

/-- A finite or convergent infinite sequence with prescribed pairwise tail bounds admits a common center satisfying those bounds. -/
theorem exists_center_of_tail_bounds {N : RelativeRankSubspaceSystem.{u} R} (T : ℕ → N.toSubspaceSystem.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.IsRelRankComplete) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).exists_limit_of_valuation_cauchy T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => symm_rel_limit_le_of_tail_le hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

/-- Coordinate completeness on the intersection of countably many ultrafilter sets gives a product subspace satisfying prescribed Cauchy tail bounds. -/
theorem exists_ultralimit_of_cauchy_bounds
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsRelRankComplete)
    (S : ℕ → ∀ i, (M i).toSubspaceSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (assembleSubspaces (S j)) (assembleSubspaces (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (assembleSubspaces (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hCardinalityPos⟩ := hc
  obtain ⟨m, hm1, hComparisonInequality⟩ := exists_ultrafilter_diagonal_cutoff 𝒰 _ (fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((tendsto_symm_rel_ultrafilter 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt)
  choose B hB using fun i => exists_center_of_tail_bounds (fun n => S n i) hδ (m i)
    (fun htop => hCardinalityPos i fun n => (hComparisonInequality i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (hComparisonInequality i n hn).2 j hj)
  exact ⟨assembleSubspaces B, fun j => le_of_tendsto (tendsto_symm_rel_ultrafilter 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

/-- Existence of an approximating center for every sequence with prescribed vanishing tail bounds implies relative-rank completeness. -/
theorem rel_complete_of_cauchy_centers {N : RelativeRankSubspaceSystem.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toSubspaceSystem.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.IsRelRankComplete := by
  refine RelativeRankSubspaceSystem.rel_complete_of_cauchySeq_converges fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by simpa))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (symm_rel_triangle N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

/-- The product with ultralimit relative rank is complete when all coordinates in a countable intersection of ultrafilter sets are complete. -/
theorem rel_complete_ultrafilter_product
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsRelRankComplete) :
    (pre 𝒰 M).IsRelRankComplete :=
  rel_complete_of_cauchy_centers ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [assemble_product_components] using exists_ultralimit_of_cauchy_bounds 𝒰 M hc (fun n => productSubspaceComponent (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [assemble_product_components] using hA)

theorem exists_relative_rank_realization
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsRelRankComplete) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : (indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Hom N.toSubspaceSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubspaceSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (assembleSubspaces S)) (φ.app ι (assembleSubspaces T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := RelativeRankSubspaceSystem.exists_relative_rank_realization (pre 𝒰 M) (rel_complete_ultrafilter_product 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ tendsto_rel_to_ultrafilter_product_rel 𝒰 M S T⟩
end
open SubspaceSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubspaceSystem.{u} R} {ι : Type} [Fintype ι]

theorem assemble_subspaces_pow (S : ∀ i, (M i).Sub Unit) : assembleSubspaces (fun i => (S i).pow ι) = (assembleSubspaces S).pow ι := by
  ext x
  rw [mem_assembled_subspaces_iff]
  simp [Sub.pow, Submodule.mem_iInf]
  constructor
  · intro h j
    exact mem_assembled_subspaces_iff.2 fun i => h i j
  · intro h i j
    exact mem_assembled_subspaces_iff.1 (h j) i
end UltraproductCalculus
namespace RankedSubspaceSystem
open SubspaceSystem UltraproductCalculus
variable {R : Type} [CommRing R]
structure LatticeUltralimit {I : Type} (𝒰 : Ultrafilter I) (M : I → RankedSubspaceSystem.{u} R) (N : RankedSubspaceSystem.{u} R) where
  hom : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Hom N.toSubspaceSystem
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  rank_app_eq : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
      subspaceRank (M := N) (hom.app ι A) = realUltralimit 𝒰 fun i => subspaceRank (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).totalValuation ≤ C

private theorem eq_assembled_subspaces_of_mem_iff {I ι : Type} {M : I → SubspaceSystem.{u} R} {S : ∀ i, (M i).Sub ι}
    {A : (indexedSubspaceProduct M).Sub ι} (h : ∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) :
    A = assembleSubspaces S :=
  Sub.ext fun x => by rw [h, mem_assembled_subspaces_iff]

theorem ultralimit_order_map_compat {I : Type} (𝒰 : Ultrafilter I) (M : I → RankedSubspaceSystem.{u} R) (C : ℝ)
    (h : ∀ i, (M i).totalValuation ≤ C) :
    ∃ N, Nonempty (LatticeUltralimit 𝒰 M N) := by
  obtain ⟨N, φ, hφ, hlim⟩ := exists_relative_rank_realization 𝒰 (fun i => (M i).toRelativeRankSubspaceSystem)
    ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun i _ => (M i).complete⟩
  have hfin : N.rel (⊤ : N.toSubspaceSystem.Sub Unit) ⊥ ≠ ∞ := by
    have key := hlim Unit ⊤ ⊥
    rw [assemble_subspaces_top, assemble_subspaces_bot, Hom.subspace_hom_app_top, Hom.subspace_hom_app_bot] at key
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (le_of_tendsto key (.of_forall fun i =>
      (ENNReal.ofReal_toReal (M i).fin).symm.le.trans (ENNReal.ofReal_le_ofReal (h i))))
  let N' : RankedSubspaceSystem.{u} R := ⟨N, hfin⟩
  refine ⟨N', ⟨{ hom := φ, surj := hφ, rank_app_eq := fun ι _ S A hA => ?_, bdd := ⟨C, .of_forall h⟩ }⟩⟩
  have key := hlim ι S ⊥
  rw [assemble_subspaces_bot, Hom.subspace_hom_app_bot, ← eq_assembled_subspaces_of_mem_iff hA] at key
  exact (real_ultralimit_eq_of_tendsto ((ENNReal.tendsto_toReal (relative_rank_ne_top (M := N') _ _)).comp key)).symm

/-- Countable incompleteness gives a complete strict quotient of the product with relative rank equal to the coordinatewise ultralimit. -/
theorem exists_strict_ultrafilter_quotient {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeRankSubspaceSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Hom N.toSubspaceSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubspaceSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubspaceSystem.assembleSubspaces S)) (φ.app ι (SubspaceSystem.assembleSubspaces T)))) := by
  obtain ⟨s, hs, he⟩ := hc
  exact exists_relative_rank_realization 𝒰 M
    ⟨s, hs, fun i hi => by simpa [he] using Set.mem_iInter.2 hi⟩

/-- A countably incomplete ultrafilter yields a surjective map to a complete strict system realizing the limits of componentwise relative ranks. -/
theorem exists_ultraproduct_of_countable_cover {I : Type} (𝒰 : Ultrafilter I) (M : I → RelativeRankSubspaceSystem.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : CompleteRelativeRankSystem.{u} R) (φ : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Hom N.toSubspaceSystem),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubspaceSystem.Sub ι) (A B : (SubspaceSystem.indexedSubspaceProduct fun i => (M i).toSubspaceSystem).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) →
        (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hφ, hlim⟩ := exists_strict_ultrafilter_quotient 𝒰 M hc
  exact ⟨N, φ, hφ, fun ι _ S T A B hA hB => eq_assembled_subspaces_of_mem_iff hA ▸ eq_assembled_subspaces_of_mem_iff hB ▸ hlim ι S T⟩

namespace LatticeUltralimit
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → RankedSubspaceSystem.{u} R} {N : RankedSubspaceSystem.{u} R} (U : LatticeUltralimit 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def inducedValuation (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (SubspaceSystem.assembleSubspaces S)
theorem ultraproduct_class_rank (S : ∀ i, (M i).Sub ι) : subspaceRank (U.inducedValuation S) = realUltralimit 𝒰 fun i => subspaceRank (S i) :=
  U.rank_app_eq ι S _ fun _ => mem_assembled_subspaces_iff
theorem surjective_quotient_projection : Function.Surjective (U.inducedValuation : (∀ i, (M i).Sub ι) → N.Sub ι) := by
  intro B
  obtain ⟨A, rfl⟩ := U.surj ι B
  exact ⟨productSubspaceComponent A, by rw [inducedValuation, assemble_product_components]⟩
theorem ultraproduct_class_inf (S T : ∀ i, (M i).Sub ι) : U.inducedValuation (S ⊓ T) = U.inducedValuation S ⊓ U.inducedValuation T := by
  rw [inducedValuation, assemble_subspaces_inf, Hom.subspace_hom_app_inf]
  rfl
theorem ultraproduct_class_sup (S T : ∀ i, (M i).Sub ι) : U.inducedValuation (S ⊔ T) = U.inducedValuation S ⊔ U.inducedValuation T := by
  rw [inducedValuation, assemble_subspaces_sup, Hom.subspace_hom_app_sup]
  rfl
theorem cls_top_eq_top : U.inducedValuation (⊤ : ∀ i, (M i).Sub ι) = ⊤ := by
  rw [inducedValuation, assemble_subspaces_top, Hom.subspace_hom_app_top]
theorem cls_bot_eq_bot : U.inducedValuation (⊥ : ∀ i, (M i).Sub ι) = ⊥ := by
  rw [inducedValuation, assemble_subspaces_bot, Hom.subspace_hom_app_bot]
theorem ultraproduct_class_matrix_map (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) :
    U.inducedValuation (fun i => (S i).map t) = (U.inducedValuation S).map t := by
  rw [inducedValuation, inducedValuation, assemble_subspaces_matrix_map, U.hom.app_map_eq]
theorem ultraproduct_class_matrix_comap (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.inducedValuation (fun i => (S i).pullbackTensorValuation t) = (U.inducedValuation S).pullbackTensorValuation t := by
  rw [inducedValuation, inducedValuation, assemble_subspaces_matrix_comap, U.hom.app_pullback_eq]
theorem ultraproduct_class_direct_sum (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.inducedValuation (fun i => (S i).degree_direct_sum_of_generated (T i)) = (U.inducedValuation S).degree_direct_sum_of_generated (U.inducedValuation T) := by
  rw [inducedValuation, inducedValuation, inducedValuation, ← Hom.subspace_hom_app_direct_sum]
  exact congrArg _ (Sub.ext fun x => by simp [mem_assembled_subspaces_iff, Sub.mem_subspace_direct_sum, forall_and])
theorem ultraproduct_class_pow (S : ∀ i, (M i).Sub Unit) : U.inducedValuation (fun i => (S i).pow ι) = (U.inducedValuation S).pow ι := by
  rw [inducedValuation, inducedValuation, assemble_subspaces_pow, Hom.subspace_hom_app_pow]
include U in
theorem eventually_bounded_subspace_lattice_rank (ι : Type) [Fintype ι] :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), Shukta.totalValuation ((M i).Sub ι) ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd
  exact ⟨Fintype.card ι * C, hC.mono fun i hi => by rw [subspace_lattice_rank_eq_card_mul]
                                                    gcongr⟩
/-- Extracts the ultraproduct of subspace lattices at a fixed coordinate type from a ranked system ultraproduct. -/
def subspaceLatticeUltraproduct (ι : Type) [Fintype ι] : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.inducedValuation, map_sup' := U.ultraproduct_class_sup, map_inf' := U.ultraproduct_class_inf }
  surj := U.surjective_quotient_projection
  val_cls_eq_real_ultralimit := fun a => (lattice_val_eq_subspace_rank _).trans (U.ultraproduct_class_rank a)
  bdd := U.eventually_bounded_subspace_lattice_rank ι
@[simp] theorem subspace_lattice_ultraproduct_cls (S : ∀ i, (M i).Sub ι) : (U.subspaceLatticeUltraproduct ι).cls S = U.inducedValuation S := rfl
theorem monotone_ultraproduct_class : Monotone (U.inducedValuation (ι := ι)) :=
  fun _ _ h => OrderHomClass.mono (U.hom.app ι) (assembled_subspaces_le_iff.2 h)
theorem cls_eq_of_eventually_eq {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.inducedValuation S = U.inducedValuation T :=
  (U.subspaceLatticeUltraproduct ι).cls_eq_of_eventually_eq h
include U in
theorem tendsto_total_valuation_ultralimit : Tendsto (fun i => (M i).totalValuation) 𝒰 (𝓝 N.totalValuation) := by
  simpa only [total_valuation_eq_total_mass] using (U.subspaceLatticeUltraproduct Unit).tendsto_total_valuation_ultralimit
end LatticeUltralimit
end RankedSubspaceSystem
namespace UltraproductCalculus
open RankedSubspaceSystem
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → RankedSubspaceSystem.{u} R}
  {N N' : RankedSubspaceSystem.{u} R}
  (U : LatticeUltralimit 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem ultraproduct_map_eq_of_class_eq (U' : LatticeUltralimit 𝒰 M' N') {φ : ∀ i, (M i).toSubspaceSystem.Hom (M' i).toSubspaceSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), IsRankPreservingHom (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.inducedValuation S = U.inducedValuation T) :
    U'.inducedValuation (fun i => (φ i).app ι (S i)) = U'.inducedValuation fun i => (φ i).app ι (T i) := by
  have hr : ∀ S, subspaceRank (U'.inducedValuation fun i => (φ i).app ι (S i)) = subspaceRank (U.inducedValuation S) := fun S => by
    rw [U'.ultraproduct_class_rank, U.ultraproduct_class_rank]
    exact real_ultralimit_congr_eventuallyEq (h.mono fun i hi => hi ι (S i))
  have key : ∀ {S T}, U.inducedValuation S ≤ U.inducedValuation T → U'.inducedValuation (fun i => (φ i).app ι (S i)) ≤ U'.inducedValuation fun i => (φ i).app ι (T i) := fun l => by
    rw [← inf_eq_left]
    refine eq_of_le_of_not_lt inf_le_left fun hlt => (strictMono_subspace_rank hlt).ne ?_
    rw [← U'.ultraproduct_class_inf, hr, ← inf_eq_left.2 l, ← U.ultraproduct_class_inf, ← hr]
    aesop
  aesop
end UltraproductCalculus
namespace RankedSubspaceSystem.LatticeUltralimit
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → RankedSubspaceSystem.{u} R}
  {N N' : RankedSubspaceSystem.{u} R}
  (U : LatticeUltralimit 𝒰 M N)
open MetricCone
abbrev filtrationUltralimit (x : ∀ i, (M i).F) : N.F := (U.subspaceLatticeUltraproduct Unit).filtrationUltralimit x
/-- Maps a subspace class by applying the component homomorphisms to a chosen representative family. -/
private def ultraproductSubspaceMap (φ : ∀ i, (M i).toSubspaceSystem.Hom (M i).toSubspaceSystem) (ι : Type)
    [Fintype ι] (A : N.Sub ι) : N.Sub ι :=
  U.inducedValuation fun i => (φ i).app ι ((U.surjective_quotient_projection A).choose i)
private theorem ultraproduct_subspace_map_class {φ : ∀ i, (M i).toSubspaceSystem.Hom (M i).toSubspaceSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), IsRankPreservingHom (φ i)) {ι : Type} [Fintype ι] S :
    U.ultraproductSubspaceMap φ ι (U.inducedValuation S) = U.inducedValuation fun i => (φ i).app ι (S i) :=
  UltraproductCalculus.ultraproduct_map_eq_of_class_eq U U h (U.surjective_quotient_projection _).choose_spec
/-- Compatible subspace maps or agreeing rank data on generators determine a rank-preserving homomorphism between the systems. -/
theorem exists_rank_preserving_hom (φ : ∀ i, (M i).toSubspaceSystem.Hom (M i).toSubspaceSystem)
    (h : ∀ᶠ i in (𝒰 : Filter I), IsRankPreservingHom (φ i)) : ∃ Φ : N.toSubspaceSystem.Hom N.toSubspaceSystem, IsRankPreservingHom Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.inducedValuation S) = U.inducedValuation fun i => (φ i).app ι (S i) := by
  refine ⟨{ app := fun ι _ =>
              { toFun := U.ultraproductSubspaceMap φ ι
                map_sup' := U.surjective_quotient_projection.forall₂.2 fun S T => by
                  simp [← U.ultraproduct_class_sup, U.ultraproduct_subspace_map_class h, Pi.sup_def]
                map_inf' := U.surjective_quotient_projection.forall₂.2 fun S T => by
                  simp [← U.ultraproduct_class_inf, U.ultraproduct_subspace_map_class h, Pi.inf_def]
                map_top' := by simp [← U.cls_top_eq_top, U.ultraproduct_subspace_map_class h, Pi.top_def]
                map_bot' := by simp [← U.cls_bot_eq_bot, U.ultraproduct_subspace_map_class h, Pi.bot_def] }
            app_map_eq := fun t => U.surjective_quotient_projection.forall.2 fun S => by
              simp [← U.ultraproduct_class_matrix_map, U.ultraproduct_subspace_map_class h, (φ _).app_map_eq]
            app_pullback_eq := fun t => U.surjective_quotient_projection.forall.2 fun S => by
              simp [← U.ultraproduct_class_matrix_comap, U.ultraproduct_subspace_map_class h, (φ _).app_pullback_eq] },
    fun ι _ => U.surjective_quotient_projection.forall.2 fun S => ?_,
    fun _ _ => U.ultraproduct_subspace_map_class h⟩
  simpa [U.ultraproduct_subspace_map_class h, U.ultraproduct_class_rank] using
    real_ultralimit_congr_eventuallyEq (h.mono fun i hi => hi ι (S i))
/-- Componentwise rank-preserving maps obeying the group laws induce a group action on the ranked ultraproduct. -/
private theorem exists_action_of_component_homs {G : Type} [Group G] (φ : G → ∀ i, (M i).toSubspaceSystem.Hom (M i).toSubspaceSystem)
    (hk : ∀ g i, IsRankPreservingHom (φ g i)) (h1 : ∀ i ι [Fintype ι] A, (φ 1 i).app ι A = A)
    (hm : ∀ g g' i ι [Fintype ι] A, (φ (g * g') i).app ι A = (φ g i).app ι ((φ g' i).app ι A)) :
    ∃ b : SubspaceSystemAction G N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.inducedValuation S) = U.inducedValuation fun i => (φ g i).app ι (S i) := by
  choose Φ hGroupMapsPreserveRank hΦ using fun g => U.exists_rank_preserving_hom (φ g) (.of_forall (hk g))
  exact ⟨{ hom := Φ, subspaceRank := hGroupMapsPreserveRank
           one := fun ι _ => U.surjective_quotient_projection.forall.2 fun S => by simp_all
           mul := fun g g' ι _ => U.surjective_quotient_projection.forall.2 fun S => by simp_all }, hΦ⟩
theorem exists_equivariant_group_action {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, SubspaceSystemAction (G i) (M i)) :
    ∃ b : SubspaceSystemAction (∀ i, G i) N, ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.inducedValuation S) = U.inducedValuation fun i => ((a i).hom (g i)).app ι (S i) :=
  U.exists_action_of_component_homs (G := ∀ i, G i) (fun g i => (a i).hom (g i)) (fun g i => (a i).group_hom_is_rank_preserving (g i))
    (fun i => (a i).one) (fun g g' i => (a i).mul (g i) (g' i))
/-- Actions of a common group on all components induce an action of that group on the ranked ultraproduct. -/
theorem exists_fixed_group_ultraproduct_action {G : Type} [Group G] (a : ∀ i, SubspaceSystemAction G (M i)) : ∃ b : SubspaceSystemAction G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.inducedValuation S) = U.inducedValuation fun i => ((a i).hom g).app ι (S i) :=
  U.exists_action_of_component_homs (fun g i => (a i).hom g) (fun g i => (a i).group_hom_is_rank_preserving g)
    (fun i => (a i).one) (fun g g' i => (a i).mul g g')
/-- Componentwise ranked morphisms induce a ranked morphism between the ultraproducts with the specified action on classes. -/
theorem exists_ultraproduct_morphism (U' : LatticeUltralimit 𝒰 M' N') (d : ∀ i, RankPreservingSubspaceMorphism (M i) (M' i)) : ∃ D : RankPreservingSubspaceMorphism N N',
    ∀ ι [Fintype ι] S, D.gradedTarget ι (U.inducedValuation S) = U'.inducedValuation fun i => (d i).gradedTarget ι (S i) := by
  choose F hF _ using fun ι (_ : Fintype ι) => (U.subspaceLatticeUltraproduct ι).ultralimit_order_comparison (U'.subspaceLatticeUltraproduct ι)
    (fun i => (d i).gradedTarget ι) 1 (.of_forall fun i => ⟨(d i).gradedTarget ι |>.monotone, fun A B _ => by
      simp [lattice_val_eq_subspace_rank, RankPreservingSubspaceMorphism.preserves_subspace_rank]⟩)
  simp at hF
  refine ⟨⟨F, fun ι _ => U.surjective_quotient_projection.forall.2 fun S => ?_, fun ι _ => ?_,
    fun t => U.surjective_quotient_projection.forall.2 fun S => ?_, fun t => U.surjective_quotient_projection.forall.2 fun S => ?_,
    U.surjective_quotient_projection.forall.2 fun S => U.surjective_quotient_projection.forall.2 fun T => ?_⟩, hF⟩
  · simp [hF ι _, U.ultraproduct_class_rank, U'.ultraproduct_class_rank, RankPreservingSubspaceMorphism.preserves_subspace_rank]
  · simp [← U.cls_top_eq_top, hF, ← U'.cls_top_eq_top, Pi.top_def, RankPreservingSubspaceMorphism.image_top_eq_top]
  · simpa [hF, ← U.ultraproduct_class_matrix_map, ← U'.ultraproduct_class_matrix_map] using U'.monotone_ultraproduct_class fun i => (d i).map_le t (S i)
  · simpa [hF, ← U.ultraproduct_class_matrix_comap, ← U'.ultraproduct_class_matrix_comap] using U'.monotone_ultraproduct_class fun i => (d i).le_comap t (S i)
  · simp [← U.ultraproduct_class_direct_sum, hF, ← U'.ultraproduct_class_direct_sum, RankPreservingSubspaceMorphism.image_direct_sum_eq]
theorem rank_ultraproduct_morphism_app {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    subspaceRank (U.inducedValuation fun i => (d i).gradedTarget ι A) = subspaceRank A := by simp [U.ultraproduct_class_rank, RankPreservingSubspaceMorphism.preserves_subspace_rank]
def inducedRankedMorphism {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) : RankPreservingSubspaceMorphism M₀ N where
  gradedTarget ι _ := ⟨fun A => U.inducedValuation fun i => (d i).gradedTarget ι A,
    fun _ _ h => U.monotone_ultraproduct_class fun i => ((d i).gradedTarget ι).mono h⟩
  preserves_subspace_rank := U.rank_ultraproduct_morphism_app d
  image_top_eq_top ι _ := (congrArg U.inducedValuation (funext fun i => (d i).image_top_eq_top ι)).trans U.cls_top_eq_top
  map_le t A := (U.ultraproduct_class_matrix_map t _).symm.trans_le (U.monotone_ultraproduct_class fun i => (d i).map_le t A)
  le_comap t B := (U.monotone_ultraproduct_class fun i => (d i).le_comap t B).trans_eq (U.ultraproduct_class_matrix_comap t _)
  image_direct_sum_eq A B := (congrArg U.inducedValuation (funext fun i => (d i).image_direct_sum_eq A B)).trans (U.ultraproduct_class_direct_sum _ _)
theorem ultraproduct_morphism_subspace_app {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.inducedRankedMorphism d).gradedTarget ι A = U.inducedValuation fun i => (d i).gradedTarget ι A := rfl
theorem ultrafilter_bounded_morphism_filtration {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) (x : M₀.F) :
    ValuedFiltration.IsUltrafilterTight 𝒰 fun i => (d i).actOnFiltration2 x :=
  ValuedFiltration.IsUltrafilterTight.tight_of_eventually_fixed_slope_measure (Filter.Eventually.of_forall fun i => (d i).morphism_filtration_slope_measure x)
theorem induced_morphism_filtration_eq {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) (x : M₀.F) :
    (U.inducedRankedMorphism d).actOnFiltration2 x = U.filtrationUltralimit fun i => (d i).actOnFiltration2 x :=
  (U.subspaceLatticeUltraproduct Unit).map_fixed_filtration_ultralimit _ _ _ _ _ _ (fun _ => (U.subspace_lattice_ultraproduct_cls _).symm) x
/-- The ultraproduct morphism intertwines the actions when the component morphisms do and the target action acts componentwise on classes. -/
theorem ultraproduct_morphism_equivariant {M₀ : RankedSubspaceSystem.{u} R} (d : ∀ i, RankPreservingSubspaceMorphism M₀ (M i)) {G : Type} [Group G] {a₀ : SubspaceSystemAction G M₀}
    {a : ∀ i, SubspaceSystemAction G (M i)} (h : ∀ i, (d i).IsEquivariantSubspaceMap a₀ (a i)) {b : SubspaceSystemAction G N}
    (hb : ∀ g ι [Fintype ι] S,
      (b.hom g).app ι (U.inducedValuation S) = U.inducedValuation fun i => ((a i).hom g).app ι (S i)) :
    (U.inducedRankedMorphism d).IsEquivariantSubspaceMap a₀ b := fun g ι _ A =>
  (congrArg U.inducedValuation (funext fun i => h i g ι A)).trans (hb g ι _).symm
/-- Combines homomorphisms from a fixed source system into one homomorphism to the ultraproduct. -/
def homToUltraproduct {M₀ : RankedSubspaceSystem.{u} R} (φ : ∀ i, M₀.toSubspaceSystem.Hom (M i).toSubspaceSystem) : M₀.toSubspaceSystem.Hom N.toSubspaceSystem :=
  U.hom.comp (SubspaceSystem.Hom.productHom φ)
theorem hom_to_ultraproduct_app {M₀ : RankedSubspaceSystem.{u} R} (φ : ∀ i, M₀.toSubspaceSystem.Hom (M i).toSubspaceSystem) (ι : Type) [Fintype ι]
    (A : M₀.Sub ι) :
    (U.homToUltraproduct φ).app ι A = U.inducedValuation fun i => (φ i).app ι A := rfl
/-- A morphism induced on ultraproducts acts on a filtration class by applying the component morphisms to the representatives. -/
theorem morphism_ultraproduct_filtration (U' : LatticeUltralimit 𝒰 M' N') (d : ∀ i, RankPreservingSubspaceMorphism (M i) (M' i)) {D : RankPreservingSubspaceMorphism N N'}
    (hD : ∀ ι [Fintype ι] S, D.gradedTarget ι (U.inducedValuation S) = U'.inducedValuation fun i => (d i).gradedTarget ι (S i)) {x : ∀ i, (M i).F}
    (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) : D.actOnFiltration2 (U.filtrationUltralimit x) = U'.filtrationUltralimit fun i => (d i).actOnFiltration2 (x i) :=
  (U.subspaceLatticeUltraproduct Unit).map_commutes_with_filtration_ultralimit (U'.subspaceLatticeUltraproduct Unit) _ _ _ _ _ _ (fun a => by simp_all) hx
/-- The action of a fixed group element on an ultraproduct filtration is computed from its component actions. -/
theorem action_ultraproduct_filtration {G : Type} [Group G] {b : SubspaceSystemAction G N} {g : G} {φ : ∀ i, (M i).toSubspaceSystem.Hom (M i).toSubspaceSystem}
    (h : ∀ i, IsRankPreservingHom (φ i))
    (hb : ∀ S, (b.hom g).app Unit (U.inducedValuation S) = U.inducedValuation fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : ValuedFiltration.IsUltrafilterTight 𝒰 x) :
    b.actOnFiltration2 g (U.filtrationUltralimit x) = U.filtrationUltralimit fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.subspaceLatticeUltraproduct Unit).map_commutes_with_filtration_ultralimit (U.subspaceLatticeUltraproduct Unit) _ _ _ _ (b.subspaceRank g Unit) ((b.hom g).app Unit).map_top'
    (fun a => by simp_all) hx
end RankedSubspaceSystem.LatticeUltralimit
namespace SubspaceSystem
variable {R : Type} [CommRing R] {M N : SubspaceSystem.{u} R} {ι : Type} [hι : Fintype ι]

/-- States that a family contains bottom and is closed under meets, joins, matrix images and matrix preimages. -/
structure IsClosedSubspaceFamily (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.pullbackTensorValuation t ∈ C ι

theorem is_closed_family_generated (𝒰 : Set (M.Sub Unit)) : IsClosedSubspaceFamily fun ι _ => {A | IsGeneratedSubspace 𝒰 ι A} where
  bot ι _ := IsGeneratedSubspace.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace IsClosedSubspaceFamily
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem mem_closed_family_iff (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  simpa

variable (h : IsClosedSubspaceFamily C)
include h

theorem realized_subspaces_closed :
    IsSubspaceSystemFamily R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, hFirstClosedFamilyMem⟩ ⟨hb, hSecondClosedFamilyMem⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf hFirstClosedFamilyMem hSecondClosedFamilyMem⟩
  sup_mem := fun ⟨ha, hFirstClosedFamilyMem⟩ ⟨hb, hSecondClosedFamilyMem⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup hFirstClosedFamilyMem hSecondClosedFamilyMem⟩
  map_mem t := fun ⟨ha, hFirstClosedFamilyMem⟩ => ⟨M.map_mem t ha, fun {_} => h.map t hFirstClosedFamilyMem⟩
  matrix_preimage_mem := by
    rintro ι κ i₁ _ t B ⟨hb, hSecondClosedFamilyMem⟩
    refine ⟨M.matrix_preimage_mem t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t hSecondClosedFamilyMem

/-- Forms the subspace system whose admissible subspaces are given by the specified family or presentations. -/
def presentedSubspaceSystem : SubspaceSystem.{u} R :=
  ofSubspaceFamily M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.realized_subspaces_closed

/-- Includes the subspaces of a subsystem into the ambient subspace system. -/
def subsystemInclusion : h.presentedSubspaceSystem.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map_eq _ _ := rfl
  app_pullback_eq _ _ := rfl

theorem range_inclusion_eq_closed_family : Set.range (h.subsystemInclusion.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (mem_closed_family_iff A).2 hA⟩, rfl⟩⟩

theorem mem_closed_family_of_generated {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : IsGeneratedSubspace 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => aesop
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.presentedSubspaceSystem where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (mem_closed_family_iff _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.subspace_hom_app_bot (ι := ι)) :) }
  app_map_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_map_eq t A) :)
  app_pullback_eq t A := Subtype.ext (congrArg Subtype.val (φ.app_pullback_eq t A) :)
end IsClosedSubspaceFamily

/-- Every subspace generated by liftable generators has a generated preimage under the homomorphism. -/
theorem Hom.exists_generated_preimage_of_hom (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : IsGeneratedSubspace 𝒰 ι B) :
    ∃ A, IsGeneratedSubspace 𝒱 ι A ∧ φ.app ι A = B :=
  (show IsClosedSubspaceFamily fun ι _ => {B | ∃ A, IsGeneratedSubspace 𝒱 ι A ∧ φ.app ι A = B} from
    ⟨fun ι _ => ⟨⊥, IsGeneratedSubspace.bot ι, φ.subspace_hom_app_bot⟩,
      fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by simp_all⟩,
      fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by simp_all⟩,
      fun t => fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.app_map_eq, e]⟩,
      fun t => fun ⟨B, hB, e⟩ => ⟨B.pullbackTensorValuation t, hB.comap t, by rw [φ.app_pullback_eq, e]⟩⟩).mem_closed_family_of_generated (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SubspaceSystem

namespace RankedSubspaceSystem
open SubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem is_relative_rank_on_subsystem (h : IsClosedSubspaceFamily C) :
    IsRelativeRank h.presentedSubspaceSystem fun A B => M.rel (h.subsystemInclusion.app _ A) (h.subsystemInclusion.app _ B) where
  rel_eq_zero_of_le hAB := M.rel_eq_zero_of_le (h.subsystemInclusion.mono hAB)
  rel_eq_rel_inf_right A B := (h.subsystemInclusion.subspace_hom_app_inf A B).symm ▸ M.rel_eq_rel_inf_right _ _
  rel_add hCB hBA := M.rel_add (h.subsystemInclusion.mono hCB) (h.subsystemInclusion.mono hBA)
  rel_map t A B := by rw [Hom.subspace_hom_app_sup, h.subsystemInclusion.app_map_eq, h.subsystemInclusion.app_pullback_eq]
                      exact M.rel_map t _ _

theorem mem_subspace_closure_of_seq_limit {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ ContinuousValuedLattice.valuationClosure s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, relative_rank_ne_top, rel_toReal_eq_lattice_rel, ContinuousValuedLattice.valuation_distance_eq_rel_add_rel, add_comm] using hn

/-- A metrically closed subspace family inherits a ranked subspace system structure from the ambient system. -/
theorem ranked_structure_of_closed_subsystem (h : SubspaceSystem.IsClosedSubspaceFamily C)
    (hc : ∀ ι [Fintype ι], ContinuousValuedLattice.valuationClosure (L := M.Sub ι) (C ι) ⊆ C ι) : IsFiniteCompleteRelativeRank
    (RelativeRankSubspaceSystem.ofSubspaceFamily h.presentedSubspaceSystem (fun A B => M.rel (h.subsystemInclusion.app _ A) (h.subsystemInclusion.app _ B)) (is_relative_rank_on_subsystem h)) where
  strict hAB := M.strict hAB
  fin := relative_rank_ne_top _ _
  complete := by
    constructor <;> intro ι _ A hA hb
    on_goal 1 => obtain ⟨B, h0, hlim⟩ := M.complete.up (h.subsystemInclusion.app ι <| A ·) (fun _ _ hmn => h.subsystemInclusion.mono (hA hmn)) hb
    on_goal 2 => obtain ⟨B, h0, hlim⟩ := M.complete.down (h.subsystemInclusion.app ι <| A ·) (fun _ _ hmn => h.subsystemInclusion.mono (hA hmn)) hb
    all_goals exact ⟨⟨B.1, (IsClosedSubspaceFamily.mem_closed_family_iff B).2 <| hc ι <| mem_subspace_closure_of_seq_limit
      (A := (h.subsystemInclusion.app ι <| A ·)) (fun n => (A n).2.2) (by simpa only [h0, zero_add, add_zero] using hlim)⟩, h0, hlim⟩
end RankedSubspaceSystem
namespace SubspaceSystem
variable {R : Type} [CommRing R]

theorem Sub.matrix_comap_fromRows_bot {M : SubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (p : Matrix ι μ R) (k : Matrix κ μ R) :
    Sub.pullbackTensorValuation (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.pullbackTensorValuation k ⊥ ⊓ Sub.pullbackTensorValuation p ⊥ :=
  Sub.ext fun x => by
    simp [generated_action_fromRows_apply, funext_iff, and_comm]

/-- Two systems admit a common source with homomorphisms that jointly lift every pair of unit subspaces. -/
theorem exists_common_covering_system (M N : SubspaceSystem.{u} R) : ∃ (P : SubspaceSystem.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  let F : Bool → SubspaceSystem.{u} R := fun b => cond b M N
  obtain ⟨φ, hφ⟩ := exists_product_system_projection (N := F) true
  obtain ⟨ψ, hψ⟩ := exists_product_system_projection (N := F) false
  exact ⟨indexedSubspaceProduct F, φ, ψ, fun A B =>
    ⟨assembleSubspaces fun b => Bool.rec (motive := fun b => (F b).Sub Unit) B A b, hφ Unit _, hψ Unit _⟩⟩
end SubspaceSystem

namespace RankedSubspaceSystem
open SubspaceSystem
variable {R : Type} [CommRing R] {M N : RankedSubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

/-- The rank of the image of a kernel intersection is the stacked-image rank minus the rank of the constraint image. -/
theorem rank_kernel_image_eq_rank_sub (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    subspaceRank ((S ⊓ Sub.pullbackTensorValuation k ⊥).map p : M.Sub ι) =
      subspaceRank (S.map (Matrix.fromRows p k) : M.Sub _) - subspaceRank (S.map k : M.Sub κ) := by
  have h1 := rank_eq_matrix_image_add_kernel (Matrix.fromRows p k) S
  rw [Sub.matrix_comap_fromRows_bot, ← inf_assoc] at h1
  linarith [rank_eq_matrix_image_add_kernel k S, rank_eq_matrix_image_add_kernel p (S ⊓ Sub.pullbackTensorValuation k ⊥)]

theorem product_matrix_map_eq_iSup_columns (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.indexedSubspaceProduct U).map t = (⨆ i, Sub.localFiltrationBoxDefect (fun k => t k ((), i)) (U i) : M.Sub κ) := by
  rw [iSup_column_images_eq_product_map (fun k i => t k ((), i)) U]
  rfl

end RankedSubspaceSystem
namespace RankedSubspaceSystem
variable {R : Type} [CommRing R]
open SubspaceSystem ContinuousValuedLattice
/-- Collects subspaces that can be approximated arbitrarily closely by algebraically generated subspaces. -/
def generatedSubspaceClosure (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SubspaceSystem.IsGeneratedSubspace 𝒰 ι B ∧ ContinuousValuedLattice.valuationDistance A B < ε}

private theorem is_closed_family_generated_closure (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubspaceSystem.IsClosedSubspaceFamily (M := M.toSubspaceSystem) fun ι _ => M.generatedSubspaceClosure 𝒰 ι where
  bot ι _ := subset_valuation_closure _ ((SubspaceSystem.is_closed_family_generated 𝒰).bot ι)
  inf {ι} _ {_ _} hA hB := infClosed_valuation_closure (L := M.Sub ι) (fun _ ha _ hb => (SubspaceSystem.is_closed_family_generated 𝒰).inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := supClosed_valuation_closure (L := M.Sub ι) (fun _ ha _ hb => (SubspaceSystem.is_closed_family_generated 𝒰).sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, hB.map t, (lattice_dist_matrix_map_le t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.pullbackTensorValuation t, hB.comap t, (lattice_dist_matrix_comap_le t A B).trans_lt hAB⟩

theorem generated_closure_subspaces_closed (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : IsSubspaceSystemFamily R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.generatedSubspaceClosure 𝒰 ι} :=
  (is_closed_family_generated_closure M 𝒰).realized_subspaces_closed
/-- Forms the subspace system of all subspaces in the metric closure of the algebraically generated family. -/
def topologicallyGeneratedSubsystem (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubspaceSystem.{u} R :=
  SubspaceSystem.ofSubspaceFamily M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.generatedSubspaceClosure 𝒰 ι})
    (generated_closure_subspaces_closed M 𝒰)
theorem is_relative_rank_generated_subsystem (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    IsRelativeRank (topologicallyGeneratedSubsystem M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  is_relative_rank_on_subsystem (is_closed_family_generated_closure M 𝒰)
/-- The generated subsystem inherits a finite complete relative rank from the ambient ranked system. -/
theorem is_finite_complete_rel_rank_generated (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : IsFiniteCompleteRelativeRank
    (RelativeRankSubspaceSystem.ofSubspaceFamily (topologicallyGeneratedSubsystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
      (is_relative_rank_generated_subsystem M 𝒰)) :=
  ranked_structure_of_closed_subsystem (is_closed_family_generated_closure M 𝒰) fun _ _ => (valuation_closure_idem _).subset
def gen (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : RankedSubspaceSystem.{u} R := RankedSubspaceSystem.ofSubspaceFamily
  (RelativeRankSubspaceSystem.ofSubspaceFamily (topologicallyGeneratedSubsystem M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩)
    (is_relative_rank_generated_subsystem M 𝒰))
  (is_finite_complete_rel_rank_generated M 𝒰)
/-- Includes each subspace of the topologically generated ranked subsystem into the ambient ranked system. -/
def generatedSubsystemInclusion (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubspaceSystem.Hom M.toSubspaceSystem where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map_eq _ _ := rfl
  app_pullback_eq _ _ := rfl
section Gen
variable {M : RankedSubspaceSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem generated_inclusion_preserves_rank : IsRankPreservingHom (M.generatedSubsystemInclusion 𝒰) := rank_preserving_of_rel_preserving fun _ _ _ _ => rfl
theorem generated_mem_generated_closure {A : M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) : A ∈ M.generatedSubspaceClosure 𝒰 ι :=
  subset_valuation_closure _ h
theorem range_generated_inclusion : Set.range ((M.generatedSubsystemInclusion 𝒰).app ι) = M.generatedSubspaceClosure 𝒰 ι := (is_closed_family_generated_closure M 𝒰).range_inclusion_eq_closed_family
theorem generated_subsystem_closure_eq_univ : (M.gen 𝒰).generatedSubspaceClosure ((M.generatedSubsystemInclusion 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ := by
  refine Set.eq_univ_of_forall fun A ε hε => ?_
  obtain ⟨B, hB, hd⟩ := range_generated_inclusion.subset ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := (M.generatedSubsystemInclusion 𝒰).exists_generated_preimage_of_hom (𝒱 := (M.generatedSubsystemInclusion 𝒰).app Unit ⁻¹' 𝒰) (fun _ hU => let ⟨V, hV⟩ := range_generated_inclusion.symm.subset (generated_mem_generated_closure (.gen hU)); ⟨V, show _ ∈ 𝒰 from hV ▸ hU, hV⟩) hB
  aesop
/-- Passes to the metric closure of the family supplied by the construction. -/
theorem generatedSubspaceClosure.closeGeneratedSubspaces : ContinuousValuedLattice.valuationClosure (M.generatedSubspaceClosure 𝒰 ι) ⊆ M.generatedSubspaceClosure 𝒰 ι := (valuation_closure_idem _).subset

theorem generatedSubspaceClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.generatedSubspaceClosure 𝒱 Unit) : M.generatedSubspaceClosure 𝒰 ι ⊆ M.generatedSubspaceClosure 𝒱 ι :=
  fun _ hA => generatedSubspaceClosure.closeGeneratedSubspaces fun ε hε =>
    let ⟨B, hB, hd⟩ := hA ε hε; ⟨B, (is_closed_family_generated_closure M 𝒱).mem_closed_family_of_generated h hB, hd⟩
/-- The image of the generated subsystem's filtration map consists exactly of filtrations whose steps lie in the generated closure. -/
theorem range_generated_filtration_map :
    Set.range (mapFiltration (M.generatedSubsystemInclusion 𝒰) (generated_inclusion_preserves_rank Unit)) = {y | ∀ a, y.step a ∈ M.generatedSubspaceClosure 𝒰 Unit} := by
  have hk : IsRankPreservingHom (M.generatedSubsystemInclusion 𝒰) := generated_inclusion_preserves_rank
  ext y
  refine ⟨by rintro ⟨x, rfl⟩ a
             exact range_generated_inclusion.subset ⟨_, rfl⟩, fun hy => ?_⟩
  let s : ℝ → (M.gen 𝒰).Sub Unit := fun a =>
    ⟨(y.step a).1, (SubspaceSystem.IsClosedSubspaceFamily.mem_closed_family_iff (C := fun ι _ => M.generatedSubspaceClosure 𝒰 ι) (y.step a)).2 (hy a)⟩
  have statusFlagWeight : ∀ a, val (s a) = val (y.step a) := by aesop
  refine ⟨ValuedFiltration.ofSubspaceFamily s
    { anti := fun a b hab => hk.app_le_app_iff_of_order_reflecting.1 (y.anti hab)
      left := fun a => hk.injective_app_of_rank_preserving (by simp [hk.rank_preserving_hom_app_iInf]
                                                               exact y.left a)
      top := hk.injective_app_of_rank_preserving (by rw [hk.rank_preserving_hom_app_iSup, Hom.subspace_hom_app_top]
                                                     exact y.top)
      bot := hk.injective_app_of_rank_preserving (by rw [hk.rank_preserving_hom_app_iInf, Hom.subspace_hom_app_bot]
                                                     exact y.bot)
      integrable_pos_valuation_tail := by simpa only [statusFlagWeight] using y.integrable_pos_valuation_tail
      integrable_neg_valuation_deficit := by simpa only [statusFlagWeight, total_valuation_eq_total_mass, hk.totalValuation] using y.integrable_neg_valuation_deficit }, rfl⟩
theorem SubspaceSystemAction.action_commutes_with_map {G : Type} [Group G] (a : SubspaceSystemAction G M)
    (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.generatedSubspaceClosure 𝒰 Unit) :
    ∃ b : SubspaceSystemAction G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.generatedSubsystemInclusion 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.generatedSubsystemInclusion 𝒰).app ι A) := by
  let φ : G → (M.gen 𝒰).toSubspaceSystem.Hom (M.gen 𝒰).toSubspaceSystem := fun g =>
    (is_closed_family_generated_closure M 𝒰).lift ((a.hom g).comp (M.generatedSubsystemInclusion 𝒰)) fun ι _ A =>
      generatedSubspaceClosure.closeGeneratedSubspaces fun ε hε =>
        let ⟨B, hB, hd⟩ := range_generated_inclusion.subset ⟨A, rfl⟩ ε hε
        ⟨_, (is_closed_family_generated_closure M 𝒰).mem_closed_family_of_generated (Set.image_subset_iff.2 (h g))
          ((a.hom g).mapGeneratedSubspace (𝒱 := (a.hom g).app Unit '' 𝒰) (fun U hU => .gen ⟨U, hU, rfl⟩) hB),
          by rwa [Hom.subspace_hom_comp_app, (a.group_hom_is_rank_preserving g).valuationDistance]⟩
  have hφ : ∀ g ι [Fintype ι] A,
      (M.generatedSubsystemInclusion 𝒰).app ι ((φ g).app ι A) = (a.hom g).app ι ((M.generatedSubsystemInclusion 𝒰).app ι A) :=
    by aesop
  exact ⟨⟨⟨φ, fun ι _ A => generated_inclusion_preserves_rank.injective_app_of_rank_preserving (by rw [hφ, a.one]),
    fun g g' ι _ A => generated_inclusion_preserves_rank.injective_app_of_rank_preserving (by rw [hφ, a.mul, hφ, hφ])⟩,
    fun g ι _ A => by rw [← generated_inclusion_preserves_rank ι ((φ g).app ι A), hφ, a.subspaceRank, generated_inclusion_preserves_rank]⟩, hφ⟩
end Gen
theorem exists_rank_preserving_hom {T : Type} (M N : RankedSubspaceSystem.{u} R) (U : Option T → M.Sub Unit)
    (V : Option T → N.Sub Unit) (hU : U none = ⊤) (hV : V none = ⊤)
    (hgen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) (U (a i))) =
      subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubspaceSystem.Hom N.toSubspaceSystem, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), subspaceRank (M := N) (φ.app ι A) = subspaceRank A := by
  obtain ⟨P, φ, ψ, hP⟩ := SubspaceSystem.exists_common_covering_system M.toSubspaceSystem N.toSubspaceSystem
  choose W hW using fun j => hP (U j) (V j)
  have hC := SubspaceSystem.is_closed_family_generated (M := P) (Set.range W)
  have hlg' : ∀ ι [Fintype ι] (A : P.Sub ι), SubspaceSystem.IsGeneratedSubspace (Set.range W) ι A → subspaceRank (M := N) (ψ.app ι A) = subspaceRank (M := M) (φ.app ι A) := fun ι _ A hA => by
    obtain ⟨n, m, W', k, p, hW', rfl⟩ := hA.exists_fin_subspace_presentation
    have ex : ∀ j, ∃ o, φ.app Unit (W' j) = U o ∧ ψ.app Unit (W' j) = V o := fun j => by
      rcases hW' j with ⟨o, ho⟩ | ho
      · grind
      · exact ⟨none, by simp_all, by simp_all⟩
    choose a ha using ex
    have key : ∀ {κ' : Type} [Fintype κ'] (t : Matrix κ' (Unit × Fin n) R),
        subspaceRank (M := N) ((Sub.indexedSubspaceProduct fun j => V (a j)).map t) =
          subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun j => U (a j)).map t) := fun t => by
      rw [product_matrix_map_eq_iSup_columns, product_matrix_map_eq_iSup_columns, h a fun k i => t k ((), i)]
    simp [Hom.app_map_eq, Hom.app_pullback_eq, Hom.subspace_hom_app_indexed_product, ha]
    rw [rank_kernel_image_eq_rank_sub, rank_kernel_image_eq_rank_sub, key, key]
  have hd : Hom.HasRelativeRankDenseRange (N := M.toCompleteRelativeRankSystem.toRelativeRankSubspaceSystem) (φ.comp hC.subsystemInclusion) := by
    intro ι _ B ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    rw [ENNReal.ofReal_pos] at hr
    obtain ⟨b, hb, hdb⟩ := (hgen ι).symm.subset (Set.mem_univ B) r hr
    obtain ⟨A₀, hA₀, rfl⟩ :=
      φ.exists_generated_preimage_of_hom (𝒱 := Set.range W) (𝒰 := Set.range U)
        (fun _ ⟨j, hj⟩ => ⟨W j, ⟨j, rfl⟩, (hW j).1.trans hj⟩) hb
    obtain ⟨A, hA⟩ := hC.range_inclusion_eq_closed_family.symm.subset hA₀
    refine ⟨A, ?_⟩
    rw [Hom.subspace_hom_comp_app, hA, rel_eq_ofReal_lattice_rel, rel_eq_ofReal_lattice_rel,
      ← ENNReal.ofReal_add (rel_nonneg _ _) (rel_nonneg _ _), ← valuation_distance_eq_rel_add_rel,
      valuation_distance_comm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).2 hdb).trans hrε
  obtain ⟨χ, ⟨hExtensionAgreesOnImage, hExtensionPreservesRel⟩, -⟩ := hd.extendFromDenseImage (P := N.toCompleteRelativeRankSystem) (ψ.comp hC.subsystemInclusion) 1
    fun ι _ A B => by
      simp only [ENNReal.coe_one, one_mul, rel_eq_ofReal_lattice_rel, rel, Hom.subspace_hom_comp_app, ← Hom.subspace_hom_app_inf,
        lattice_val_eq_subspace_rank, (fun (ι : Type) [Fintype ι] A => hlg' ι _ (hC.range_inclusion_eq_closed_family.subset ⟨A, rfl⟩))]
  refine ⟨χ, fun j => ?_, rank_preserving_of_rel_preserving fun ι _ A B => by simp_all⟩
  obtain ⟨A, hA⟩ :=
    hC.range_inclusion_eq_closed_family.symm.subset (SubspaceSystem.IsGeneratedSubspace.gen ⟨j, rfl⟩)
  simpa only [Hom.subspace_hom_comp_app, hA, hW] using hExtensionAgreesOnImage Unit A
/-- Rank-preserving homomorphisms are equal when they agree on a family that densely generates the source. -/
theorem hom_eq_of_agree_on_dense_generators {M N : RankedSubspaceSystem.{u} R} {𝒰 : Set (M.Sub Unit)}
    (hgen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubspaceSystem.Hom N.toSubspaceSystem} (hφ : IsRankPreservingHom φ) (hψ : IsRankPreservingHom ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) : φ = ψ :=
  Hom.ext fun ι _ A => by
    refine eq_of_valuation_distance_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (valuation_distance_nonneg _ _))
    obtain ⟨B, hB, hd⟩ := (hgen ι).symm.subset (Set.mem_univ A) (ε / 2) (half_pos hε)
    have := valuation_distance_triangle (φ.app ι A) (φ.app ι B) (ψ.app ι A)
    rw [hφ.valuationDistance, φ.subspace_hom_agree_on_generated h hB, hψ.valuationDistance, valuation_distance_comm B A] at this
    linarith
theorem exists_equivariant_group_action {T G : Type} [Group G] [MulAction G T] (M : RankedSubspaceSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) ((a i).elim ⊤ U)) =
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : SubspaceSystemAction G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  choose φ hChosenHomsOnTags hChosenHomsPreserveRank using fun g : G =>
    exists_rank_preserving_hom M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j)) rfl rfl (fun ι _ =>
    Set.univ_subset_iff.1 <| hgen ι ▸
      generatedSubspaceClosure.mono (by rintro _ ⟨j, rfl⟩
                                        exact generated_mem_generated_closure (.gen ⟨some j, rfl⟩)))
      (h g)
  have hU : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hChosenHomsOnTags g (some j)
  exact ⟨⟨⟨φ, fun ι _ A => by rw [(hom_eq_of_agree_on_dense_generators hgen (hChosenHomsPreserveRank 1) (IsRankPreservingHom.identityHom M)
    (by simp_all)), Hom.identity_subspace_hom_app], fun g g' ι _ A => by
    rw [(fun g g' =>
    hom_eq_of_agree_on_dense_generators hgen (hChosenHomsPreserveRank _) (IsRankPreservingHom.comp (hChosenHomsPreserveRank g') (hChosenHomsPreserveRank g))
      (by rintro _ ⟨j, rfl⟩
          rw [hU, Hom.subspace_hom_comp_app, hU, hU, mul_smul])), Hom.subspace_hom_comp_app]⟩, hChosenHomsPreserveRank⟩, hU⟩
end RankedSubspaceSystem
namespace RankedSubspaceSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem matrix_action_algebraMap_eq {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    generated_subspace_action W (t.map (algebraMap R S)) x = generated_subspace_action W t x := by
  ext k
  simp [generated_subspace_action_apply]

section Over
variable (M : RankedSubspaceSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubspaceSystem.IsAdmissibleEndomorphism (DistribSMul.toLinearMap R M.W s))

/-- Bundles multiplication by a larger-ring scalar as an admissible endomorphism over the smaller ring. -/
private def scalarAsAdmissibleEndomorphism (s : S) : M.toSubspaceSystem.admissibleEndomorphismAlgebra := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] in
private theorem endomorphism_matrix_scalar_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    x : SubspaceSystem.endomorphismMatrixAction (t.map (scalarAsAdmissibleEndomorphism M h)) x = generated_subspace_action M.W t x := by
  ext k
  simp [SubspaceSystem.endomorphism_matrix_action_apply, generated_subspace_action_apply, scalarAsAdmissibleEndomorphism]
private theorem restrictScalars_matrix_image {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (generated_subspace_action M.W t)).restrictScalars R =
      (A.restrictScalars R).map (SubspaceSystem.endomorphismMatrixAction (t.map (scalarAsAdmissibleEndomorphism M h))) := by
  ext y
  simp [endomorphism_matrix_scalar_action]
private theorem restrictScalars_matrix_preimage {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (generated_subspace_action M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (SubspaceSystem.endomorphismMatrixAction (t.map (scalarAsAdmissibleEndomorphism M h))) := by
  ext y
  simp [endomorphism_matrix_scalar_action]
include h in
theorem scalar_extension_subspaces_closed : IsSubspaceSystemFamily S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (restrictScalars_matrix_image M h t A).symm ▸ SubspaceSystem.endomorphism_matrix_map_mem _ ⟨_, hA⟩
  matrix_preimage_mem t B hB :=
    show _ ∈ M.D _ from (restrictScalars_matrix_preimage M h t B).symm ▸ SubspaceSystem.endomorphism_matrix_comap_mem _ ⟨_, hB⟩

/-- Uses submodules over the larger ring whose restrictions of scalars are admissible in the original system. -/
def scalarExtensionSubspaceSystem : SubspaceSystem.{u} S := SubspaceSystem.ofSubspaceFamily M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (scalar_extension_subspaces_closed M h)
/-- Views an admissible larger-ring subspace as a subspace of the original smaller-ring system. -/
def restrictAdmissibleScalars {ι : Type} (A : (scalarExtensionSubspaceSystem M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem restrict_admissible_scalars_sup {ι : Type} [Fintype ι] (A B : (scalarExtensionSubspaceSystem M h).Sub ι) :
    restrictAdmissibleScalars M h (A ⊔ B) = restrictAdmissibleScalars M h A ⊔ restrictAdmissibleScalars M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem restrict_admissible_scalars_matrix_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    A :
    restrictAdmissibleScalars M h (A.map t) = (restrictAdmissibleScalars M h A).endomorphismMatrixImage (t.map (scalarAsAdmissibleEndomorphism M h)) :=
  Subtype.ext (restrictScalars_matrix_image M h t A.1)
private theorem restrict_admissible_scalars_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    B :
    restrictAdmissibleScalars M h (B.pullbackTensorValuation t) = (restrictAdmissibleScalars M h B).endomorphismMatrixPreimage (t.map (scalarAsAdmissibleEndomorphism M h)) :=
  Subtype.ext (restrictScalars_matrix_preimage M h t B.1)

theorem is_relative_rank_of_restrictScalars : IsRelativeRank (scalarExtensionSubspaceSystem M h) fun A B => M.rel (restrictAdmissibleScalars M h A) (restrictAdmissibleScalars M h B) where
  rel_eq_zero_of_le hAB := M.rel_eq_zero_of_le hAB
  rel_eq_rel_inf_right A B := M.rel_eq_rel_inf_right (restrictAdmissibleScalars M h A) (restrictAdmissibleScalars M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [restrict_admissible_scalars_sup, restrict_admissible_scalars_matrix_map, restrict_admissible_scalars_comap]
    exact RelativeRankSubspaceSystem.rel_matrix_image_sup_eq_preimage M.toRelativeRankSubspaceSystem _ _ _

/-- Reinterprets an admissible subspace closed under the larger scalar action as a subspace over the larger ring. -/
private def subspaceOverScalarExtension {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (scalarExtensionSubspaceSystem M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
/-- Limits of subspaces stable under the larger scalar action remain stable under that action. -/
private theorem scalar_stable_of_subspace_limit {ι : Type} [Fintype ι] {A : ℕ → (scalarExtensionSubspaceSystem M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (restrictAdmissibleScalars M h (A n)) B + M.rel B (restrictAdmissibleScalars M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := scalarAsAdmissibleEndomorphism M h s
  refine (show B.endomorphismImage f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (SubspaceSystem.Sub.mem_endomorphism_image_iff.2 ⟨x, hx, rfl⟩)
  exact (RelativeRankSubspaceSystem.rel_triangle_bound M.toRelativeRankSubspaceSystem _ ((restrictAdmissibleScalars M h (A n)).endomorphismImage f) _).trans
    ((add_le_add (by
    rw [← RelativeRankSubspaceSystem.rel_sup_right_eq M.toRelativeRankSubspaceSystem, RelativeRankSubspaceSystem.rel_endomorphism_sup_eq_preimage M.toRelativeRankSubspaceSystem]
    exact RelativeRankSubspaceSystem.rel_le_rel_of_right_ge M.toRelativeRankSubspaceSystem _ ((SubspaceSystem.Sub.endomorphism_image_preimage_gc f).le_u_l _)) (RelativeRankSubspaceSystem.rel_le_rel_of_left_le M.toRelativeRankSubspaceSystem (fun y hy => by
    obtain ⟨z, hz, rfl⟩ := SubspaceSystem.Sub.mem_endomorphism_image_iff.1 hy
    exact (A n).1.smul_mem s hz) _)).trans_eq (add_comm _ _))

/-- The larger-ring subspace system inherits a finite complete relative rank through restriction of scalars. -/
theorem is_finite_complete_rel_rank_scalar :
    IsFiniteCompleteRelativeRank (RelativeRankSubspaceSystem.ofSubspaceFamily (scalarExtensionSubspaceSystem M h) (fun A B => M.rel (restrictAdmissibleScalars M h A) (restrictAdmissibleScalars M h B))
      (is_relative_rank_of_restrictScalars M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => restrictAdmissibleScalars M h (A n))
          hA hfin
        ⟨subspaceOverScalarExtension M h B (scalar_stable_of_subspace_limit M h (A := A) (by simp_all)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => restrictAdmissibleScalars M h (A n))
          hA hfin
        ⟨subspaceOverScalarExtension M h B (scalar_stable_of_subspace_limit M h (A := A) (by simp_all)),
          hB0, hBt⟩ }
  fin := M.fin

/-- Equips the scalar extension subspace system with the rank inherited by restricting scalars. -/
def scalarExtensionRankedSystem : RankedSubspaceSystem.{u} S := ofSubspaceFamily (RelativeRankSubspaceSystem.ofSubspaceFamily (scalarExtensionSubspaceSystem M h)
  (fun A B => M.rel (restrictAdmissibleScalars M h A) (restrictAdmissibleScalars M h B)) (is_relative_rank_of_restrictScalars M h)) (is_finite_complete_rel_rank_scalar M h)
end Over

/-- Identifies subspace lattices across a scalar map while preserving ranks and commuting with matrix image and preimage. -/
structure RankedScalarEquivalence (M : RankedSubspaceSystem.{u} R) (N : RankedSubspaceSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  rank_app_eq : ∀ ι [Fintype ι] A, subspaceRank (app ι A) = subspaceRank A
  app_map_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  app_pullback_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.pullbackTensorValuation t) = (app κ B).pullbackTensorValuation (t.map (algebraMap R S))
private theorem matrix_action_unit_scalar {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    generated_subspace_action W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext
  simp [generated_subspace_action_apply]

section Fractions
variable (M : RankedSubspaceSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
private theorem smul_eq_iff_denominator_smul_eq {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact hq.smul_left_cancel.symm
private theorem is_admissible_endomorphism_fraction : M.toSubspaceSystem.IsAdmissibleEndomorphism (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (generated_subspace_action M.W (Matrix.of fun _ i => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.matrix_preimage_mem _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, smul_eq_iff_denominator_smul_eq hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [generated_subspace_action_apply, neg_add_eq_zero]
  aesop
private theorem smul_mem_of_fraction {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by simp_all)
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [eq_of_le_of_rank_ge (by
    rintro _ ⟨z, hz, rfl⟩
    rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
    exact A.1.smul_mem q hz) (rank_matrix_map_of_trivial_kernel (eq_bot_iff.2 fun y (hy : generated_subspace_action M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply] at hy
      exact funext fun i => hinj _ (congrFun hy i)) A).ge]
       exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply] at hzx
  exact ((funext fun i => (smul_eq_iff_denominator_smul_eq hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
/-- A scalar action whose elements all admit fraction presentations yields a compatible ranked system over the larger ring. -/
private theorem exists_ranked_system_of_fractions (M : RankedSubspaceSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : RankedSubspaceSystem.{u} S, Nonempty (RankedScalarEquivalence M N) := by
  have hd := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; is_admissible_endomorphism_fraction M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; smul_mem_of_fraction M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (scalarExtensionRankedSystem M hd).Sub ι := fun ι _ =>
      { toFun := fun A => subspaceOverScalarExtension M hd A (hs A)
        invFun := restrictAdmissibleScalars M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨scalarExtensionRankedSystem M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (generated_subspace_action M.W t) ↔ ∃ z ∈ A.1, generated_subspace_action M.W (t.map (algebraMap R S)) z = y
    simp [matrix_action_algebraMap_eq]
  · show generated_subspace_action M.W t y ∈ B.1 ↔ generated_subspace_action M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [matrix_action_algebraMap_eq]
private theorem bijective_scalar_of_trivial_kernel {M : RankedSubspaceSystem.{u} R} {q : R}
    (h : SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((matrix_action_unit_scalar q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [eq_of_le_of_rank_ge le_top (rank_matrix_map_of_trivial_kernel h _).ge]
    simp
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [matrix_action_unit_scalar] using congrFun hy ()⟩

/-- A ranked system extends to a localization when all denominators act injectively. -/
private theorem exists_ranked_scalar_localization (M : RankedSubspaceSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : RankedSubspaceSystem.{u} S, Nonempty (RankedScalarEquivalence M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb :=
      (Module.End.isUnit_iff _).2 (bijective_scalar_of_trivial_kernel (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) ((g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine exists_ranked_system_of_fractions M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

/-- A surjective scalar map yields a compatible ranked quotient-scalar system when its kernel acts trivially. -/
private theorem exists_ranked_scalar_quotient (M : RankedSubspaceSystem.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubspaceSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : RankedSubspaceSystem.{u} S, Nonempty (RankedScalarEquivalence M N) := by
  have hScalarSignOrAnnihilation := fun w => by
    have hw : (fun _ => q • w) ∈ (SubspaceSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, matrix_action_unit_scalar q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have hKernelCondition : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    aesop
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, hKernelCondition⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfRightInverse_comp_apply]⟩
  refine exists_ranked_system_of_fractions M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

/-- A ranked integer system with injective nonzero integer scalars admits a compatible ranked rational system. -/
theorem exists_ranked_rat_system (M : RankedSubspaceSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubspaceSystem.Sub.pullbackTensorValuation (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : RankedSubspaceSystem.{u} ℚ, Nonempty (RankedScalarEquivalence M N) :=
  exists_ranked_scalar_localization M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

/-- A ranked integer system annihilated by an integer modulus has a compatible ranked system over the corresponding quotient ring. -/
theorem exists_ranked_zmod_system (M : RankedSubspaceSystem.{u} ℤ) (n : ℕ)
    (h : SubspaceSystem.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : RankedSubspaceSystem.{u} (ZMod n), Nonempty (RankedScalarEquivalence M N) :=
  exists_ranked_scalar_quotient M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simp_all)) h
end RankedSubspaceSystem
namespace MetricCone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y]
open CompleteCAT0Space

/-- Convolution by a common filtration preserves distance when pairing against it is additive on the original pair. -/
theorem dist_convolution_eq_of_pairing_add {z x y : X} (e : conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have hGeodesicComparison : dist z (geodesicInterpolate x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 : conePairing z (mid x y) = conePairing z (x ⊞₂ y) / 2 := by
      rw [mid_eq_half_smul_box, cone_pairing_smul_right]
      push_cast
      ring
    rw [e] at h1
    have h2 : radialNorm (mid x y) ^ 2 = (radialNorm x ^ 2 + radialNorm y ^ 2) / 2 - dist x y ^ 2 / 4 := by
      rw [mid_eq_half_smul_box, radial_norm_smul, mul_pow, radial_norm_sq_box, dist_sq_eq_norm_sq_sub_pairing]
      push_cast
      ring
    simp [conePairing] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := dist_sq_rays_of_cat0_equality (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ hGeodesicComparison
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (geodesicInterpolate z x (1 / 2)) (geodesicInterpolate z y (1 / 2)) ^ 2 = _
    linarith
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [dist_scale_cone_points, cat0_midpoint_comm x z, cat0_midpoint_comm y z, ((sq_eq_sq₀ dist_nonneg (by positivity)).1 hm)]
  push_cast
  ring

end MetricCone
section
open Set
namespace ValuedFiltration
open MetricCone
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem IsAdmissibleReindexing.of_truncation_eq_self {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : IsAdmissibleReindexing φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem is_admissible_reparam_smul (t : ℝ≥0) : IsAdmissibleReindexing fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp 
    linarith⟩

/-- Convolving by two reparametrizations whose sum is linear equals convolving by the corresponding scalar multiple. -/
private theorem convolution_complementary_reparams {φ ψ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (hψ : IsAdmissibleReindexing ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : ValuedFiltration L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  rw [cone_box_comm (z ⊞₂ _), cone_box_comm z, comp_box_comp_box_eq_comp_add _ _ hψ hφ (by rw [e]
                                                                                           exact is_admissible_reparam_smul K), filtration_smul_eq_comp_mul K (is_admissible_reparam_smul K),
    cone_box_comm]
  congr

theorem convolution_smul_same_add (x V : ValuedFiltration L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [filtration_smul_eq_comp_mul s (is_admissible_reparam_smul s), filtration_smul_eq_comp_mul t (is_admissible_reparam_smul t)]
  exact convolution_complementary_reparams _ _ (by ext
                                                   simp
                                                   ring) x V

/-- A scalar convolution contracts distance at least as much as a reparametrization with monotone complementary function. -/
theorem dist_convolution_le_reparam_dist {φ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : ValuedFiltration L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.polynomial_growth_bound
  have hψ : IsAdmissibleReindexing fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a]⟩
  have e := convolution_complementary_reparams (L := L) hφ hψ (K := K) (by aesop)
  rw [← e x, ← e y]
  simpa using antitone_dist_box_smul_common (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def prefixAggregate (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
/-- Approximates a finite staircase by replacing each jump with a clipped affine ramp. -/
def rampApproximation (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem monotone_single_staircase_step {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  bound

private theorem abs_sum_le_card_mul_of_bounded {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g _ => (h g).2

theorem abs_prefix_aggregate_le (a : ℝ) : |prefixAggregate s ρ a| ≤ s.card * ρ :=
  abs_sum_le_card_mul_of_bounded s ρ fun g => by aesop

theorem is_admissible_reparam_prefix : IsAdmissibleReindexing (prefixAggregate s ρ) := IsAdmissibleReindexing.of_truncation_eq_self (fun _ _ hab => Finset.sum_le_sum fun _ _ => monotone_single_staircase_step ρ hab) (abs_prefix_aggregate_le s ρ)

theorem prefix_staircase_jump_le {g a : ℝ} (hg : g ∈ s) (h : a < g) : prefixAggregate s ρ a + ρ ≤ prefixAggregate s ρ g := by
  unfold prefixAggregate
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp [not_le.2 h, le_refl, ite_true, ite_false]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => monotone_single_staircase_step ρ (g := g') h.le]

private theorem staircase_ramp_sub_le {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem abs_ramp_approximation_le (n : ℕ) (a : ℝ) : |rampApproximation s ρ n a| ≤ s.card * ρ :=
  abs_sum_le_card_mul_of_bounded s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem is_admissible_reparam_ramp (n : ℕ) : IsAdmissibleReindexing (rampApproximation s ρ n) :=
  IsAdmissibleReindexing.of_truncation_eq_self (fun a b hab => by unfold rampApproximation
                                                                  gcongr) (abs_ramp_approximation_le s ρ n)

theorem monotone_linear_sub_ramp (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - rampApproximation s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => staircase_ramp_sub_le ρ (g := g) n hab
  simp at this
  simp [rampApproximation]
  linarith

theorem tendsto_ramp_to_staircase (a : ℝ) : Tendsto (fun n => rampApproximation s ρ n a) atTop (𝓝 (prefixAggregate s ρ a)) := by
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ (by simp_all)).1 hn]
    simp_all

/-- Reparametrizing a filtration by the ramps converges to reparametrizing it by the staircase. -/
theorem tendsto_reparam_ramp_to_staircase (V : ValuedFiltration L) :
    Tendsto (fun n => comp _ (is_admissible_reparam_ramp s ρ n) V) atTop (𝓝 (comp _ (is_admissible_reparam_prefix s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (rampApproximation s ρ n a - prefixAggregate s ρ a) ^ 2 ∂V.slopeMeasure) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.slopeMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => .of_forall fun a => ?_)
      (.of_forall fun a => ?_)
    · exact (((is_admissible_reparam_ramp s ρ n).mono.measurable.sub (is_admissible_reparam_prefix s ρ).mono.measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (abs_ramp_approximation_le s ρ n a) (abs_prefix_aggregate_le s ρ a))) 2
    · simpa using ((tendsto_ramp_to_staircase s ρ a).sub_const (prefixAggregate s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← dist_comp_comp_sq_eq_integral _ _ (is_admissible_reparam_ramp s ρ n) (is_admissible_reparam_prefix s ρ) V, Real.sqrt_sq dist_nonneg]

/-- The infimum of distances under scaled convolution is bounded by the distance after convolution with the staircase reparametrization. -/
theorem iInf_convolution_dist_le_staircase (V x y : ValuedFiltration L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (is_admissible_reparam_prefix s ρ) V) (y ⊞₂ comp _ (is_admissible_reparam_prefix s ρ) V) := by
  have hc (z : ValuedFiltration L) := (continuous_cone_box.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendsto_reparam_ramp_to_staircase s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩
                         simp⟩ _).trans
    (dist_convolution_le_reparam_dist (is_admissible_reparam_ramp s ρ n) (monotone_linear_sub_ramp s ρ n) V x y)

theorem step_le_reparam_at_image {φ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (V : ValuedFiltration L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := le_iSup₂_of_le (f := fun b _ => V.step b) g
    (le_refl (φ g)) le_rfl

theorem reparam_step_le_of_lt_below {φ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (V : ValuedFiltration L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem step_comparable_reparam_step {φ : ℝ → ℝ} (hφ : IsAdmissibleReindexing φ) (V : ValuedFiltration L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((step_le_reparam_at_image hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (reparam_step_le_of_lt_below hφ V fun b hbg => hb b hbg.le)

/-- A sufficiently wide gap about a cut makes it comparable to every step of the convolution with a bounded-support filtration. -/
theorem comparable_step_of_support_gap {x Z : ValuedFiltration L} {A α β : ℝ} (hx : HasPrimeSupportInClosedInterval x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (scaledMidpointDistance : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := step_inf_le_box_step_add x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [filtration_box_step]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

/-- A jump at a selected staircase point makes the original cut comparable with every convolved step under the support bound. -/
theorem staircase_cut_comparable_convolution {x : ValuedFiltration L} {A : ℝ≥0} (hx : HasPrimeSupportInClosedInterval x A) (V : ValuedFiltration L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (is_admissible_reparam_prefix s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (is_admissible_reparam_prefix s (2 * A)) V).step t ≤ V.step g := by
  refine comparable_step_of_support_gap (α := prefixAggregate s (2 * A) g - 2 * A) hx
    (step_le_reparam_at_image (is_admissible_reparam_prefix s (2 * A)) V g)
    (fun a ha => reparam_step_le_of_lt_below (is_admissible_reparam_prefix s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := prefix_staircase_jump_le s (2 * A) hg hb
  push_cast at this
  linarith
end ValuedFiltration
end
private theorem inf_clamp_eq_clamp_inf_of_comparable {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace SubspaceSystem.Sub
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_one_coordinate_eq (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.mem_subspace_coordinate_power.1 h (), fun h => Sub.mem_subspace_coordinate_power.2 fun _ => h⟩

def unitPaddedProduct (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.indexedSubspaceProduct T).pullbackTensorValuation (reindexMatrix R fun p => (p.1, (), p.2))

private theorem unit_padded_product_eq_reindex_map (T : J → M.Sub ι) :
    unitPaddedProduct T = (Sub.indexedSubspaceProduct T).map (reindexMatrix R fun q => (q.1, q.2.2)) := by
  classical
  exact (Sub.subspace_map_eq_pullback_inverse (by rw [reindex_matrix_mul]
                                                  exact reindex_matrix_id) (by rw [reindex_matrix_mul]
                                                                               exact reindex_matrix_id)
    _).symm

theorem mem_unit_padded_product_iff {T : J → M.Sub ι} {x} : x ∈ (unitPaddedProduct T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [unitPaddedProduct, Sub.mem_pullback_reindex_matrix, Sub.mem_indexed_subspace_product]
  rfl

theorem unit_padded_product_inf (S T : J → M.Sub ι) : unitPaddedProduct S ⊓ unitPaddedProduct T = unitPaddedProduct fun j => S j ⊓ T j := by
  ext x
  simp [Sub.coe_subspace_inf, mem_unit_padded_product_iff, forall_and]


theorem unit_padded_product_sup (S T : J → M.Sub ι) : unitPaddedProduct S ⊔ unitPaddedProduct T = unitPaddedProduct fun j => S j ⊔ T j := by
  rw [unit_padded_product_eq_reindex_map, unit_padded_product_eq_reindex_map, unit_padded_product_eq_reindex_map, ← Sub.subspace_map_sup, Sub.indexed_subspace_product_sup]

theorem replicate_product_eq_unit_padded_pow (U : J → M.Sub Unit) : (Sub.indexedSubspaceProduct U).replicateSubspace ι = unitPaddedProduct fun j => (U j).pow ι := by
  ext x
  simp [Sub.mem_replicate_subspace_iff, Sub.mem_indexed_subspace_product, mem_unit_padded_product_iff, Sub.mem_subspace_coordinate_power]
  aesop

theorem _root_.Shukta.SubspaceSystem.Hom.hom_app_unit_padded_product {N : SubspaceSystem.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (unitPaddedProduct T) = unitPaddedProduct fun j => φ.app ι (T j) := by
  rw [unit_padded_product_eq_reindex_map, unit_padded_product_eq_reindex_map, φ.app_map_eq, φ.subspace_hom_app_indexed_product]
end SubspaceSystem.Sub

namespace CompleteRelativeRankSystem
variable {R : Type} [CommRing R] {M : CompleteRelativeRankSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubspaceSystem.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem mem_lift_ranked_subquotient_pow_iff (U : (M.subquotientSystem A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.subquotientSystem A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, SubspaceSystem.Sub.mem_subspace_coordinate_power.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), SubspaceSystem.Sub.mem_subspace_coordinate_power.2 fun i => (H i).2⟩⟩
end CompleteRelativeRankSystem

namespace RankedSubspaceSystem.FiniteSubspaceChain
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} (C : M.FiniteSubspaceChain) {ι : Type} [Fintype ι]
open SubspaceSystem.Sub MetricCone CompleteRelativeRankSystem

def strictThresholdStep (S : C.gradedTarget.Sub ι) : M.Sub (ι × Unit × Fin C.n) := lift S
theorem injective_lifted_subspace : Function.Injective (C.strictThresholdStep (ι := ι)) := injective_ranked_lift
theorem lifted_subspace_inf (S T : C.gradedTarget.Sub ι) : C.strictThresholdStep (S ⊓ T) = C.strictThresholdStep S ⊓ C.strictThresholdStep T := ranked_lift_inf S T
theorem lifted_subspace_sup (S T : C.gradedTarget.Sub ι) : C.strictThresholdStep (S ⊔ T) = C.strictThresholdStep S ⊔ C.strictThresholdStep T := ranked_lift_sup S T

theorem lift_associated_graded_eq_clamped_product (S : M.Sub ι) :
    C.strictThresholdStep (C.associatedGradedSubspace ι S) = unitPaddedProduct fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.mem_lift_graded_subspace_iff S x).trans mem_unit_padded_product_iff.symm

theorem chain_succ_pow_le_castSucc_pow (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  subspace_coordinate_power_mono (C.successor_step_le_bound j)

/-- A graded map preserves a meet when the second subspace is comparable with each replicated chain term. -/
theorem graded_inf_of_comparable_chain {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.associatedGradedSubspace ι (S ⊓ T) = C.associatedGradedSubspace ι S ⊓ C.associatedGradedSubspace ι T := by
  apply C.injective_lifted_subspace
  rw [lifted_subspace_inf, lift_associated_graded_eq_clamped_product, lift_associated_graded_eq_clamped_product, lift_associated_graded_eq_clamped_product, unit_padded_product_inf]
  congr 1
  funext j
  exact inf_clamp_eq_clamp_inf_of_comparable (C.chain_succ_pow_le_castSucc_pow j) (h j.castSucc) (h j.succ)

/-- Associated graded transport preserves the pairing with a filtration whose steps are comparable with every chain term. -/
theorem graded_pairing_eq_of_comparable (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.associatedGradedFiltration x) (C.associatedGradedFiltration y) = conePairing x y := by
  rw [ValuedFiltration.cone_pairing_eq_joint_moment, ValuedFiltration.cone_pairing_eq_joint_moment]
  congr 1
  refine (ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b => ?_).symm
  rw [ValuedFiltration.joint_slope_real_Ici_prod_Ici]
  show val (C.associatedGradedSubspace Unit (x.step a) ⊓ C.associatedGradedSubspace Unit (y.step b)) = _
  rw [← C.graded_inf_of_comparable_chain fun j => by rw [pow_one_coordinate_eq]
                                                     simp_all]
  exact (C.exists_rank_preserving_graded_map Unit).choose_spec.1 _

open Classical in
/-- Selects the upper endpoint of a chain layer when the predicate holds and the lower endpoint otherwise. -/
def chooseChainEndpoint (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem selected_endpoint_eq_upper {p} {j : Fin C.n} (h : p j) : C.chooseChainEndpoint p j = C.c j.castSucc := by
  grind [chooseChainEndpoint]

/-- Forms a subspace of the graded system by retaining the layers selected by a predicate. -/
def selectedGradedLayers (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.gradedTarget.Sub ι :=
  CompleteRelativeRankSystem.transportData C.chain_lower_product_le_upper (relative_rank_ne_top _ _) (unitPaddedProduct fun j => (C.chooseChainEndpoint p j).pow ι)


theorem lift_selected_graded_layers (p : Fin C.n → Prop) :
    C.strictThresholdStep (C.selectedGradedLayers ι p) = unitPaddedProduct fun j => (C.chooseChainEndpoint p j).pow ι := by
  rw [strictThresholdStep, selectedGradedLayers, ranked_lift_project_eq_clamp, replicate_product_eq_unit_padded_pow, replicate_product_eq_unit_padded_pow, unit_padded_product_inf, unit_padded_product_sup]
  congr 1
  funext j
  unfold chooseChainEndpoint
  split_ifs <;> simp [C.chain_succ_pow_le_castSucc_pow j]

theorem selected_graded_layers_pow (p : Fin C.n → Prop) : (C.selectedGradedLayers Unit p).pow ι = C.selectedGradedLayers ι p := by
  apply C.injective_lifted_subspace
  ext x
  rw [C.lift_selected_graded_layers, mem_unit_padded_product_iff]
  refine (mem_lift_ranked_subquotient_pow_iff _ x).trans ?_
  simp [show lift (C.selectedGradedLayers Unit p) = _ from C.lift_selected_graded_layers p, mem_unit_padded_product_iff, mem_subspace_coordinate_power]
  aesop

theorem selected_graded_layers_sup (p q : Fin C.n → Prop) :
    C.selectedGradedLayers ι p ⊔ C.selectedGradedLayers ι q = C.selectedGradedLayers ι fun j => p j ∨ q j := by
  apply C.injective_lifted_subspace
  rw [lifted_subspace_sup, lift_selected_graded_layers, lift_selected_graded_layers, lift_selected_graded_layers, unit_padded_product_sup]
  congr 1
  funext j
  rw [← subspace_coordinate_power_sup]
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [chooseChainEndpoint, hp, hq, C.successor_step_le_bound j]

theorem selected_graded_layers_inf (p q : Fin C.n → Prop) :
    C.selectedGradedLayers ι p ⊓ C.selectedGradedLayers ι q = C.selectedGradedLayers ι fun j => p j ∧ q j := by
  apply C.injective_lifted_subspace
  rw [lifted_subspace_inf, lift_selected_graded_layers, lift_selected_graded_layers, lift_selected_graded_layers, unit_padded_product_inf]
  congr 1
  funext j
  rw [← subspace_coordinate_power_inf]
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [chooseChainEndpoint, hp, hq, C.successor_step_le_bound j]

theorem selected_graded_layers_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.selectedGradedLayers ι p = ⊤ := by
  apply C.injective_lifted_subspace
  rw [lift_selected_graded_layers]
  exact Eq.trans (by simp [chooseChainEndpoint, h]) (ranked_lift_top.trans (replicate_product_eq_unit_padded_pow _)).symm
theorem selected_graded_layers_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.selectedGradedLayers ι p = ⊥ := by
  apply C.injective_lifted_subspace
  rw [lift_selected_graded_layers]
  exact Eq.trans (by simp [chooseChainEndpoint, h]) (ranked_lift_bot.trans (replicate_product_eq_unit_padded_pow _)).symm

theorem iSup_selected_singleton_layers (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.selectedGradedLayers ι (· = j) = C.selectedGradedLayers ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.selected_graded_layers_eq_bot fun j h => by simp_all]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, selected_graded_layers_sup, bot_sup_eq] <;>
      congr 1 <;> ext j <;> aesop

/-- A graded subspace is the join of its intersections with two selections of layers that together cover the chain. -/
theorem graded_subspace_split_of_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.associatedGradedSubspace ι S = C.associatedGradedSubspace ι S ⊓ C.selectedGradedLayers ι p ⊔ C.associatedGradedSubspace ι S ⊓ C.selectedGradedLayers ι q := by
  apply C.injective_lifted_subspace
  rw [lifted_subspace_sup, lifted_subspace_inf, lifted_subspace_inf, lift_associated_graded_eq_clamped_product, lift_selected_graded_layers, lift_selected_graded_layers, unit_padded_product_inf, unit_padded_product_inf,
    unit_padded_product_sup]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.selected_endpoint_eq_upper h, C.chain_succ_pow_le_castSucc_pow j]

/-- Builds a filtration of the associated graded system by assigning a real weight to each layer. -/
def gradedWeightFiltration (v : Fin C.n → ℝ) : C.gradedTarget.F := ValuedFiltration.ofWeightedSteps Finset.univ (fun j => C.selectedGradedLayers Unit (· = j)) v (by
  simpa using (C.iSup_selected_singleton_layers (ι := Unit) Finset.univ fun _ => True).trans
    (C.selected_graded_layers_eq_top fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem graded_weight_filtration_step (v : Fin C.n → ℝ) (a : ℝ) :
    (C.gradedWeightFiltration v).step a = C.selectedGradedLayers Unit fun j => a ≤ v j := by
  rw [gradedWeightFiltration, ValuedFiltration.step_of_weighted_steps, iSup_selected_singleton_layers]
  simp

theorem isCompl_graded_weight_cutoffs {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.selectedGradedLayers ι fun j => a ≤ v j) (C.selectedGradedLayers ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := by grind
  refine IsCompl.of_eq ?_ ?_
  · rw [selected_graded_layers_inf]
    exact C.selected_graded_layers_eq_bot fun j h => (e j).1 h.2 h.1
  · rw [selected_graded_layers_sup]
    exact C.selected_graded_layers_eq_top fun j => (em _).imp id fun h => (e j).2 h

theorem opposite_graded_weight_neg (v : Fin C.n → ℝ) : ValuedFiltration.IsOppositeFiltration (C.gradedWeightFiltration v) (C.gradedWeightFiltration fun j => -v j) :=
  ValuedFiltration.is_opposite_of_isCompl_on_dense ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [graded_weight_filtration_step, graded_weight_filtration_step]
    exact C.isCompl_graded_weight_cutoffs ha

/-- Every graded image is compatible with the replicated weight filtration and its opposite. -/
theorem replicated_graded_weights_compatible (v : Fin C.n → ℝ) (S : M.Sub ι) :
    ValuedFiltration.IsSplitElement (replicateFiltration ι (C.gradedWeightFiltration v)) (replicateFiltration ι (C.gradedWeightFiltration fun j => -v j)) (C.associatedGradedSubspace ι S) := by
  rw [ValuedFiltration.IsOppositeFiltration.is_split_element_iff_step_decomposition (EndomorphismRankCalculus.opposite_replicate_filtration (C.opposite_graded_weight_neg v))]
  intro a _
  simp only [replicate_filtration_step, graded_weight_filtration_step, selected_graded_layers_pow]
  exact C.graded_subspace_split_of_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem graded_weight_compatible_image (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    ValuedFiltration.IsSplitElement (C.gradedWeightFiltration v) (C.gradedWeightFiltration fun j => -v j) (C.associatedGradedSubspace Unit S) := by
  rw [ValuedFiltration.IsOppositeFiltration.is_split_element_iff_step_decomposition (C.opposite_graded_weight_neg v)]
  intro a _
  rw [graded_weight_filtration_step, graded_weight_filtration_step]
  exact C.graded_subspace_split_of_cover S fun j => (le_total a (v j)).imp id neg_le_neg

/-- Layerwise cutoff bounds identify the graded image of a filtration with the filtration of the specified layer weights. -/
theorem graded_filtration_eq_of_layer_cutoffs {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.associatedGradedFiltration V = C.gradedWeightFiltration v := by
  refine ValuedFiltration.ext (funext fun a => ?_)
  rw [graded_weight_filtration_step]
  show C.associatedGradedSubspace Unit (V.step a) = _
  apply C.injective_lifted_subspace
  rw [lift_associated_graded_eq_clamped_product, lift_selected_graded_layers]
  congr 1
  funext j
  simp [pow_one_coordinate_eq]
  by_cases hj : a ≤ v j
  · simp [chooseChainEndpoint, hj, (h₁ j).trans (V.anti hj), C.successor_step_le_bound j]
  · simpa [chooseChainEndpoint, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

/-- An induced group action fixing all chain terms fixes every filtration built from weights on the graded layers. -/
theorem graded_weight_filtration_fixed {G : Type} [Group G] {a : SubspaceSystemAction G M} {b : SubspaceSystemAction G C.gradedTarget}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteRelativeRankSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteRelativeRankSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.actOnFiltration2 g (C.gradedWeightFiltration v) = C.gradedWeightFiltration v := by
  refine ValuedFiltration.ext (funext fun c => ?_)
  rw [SubspaceSystemAction.filtration_action_step2, graded_weight_filtration_step]
  apply C.injective_lifted_subspace
  rw [lift_selected_graded_layers, strictThresholdStep, hb, show lift (C.selectedGradedLayers Unit _) = _ from C.lift_selected_graded_layers _, SubspaceSystem.Hom.hom_app_unit_padded_product]
  congr 1
  funext j
  rw [SubspaceSystem.Hom.subspace_hom_app_pow]
  unfold chooseChainEndpoint
  aesop
end RankedSubspaceSystem.FiniteSubspaceChain
namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R}
open MetricCone ValuedFiltration

namespace FiniteSubspaceChain
variable (C : M.FiniteSubspaceChain) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem graded_pairing_eq_of_chain_steps (x : M.F) : conePairing (C.associatedGradedFiltration x) (C.associatedGradedFiltration V) = conePairing x V := by
  refine C.graded_pairing_eq_of_comparable x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

/-- For a filtration with bounded support, its asymptotic convolution distance is bounded by the distance of the two graded images. -/
private theorem iInf_convolution_dist_le_graded_bdd {x : M.F} {A : ℝ≥0} (hx : HasPrimeSupportInClosedInterval x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.associatedGradedFiltration x) (C.associatedGradedFiltration y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := comp _ (is_admissible_reparam_prefix s (2 * A)) V
  have hConvolutionClosed (z : M.F) : C.associatedGradedFiltration (z ⊞₂ W) = C.associatedGradedFiltration z ⊞₂ C.associatedGradedFiltration W := by
    simpa [induced_morphism_filtration_eq] using
      C.inducedRankedMorphism.filtration_action_convolution (x := z) (y := W) (by simpa [induced_morphism_filtration_eq] using C.graded_pairing_eq_of_comparable z (fun j a => by
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, step_comparable_reparam_step _ V (g j) a]))
  have hn (z : M.F) : radialNorm (C.associatedGradedFiltration z) = radialNorm z := by simpa [induced_morphism_filtration_eq] using C.inducedRankedMorphism.morphism_filtration_norm z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.associatedGradedFiltration (x ⊞₂ W)) (C.associatedGradedFiltration (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, hn, hn, cone_pairing_comm (C.associatedGradedFiltration _),
      C.graded_pairing_eq_of_comparable _ (fun j a => by
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, staircase_cut_comparable_convolution s hx V (by aesop) a]), cone_pairing_comm]
  refine (iInf_convolution_dist_le_staircase s (2 * A) V x y).trans ?_
  rw [hdist, hConvolutionClosed, hConvolutionClosed]
  simpa using dist_box_le_sum_dist (C.associatedGradedFiltration x) (C.associatedGradedFiltration W) (C.associatedGradedFiltration y) (C.associatedGradedFiltration W)

/-- For a chain built from steps of the direction filtration, the infimum of convolution distances is bounded by the graded distance. -/
theorem iInf_convolution_dist_le_graded (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.associatedGradedFiltration x) (C.associatedGradedFiltration y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := exists_bounded_finite_range_near x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := dist_box_le_sum_dist x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩
                                                 simp⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.iInf_convolution_dist_le_graded_bdd hC hz y, dist_triangle (C.associatedGradedFiltration z) (C.associatedGradedFiltration x) (C.associatedGradedFiltration y),
    dist_comm x z, (by simpa [induced_morphism_filtration_eq] using C.inducedRankedMorphism.lipschitz_filtration_morphism.dist_le_mul z x :
      dist (C.associatedGradedFiltration z) (C.associatedGradedFiltration x) ≤ dist z x)]
end FiniteSubspaceChain

/-- A filtration with finitely many steps is represented exactly by layer weights on the associated graded of a finite chain of its steps. -/
theorem exists_exact_graded_weight_filtration {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.FiniteSubspaceChain) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.associatedGradedFiltration W = C.gradedWeightFiltration v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := exists_strictMono_step_thresholds hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have truncated_lower_raw_le_budget : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun i _ => W.step (β i)) i h
  have hChainLeEarlierStep : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.FiniteSubspaceChain :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ truncated_lower_raw_le_budget 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by grind) }
  refine ⟨C, β, fun k => ?_, C.graded_filtration_eq_of_layer_cutoffs (fun j => hChainLeEarlierStep _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (hChainLeEarlierStep _ _ le_rfl) ?_⟩
      grind
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => truncated_lower_raw_le_budget _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

/-- For any positive error, a finite chain of filtration steps yields a graded image approximated by a layer-weight filtration within that error. -/
theorem exists_graded_weight_approximation (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.FiniteSubspaceChain) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.associatedGradedFiltration V) (C.gradedWeightFiltration v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := exists_finite_range_filtration_near V hε
  obtain ⟨C, v, hC, hgr⟩ := exists_exact_graded_weight_filtration hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [FiniteSubspaceChain.induced_morphism_filtration_eq] using (C.inducedRankedMorphism.lipschitz_filtration_morphism.dist_le_mul V W).trans_lt (by simp_all)
end RankedSubspaceSystem
section
open MetricCone ValuedFiltration

theorem ValuedFiltration.IsOppositeFiltration.opposite_truncation_dist_eq {L : Type*} [NormalizedCompleteValuedLattice L] {x x' : ValuedFiltration L} (h : IsOppositeFiltration x x') (A : ℝ≥0) :
    dist x' (x'.truncateRange A) = dist x (x.truncateRange A) := by
  have e : ∀ z : ValuedFiltration L, dist z (z.truncateRange A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.slopeMeasure) := fun z => by
    rw [← dist_truncate_sq_eq_tail_integral, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.slopeMeasure, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, NormalizedCompleteValuedLattice (L i)] {N : Type u} [NormalizedCompleteValuedLattice N]
  {x x' : ∀ i, ValuedFiltration (L i)}

theorem ValuedFiltration.IsUltrafilterTight.opposite_pairs (hx : IsUltrafilterTight 𝒰 x) (h : ∀ i, IsOppositeFiltration (x i) (x' i)) : IsUltrafilterTight 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).opposite_truncation_dist_eq]

theorem ValuedFiltration.IsUltrafilterTight.ultrafilter_bounded_of_vanishing_dist (hx : IsUltrafilterTight 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : IsUltrafilterTight 𝒰 x' :=
  IsUltrafilterTight.of_approximation_by_tight_families fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace NormalizedCompleteValuedLattice.LatticeUltralimit
variable (U : NormalizedCompleteValuedLattice.LatticeUltralimit 𝒰 L N)

theorem ultraproduct_filtration_eq_of_dist_zero (hx : IsUltrafilterTight 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.filtrationUltralimit x = U.filtrationUltralimit x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.ultralimit_map_compatibility hx (hx.ultrafilter_bounded_of_vanishing_dist h)) h)

theorem opposite_ultraproduct_filtrations (hx : IsUltrafilterTight 𝒰 x) (h : ∀ i, IsOppositeFiltration (x i) (x' i)) :
    IsOppositeFiltration (U.filtrationUltralimit x) (U.filtrationUltralimit x') := by
  have e := (U.filtration_ultralimit_box hx (hx.opposite_pairs h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (const 0 : ValuedFiltration (L i)) from
    funext fun i => (h i).trans ultralimit_cone_smul_compat, (U.filtration_ultralimit_const 0).2, ← ultralimit_cone_smul_compat] at e
  exact e.symm

theorem opposite_ultraproduct_of_eventually (hx : IsUltrafilterTight 𝒰 x)
    (hx' : IsUltrafilterTight 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), IsOppositeFiltration (x i) (x' i)) :
    IsOppositeFiltration (U.filtrationUltralimit x) (U.filtrationUltralimit x') := by
  classical
  let y := fun i => if IsOppositeFiltration (x i) (x' i) then x i else 0
  let y' := fun i => if IsOppositeFiltration (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by aesop)
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by aesop)
  rw [U.ultraproduct_filtration_eq_of_dist_zero hx t, U.ultraproduct_filtration_eq_of_dist_zero hx' t']
  refine U.opposite_ultraproduct_filtrations (hx.ultrafilter_bounded_of_vanishing_dist t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, MetricCone.box_zero_right 0]

theorem compatible_ultraproduct_subspace (hx : IsUltrafilterTight 𝒰 x) (hx' : IsUltrafilterTight 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, IsSplitElement (x i) (x' i) (S i)) :
    IsSplitElement (U.filtrationUltralimit x) (U.filtrationUltralimit x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.filtration_ultralimit_unit_step S
  have t := (U.ultralimit_extensionality hS hx).add (U.ultralimit_extensionality hS hx')
  simp_all [IsSplitElement]
end NormalizedCompleteValuedLattice.LatticeUltralimit
end Lattice

namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem replicate_filtration_truncation {M : RankedSubspaceSystem.{u} R} (x : M.F) (A : ℝ≥0) :
    (replicateFiltration ι x).truncateRange A = replicateFiltration ι (x.truncateRange A) :=
  eq_of_step_eq_on_dense dense_univ fun a _ => by
    simp [step_truncate_range]
    aesop

theorem subspace_pow_iInf {M : RankedSubspaceSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp [SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks, matrix_comap_iInf, Finset.inf_eq_iInf, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → RankedSubspaceSystem.{u} R} {N : RankedSubspaceSystem.{u} R} {x : ∀ i, (P i).F}

theorem ultrafilter_bounded_replicate_filtration (hx : IsUltrafilterTight 𝒰 x) : IsUltrafilterTight 𝒰 fun i => replicateFiltration ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [replicate_filtration_truncation]
  refine (dist_map_valuation_controlled_le _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncateRange A)]

theorem LatticeUltralimit.replicate_ultraproduct_filtration (U : LatticeUltralimit 𝒰 P N) (hx : IsUltrafilterTight 𝒰 x) :
    replicateFiltration ι (U.filtrationUltralimit x) = (U.subspaceLatticeUltraproduct ι).filtrationUltralimit fun i => replicateFiltration ι (x i) :=
  eq_of_step_eq_on_dense dense_univ fun a _ => by
    simp [replicate_filtration_step, (U.subspaceLatticeUltraproduct Unit).filtration_ultralimit_step_eq hx, (U.subspaceLatticeUltraproduct ι).filtration_ultralimit_step_eq (ultrafilter_bounded_replicate_filtration hx), subspace_pow_iInf, LatticeUltralimit.subspace_lattice_ultraproduct_cls, ← U.ultraproduct_class_pow]
end Pow

/-- The distance between two filtrations convolved with a common scaled direction converges to its infimum over all nonnegative scales. -/
theorem tendsto_convolution_dist_iInf {M : RankedSubspaceSystem.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) :=
  (tendsto_atTop_ciInf (antitone_dist_box_smul_common V x y) ⟨0, by rintro _ ⟨t, rfl⟩
                                                                    simp⟩
    ).congr fun r => by rw [cone_box_comm x, cone_box_comm y]

theorem RankPreservingSubspaceMorphism.is_asymptotic_model_of {M N : RankedSubspaceSystem.{u} R} {d : RankPreservingSubspaceMorphism M N} {V : M.F} {V' : N.F}
    (opposite_pairs : IsOppositeFiltration (d.actOnFiltration2 V) V') (pairwise_split : ∀ x, IsSplitAlongFiltration (d.actOnFiltration2 V) V' (d.actOnFiltration2 x))
    (cone_pairing_eq_joint_moment : ∀ x, conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 V) = conePairing x V)
    (h : ∀ x y, ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (d.actOnFiltration2 x) (d.actOnFiltration2 y)) : IsAsymptoticFiltrationModel d V V' := by
  refine ⟨opposite_pairs, pairwise_split, cone_pairing_eq_joint_moment, fun x y => ?_⟩
  convert tendsto_convolution_dist_iInf V x y using 2
  refine le_antisymm (le_ciInf fun t => ?_) (h x y)
  have hb : ∀ z, d.actOnFiltration2 (z ⊞₂ t • V) = d.actOnFiltration2 z ⊞₂ t • d.actOnFiltration2 V := fun z => by
    rw [← d.filtration_morphism_smul]
    exact d.filtration_action_convolution (by rw [d.filtration_morphism_smul, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_eq_joint_moment])
  rw [← (opposite_pairs.smul t).dist_box_le_sum_dist (opposite_pairs.is_split_along_scale_pair (pairwise_split x) t) (opposite_pairs.is_split_along_scale_pair (pairwise_split y) t), ← hb,
    ← hb]
  simpa using d.lipschitz_filtration_morphism.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

private theorem ultrafilter_bounded_graded_filtrations {I : Type} {𝒰 : Ultrafilter I} {M : RankedSubspaceSystem.{u} R} (C : I → M.FiniteSubspaceChain)
    (x : M.F) : IsUltrafilterTight 𝒰 fun i => (C i).associatedGradedFiltration x :=
  IsUltrafilterTight.tight_of_eventually_fixed_slope_measure (μ := x.slopeMeasure) (.of_forall fun i => by
    rw [← FiniteSubspaceChain.induced_morphism_filtration_eq]
    exact RankPreservingSubspaceMorphism.morphism_filtration_slope_measure _ x)

section Limit
variable {M N : RankedSubspaceSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.FiniteSubspaceChain}
  (U : LatticeUltralimit 𝒰 (fun i => (C i).gradedTarget) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (tendsto_of_approximation : Tendsto (fun i => dist ((C i).associatedGradedFiltration V) ((C i).gradedWeightFiltration (v i))) 𝒰 (𝓝 0))
include tendsto_of_approximation

theorem ultrafilter_bounded_graded_weights : IsUltrafilterTight 𝒰 fun i => (C i).gradedWeightFiltration (v i) :=
  (ultrafilter_bounded_graded_filtrations C V).ultrafilter_bounded_of_vanishing_dist tendsto_of_approximation

theorem ultrafilter_bounded_neg_graded_weights : IsUltrafilterTight 𝒰 fun i => (C i).gradedWeightFiltration fun j => -v i j :=
  (ultrafilter_bounded_graded_weights tendsto_of_approximation).opposite_pairs fun i => (C i).opposite_graded_weight_neg (v i)

theorem LatticeUltralimit.ultraproduct_direction_eq_weight_limit :
    (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).actOnFiltration2 V = U.filtrationUltralimit fun i => (C i).gradedWeightFiltration (v i) := by
  simpa only [U.induced_morphism_filtration_eq, FiniteSubspaceChain.induced_morphism_filtration_eq] using
    (U.subspaceLatticeUltraproduct Unit).ultraproduct_filtration_eq_of_dist_zero (ultrafilter_bounded_graded_filtrations C V) tendsto_of_approximation

/-- The induced graded image is compatible with the replicated pair of direction filtrations in the ultraproduct. -/
theorem LatticeUltralimit.ultraproduct_graded_image_compatible (S : M.Sub ι) :
    IsSplitElement (replicateFiltration ι ((U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).actOnFiltration2 V))
      (replicateFiltration ι (U.filtrationUltralimit fun i => (C i).gradedWeightFiltration fun j => -v i j))
      ((U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).gradedTarget ι S) := by
  have h1 := ultrafilter_bounded_graded_weights tendsto_of_approximation
  have h2 := ultrafilter_bounded_neg_graded_weights tendsto_of_approximation
  rw [U.ultraproduct_direction_eq_weight_limit tendsto_of_approximation, U.replicate_ultraproduct_filtration h1, U.replicate_ultraproduct_filtration h2, U.ultraproduct_morphism_subspace_app]
  exact (U.subspaceLatticeUltraproduct ι).compatible_ultraproduct_subspace (ultrafilter_bounded_replicate_filtration h1) (ultrafilter_bounded_replicate_filtration h2) fun i =>
    (C i).replicated_graded_weights_compatible (v i) S

/-- An ultraproduct of chain gradings approximating the direction filtration by weights gives an asymptotic filtration model. -/
theorem LatticeUltralimit.is_asymptotic_model_of_graded_limit (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    IsAsymptoticFiltrationModel (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism) V (U.filtrationUltralimit fun i => (C i).gradedWeightFiltration fun j => -v i j) := by
  have h1 := ultrafilter_bounded_graded_weights tendsto_of_approximation
  refine RankPreservingSubspaceMorphism.is_asymptotic_model_of ?_ (fun x a => ?_) (fun x => ?_) fun x y => ?_
  · rw [U.ultraproduct_direction_eq_weight_limit tendsto_of_approximation]
    exact (U.subspaceLatticeUltraproduct Unit).opposite_ultraproduct_filtrations h1 fun i => (C i).opposite_graded_weight_neg (v i)
  · rw [U.ultraproduct_direction_eq_weight_limit tendsto_of_approximation, RankPreservingSubspaceMorphism.filtration_action_step2, U.ultraproduct_morphism_subspace_app]
    exact (U.subspaceLatticeUltraproduct Unit).compatible_ultraproduct_subspace h1 (ultrafilter_bounded_neg_graded_weights tendsto_of_approximation) fun i => (C i).graded_weight_compatible_image (v i) (x.step a)
  · simp [U.induced_morphism_filtration_eq]
    exact tendsto_nhds_unique ((U.subspaceLatticeUltraproduct Unit).ultralimit_extensionality (ultrafilter_bounded_graded_filtrations C x) (ultrafilter_bounded_graded_filtrations C V))
      (tendsto_const_nhds.congr fun i => ((C i).graded_pairing_eq_of_chain_steps (hC i) x).symm)
  simp [U.induced_morphism_filtration_eq]
  exact ge_of_tendsto ((U.subspaceLatticeUltraproduct Unit).ultralimit_map_compatibility (ultrafilter_bounded_graded_filtrations C x) (ultrafilter_bounded_graded_filtrations C y))
    (.of_forall fun i => (C i).iInf_convolution_dist_le_graded (hC i) x y)
end Limit

end RankedSubspaceSystem
end
namespace RankedSubspaceSystem
variable {R : Type} [CommRing R]
open MetricCone

/-- Additivity of the pairing with the direction implies that convolution by each nonnegative multiple of that direction preserves the distance. -/
theorem dist_scaled_convolution_of_pairing_add {M : RankedSubspaceSystem.{u} R} {V x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_convolution_eq_of_pairing_add (by simp [cone_pairing_smul_left, e, mul_add])

/-- An invariant direction admits a model built from finite chain gradings with compatible replicated images and a fixed opposite filtration. -/
theorem exists_chain_ultraproduct_model (M : RankedSubspaceSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : SubspaceSystemAction G M)
    (hV : ∀ g, a.actOnFiltration2 g V = V) : ∃ (C : ℕ → M.FiniteSubspaceChain) (𝒰 : Ultrafilter ℕ) (N : RankedSubspaceSystem.{u} R)
      (U : LatticeUltralimit 𝒰 (fun i => (C i).gradedTarget) N) (V' : N.F) (b : SubspaceSystemAction G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      IsAsymptoticFiltrationModel (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism) V V' ∧ (U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).IsEquivariantSubspaceMap a b ∧
      (∀ g, b.actOnFiltration2 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        ValuedFiltration.IsSplitElement (replicateFiltration ι ((U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).actOnFiltration2 V)) (replicateFiltration ι V')
        ((U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism).gradedTarget ι S) := by
  choose C v hC hLocalPairingEstimate using fun n : ℕ =>
    exists_graded_weight_approximation V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 := hyperfilter ℕ
  have hle := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := ultralimit_order_map_compat 𝒰 (fun i => (C i).gradedTarget) M.totalValuation fun i => (C i).inducedRankedMorphism.totalValuation.le
  have tendsto_of_approximation :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hLocalPairingEstimate n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have hChainStepsFixed : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z => z.step t) (hV g)]
  choose valuationTableBits hbe hbl using fun i => (C i).exists_equivariant_group_action a (hChainStepsFixed i)
  obtain ⟨B, hB⟩ := U.exists_fixed_group_ultraproduct_action valuationTableBits
  refine ⟨C, 𝒰, N, U, U.filtrationUltralimit fun i => (C i).gradedWeightFiltration fun j => -v i j, B, hC, hle,
    U.is_asymptotic_model_of_graded_limit tendsto_of_approximation hC, U.ultraproduct_morphism_equivariant _ hbe hB, fun g => ?_, fun ι _ S => U.ultraproduct_graded_image_compatible tendsto_of_approximation S⟩
  rw [U.action_ultraproduct_filtration (fun i => (valuationTableBits i).group_hom_is_rank_preserving g) (fun S => hB g Unit S) (ultrafilter_bounded_neg_graded_weights tendsto_of_approximation)]
  exact congrArg U.filtrationUltralimit (funext fun i => (C i).graded_weight_filtration_fixed (hChainStepsFixed i) (hbl i) g _)

theorem LatticeUltralimit.opposite_ultraproduct_morphism_eventually {M N : RankedSubspaceSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → RankedSubspaceSystem.{u} R}
    (U : LatticeUltralimit 𝒰 P N) (d : ∀ i, RankPreservingSubspaceMorphism M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), ValuedFiltration.IsOppositeFiltration ((d i).actOnFiltration2 n) ((d i).actOnFiltration2 n')) :
    ValuedFiltration.IsOppositeFiltration ((U.inducedRankedMorphism d).actOnFiltration2 n) ((U.inducedRankedMorphism d).actOnFiltration2 n') := by
  rw [U.induced_morphism_filtration_eq, U.induced_morphism_filtration_eq]
  exact (U.subspaceLatticeUltraproduct Unit).opposite_ultraproduct_of_eventually (LatticeUltralimit.ultrafilter_bounded_morphism_filtration (𝒰 := 𝒰) d n)
    (LatticeUltralimit.ultrafilter_bounded_morphism_filtration (𝒰 := 𝒰) d n') h

/-- A group-invariant filtration admits an equivariant asymptotic model preserving compatible opposite pairs and providing compatible opposite directions at every replication. -/
theorem exists_equivariant_asymptotic_model (M : RankedSubspaceSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : SubspaceSystemAction G M)
    (hV : ∀ g, a.actOnFiltration2 g V = V) : ∃ (N : RankedSubspaceSystem.{u} R) (d : RankPreservingSubspaceMorphism M N) (V' : N.F) (b : SubspaceSystemAction G N),
      IsAsymptoticFiltrationModel d V V' ∧ d.IsEquivariantSubspaceMap a b ∧ (∀ g, b.actOnFiltration2 g V' = V') ∧
      (∀ n n' : M.F, ValuedFiltration.IsOppositeFiltration n n' → ValuedFiltration.IsSplitAlongFiltration n n' V → ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 n) (d.actOnFiltration2 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), ValuedFiltration.IsSplitElement (replicateFiltration ι (d.actOnFiltration2 V)) (replicateFiltration ι V') (d.gradedTarget ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := exists_chain_ultraproduct_model M V a hV
  refine ⟨N, U.inducedRankedMorphism fun i => (C i).inducedRankedMorphism, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.opposite_ultraproduct_morphism_eventually _ (.of_forall fun i => ?_)
  refine (C i).opposite_graded_filtration_of_compatible hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.split_elements_form_closed_sublattice.2.1, hn.split_elements_form_closed_sublattice.1, hn' t]

def SubspaceSystemAction.triv (G : Type) [Group G] (M : RankedSubspaceSystem.{u} R) : SubspaceSystemAction G M :=
  ⟨⟨fun _ => SubspaceSystem.Hom.identityHom _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

/-- Every filtration admits an asymptotic model for convolution along its direction. -/
theorem exists_asymptotic_filtration_model (M : RankedSubspaceSystem.{u} R) (V : M.F) :
    ∃ (N : RankedSubspaceSystem.{u} R) (d : RankPreservingSubspaceMorphism M N) (V' : N.F), IsAsymptoticFiltrationModel d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_equivariant_asymptotic_model M V (SubspaceSystemAction.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩

namespace IsAsymptoticFiltrationModel
variable {M N : RankedSubspaceSystem.{u} R} {d : RankPreservingSubspaceMorphism M N} {V : M.F} {V' : N.F} (h : IsAsymptoticFiltrationModel d V V')
include h

theorem model_map_convolution_direction (x : M.F) (t : ℝ≥0) : d.actOnFiltration2 (x ⊞₂ t • V) = d.actOnFiltration2 x ⊞₂ t • d.actOnFiltration2 V := by
  rw [d.filtration_action_convolution (by
    rw [d.filtration_morphism_smul, cone_pairing_smul_right, cone_pairing_smul_right, h.cone_pairing_eq_joint_moment]), d.filtration_morphism_smul]

/-- The distance between model images equals the infimum of the distances obtained by convolution by the scaled direction. -/
theorem model_dist_eq_iInf_convolution_dist (x y : M.F) :
    dist (d.actOnFiltration2 x) (d.actOnFiltration2 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_convolution_dist_iInf V x y)

/-- The asymptotic model preserves the distance between two filtrations when pairing with the direction is additive on their convolution. -/
theorem model_dist_eq_of_pairing_add {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
    dist (d.actOnFiltration2 x) (d.actOnFiltration2 y) = dist x y := by
  simp [h.model_dist_eq_iInf_convolution_dist, dist_scaled_convolution_of_pairing_add e]
end IsAsymptoticFiltrationModel

end RankedSubspaceSystem
namespace FilteredMatrixRankRealization
open SubspaceSystem
section
open Matrix

variable {R T : Type} [CommRing R] [Preorder T]

/-- Requires each nonzero matrix entry to carry an input filtration label into a greater or equal output label. -/
def IsFiltrationCompatibleMatrix {ν ν' : Type} (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

/-- Records a tuple in the specified filtration levels satisfying the relations and admitting compatible matrix lifts of other filtered tuples. -/
structure IsUniversalFilteredTuple {W : Type} [AddCommGroup W] [Module R W] (U : T → Submodule R W) {ν μ : Type}
    [Fintype ν]
    [Fintype μ] (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : generated_subspace_action W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W), (∀ j, z j ∈ U (a' j)) →
    ∃ θ : Matrix ν' ν R, IsFiltrationCompatibleMatrix a' a θ ∧ ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
      generated_subspace_action W s z = generated_subspace_action W c y → ∃ l : Matrix σ μ R, s * θ = c + l * k

variable (R T) in
abbrev DigitFiltrationRelations : Type := ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

/-- Collects coefficient vectors supported only at coordinates whose filtration labels are below the chosen cutoff. -/
def filteredCoefficientSubmodule {ν : Type} (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u | ∀ n, ¬a n ≤ t → u n = 0}
  add_mem' hu statusFlagWeight n h := by simp_all
  zero_mem' _ _ := rfl
  smul_mem' c u hu n h := by simp_all

variable (R) in
/-- Forms the product of quotient images of coefficient vectors supported below the specified filtration level. -/
def universalFiltrationSubmodule (t : T) : Submodule R (DigitFiltrationRelations R T) := Submodule.pi Set.univ fun x => (filteredCoefficientSubmodule x.1 t).map x.2.mkQ

theorem mem_universal_filtration_submodule_iff {t : T} {w : DigitFiltrationRelations R T} :
    w ∈ universalFiltrationSubmodule R t ↔ ∀ x, ∃ u ∈ filteredCoefficientSubmodule (R := R) x.1 t, x.2.mkQ u = w x := by
  tauto
theorem monotone_universal_filtration_submodule : Monotone (universalFiltrationSubmodule R : T → Submodule R (DigitFiltrationRelations R T)) := by
  intro t t' h w hw
  refine mem_universal_filtration_submodule_iff.2 fun x => ?_
  obtain ⟨u, hu, e⟩ := mem_universal_filtration_submodule_iff.1 hw x
  exact ⟨u, fun n hn => hu n fun h' => hn (h'.trans h), e⟩
theorem universal_filtration_submodule_top [OrderTop T] : universalFiltrationSubmodule R (⊤ : T) = ⊤ := by
  refine eq_top_iff.2 fun w _ => mem_universal_filtration_submodule_iff.2 fun x => ?_
  obtain ⟨u, hu⟩ := x.2.mkQ_surjective (w x)
  exact ⟨u, fun n h => absurd le_top h, hu⟩
/-- The universal filtration contains a tuple satisfying the designated equations and supporting all compatible finite lifts. -/
theorem exists_universal_filtered_tuple [OrderTop T] {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T)
    (k : Matrix μ ν R) :
    ∃ y, IsUniversalFilteredTuple (universalFiltrationSubmodule R) a k y := by
  classical
  set e := fun j => (Fintype.equivFin ν j : ℕ)
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ν).injective
  set Q := LinearMap.range k.vecMulLinear
  set P := LinearMap.funLeft R R e
  set x0 := (Function.extend e a fun _ => ⊤, Q.comap P)
  have hA : ∀ j, x0.1 (e j) = a j := by aesop
  set q := fun j => x0.2.mkQ (Pi.single (e j) 1)
  have hq : ∀ j, P (Pi.single (e j) 1) = Pi.single j 1 := by
    intro j
    funext i
    simp [P, LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  set φ : DigitFiltrationRelations R T →ₗ[R] (ν → R) ⧸ Q := (x0.2.mapQ Q P le_rfl).comp (LinearMap.proj x0) with hφd
  have hφ : ∀ j, φ (Pi.single x0 (q j)) = Submodule.mkQ _ (Pi.single j 1) := by aesop
  refine ⟨fun j => Pi.single x0 (q j), fun j => ?_, ?_, fun a' z hz => ?_⟩
  · refine mem_universal_filtration_submodule_iff.2 fun x => ?_
    rcases eq_or_ne x x0 with rfl | h
    · refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, by aesop⟩
      aesop
    aesop
  · funext m
    funext x
    rcases eq_or_ne x x0 with rfl | h
    · simpa [generated_subspace_action_apply, Finset.sum_apply] using (by
      have : ∑ j, k m j • q j = x0.2.mkQ (∑ j, k m j • Pi.single (e j) 1) := by
        aesop
      rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single m 1, ?_⟩
      rw [map_sum]
      simp only [map_smul, hq]
      funext i
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.single_apply])
    · simp [generated_subspace_action_apply, Finset.sum_apply, Pi.single_eq_of_ne h]
  have hU : ∀ j, ∃ u ∈ filteredCoefficientSubmodule (R := R) a (a' j), Submodule.mkQ _ u = φ (z j) := fun j => by
    obtain ⟨v, statusFlagWeight, hvw⟩ := mem_universal_filtration_submodule_iff.1 (hz j) x0
    refine ⟨P v, fun n hn => statusFlagWeight (e n) (by simp_all), ?_⟩
    rw [hφd, LinearMap.comp_apply, LinearMap.proj_apply, ← hvw]
    rfl
  choose u hu hCoefficientLiftEq using hU
  refine ⟨Matrix.of u, fun j' j h => by_contra fun hn => h (hu j' j hn),
    fun s c hCardinalityPos => ?_⟩
  have row : ∀ i, (s * Matrix.of u) i - c i ∈ Q := by
    intro i
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 : (s * Matrix.of u) i = ∑ j', s i j' • u j' := by
      aesop
    have h2 : c i = ∑ j, c i j • Pi.single j (1 : R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h3 := congrArg φ (congrFun hCardinalityPos i)
    simp only [generated_subspace_action_apply, map_sum, map_smul] at h3
    change Submodule.mkQ _ ((s * Matrix.of u) i) = Submodule.mkQ _ (c i)
    rw [h1, h2, map_sum, map_sum]
    simp only [map_smul, hCoefficientLiftEq, ← hφ]
    simpa
  choose l hl using fun i => LinearMap.mem_range.1 (row i)
  refine ⟨l, ?_⟩
  ext i j
  have := congrFun (hl i) j
  simp at this
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add', ← this]
  rfl
end
section
open Matrix

/-- Assigns real ranks to matrices with filtered columns and imposes monotonicity under row and filtered column maps and block bounds. -/
structure OneSidedFilteredMatrixRank (R T : Type) [CommRing R] [Preorder T] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (ι → T) → Matrix κ ι R → ℝ
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (a : ι → T), N a (0 : Matrix κ ι R) = 0
  row : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → T) (s : Matrix μ κ R)
    (t : Matrix κ ι R),
    N a (s * t) ≤ N a t
  col : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (b : κ → T) (a : ι → T) (s : Matrix μ κ R)
    (t : Matrix κ ι R), IsFiltrationCompatibleMatrix b a t → N a (s * t) ≤ N b s
  diag : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R),
    N (Sum.elim a a') (fromBlocks t 0 0 t') ≤ N a t + N a' t'
  upperTriangularBound : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a : ι → T) (a' : ι' → T)
    (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    N a t + N a' t' ≤ N (Sum.elim a a') (fromBlocks t w 0 t')

namespace OneSidedFilteredMatrixRank
variable {R T : Type} [CommRing R] [Preorder T] (r : OneSidedFilteredMatrixRank R T) {ι κ ν ν' μ μ' : Type}
  [Fintype ι] [Fintype κ]
  [Fintype ν] [Fintype ν'] [Fintype μ] [Fintype μ']

theorem matrix_rank_le_of_row_factorization (a : ν → T) {t : Matrix κ ν R} {t' : Matrix μ ν R} (s : Matrix μ κ R)
    (h : s * t = t') :
    r.N a t' ≤ r.N a t :=
  h ▸ r.row a s t

private theorem matrix_rank_eq_of_row_equivalence (a : ν → T) {t : Matrix κ ν R} {t' : Matrix μ ν R} (s : Matrix μ κ R)
    (s' : Matrix κ μ R) (h : s * t = t') (h' : s' * t' = t) : r.N a t' = r.N a t :=
  le_antisymm (r.matrix_rank_le_of_row_factorization a s h) (r.matrix_rank_le_of_row_factorization a s' h')

theorem matrix_rank_fromRows_zero_left (a : ν → T) (p : Matrix ι ν R) :
    r.N a (fromRows (0 : Matrix μ ν R) p) = r.N a p := by
  classical
  exact r.matrix_rank_eq_of_row_equivalence a (fromRows (0 : Matrix μ ι R) 1) (fromCols (0 : Matrix ι μ R) 1)
    (by simp) (by simp [fromCols_mul_fromRows])

theorem matrix_rank_append_redundant_rows (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    r.N a (fromRows (fromRows k (t * p)) p) = r.N a (fromRows k p) := by
  classical
  exact r.matrix_rank_eq_of_row_equivalence a
    (fromRows (fromRows (fromCols (1 : Matrix μ μ R) 0) (fromCols 0 t))
      (fromCols 0 (1 : Matrix ι ι R)))
    (fromRows (fromCols (fromCols (1 : Matrix μ μ R) 0) 0) (fromCols 0 (1 : Matrix ι ι R)))
    (by simp only [fromRows_mul, fromCols_mul_fromRows]
        simp)
    (by simp only [fromRows_mul, fromCols_mul_fromRows]
        simp)

/-- A filtration-compatible map respecting relations and output coordinates bounds the initial presentation's rank increment by the target increment. -/
theorem rank_increment_le_of_presentation_map {a : ν → T} {a' : ν' → T} {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {p : Matrix ι ν R}
    {p' : Matrix ι ν' R} {θ : Matrix ν' ν R} (hθ : IsFiltrationCompatibleMatrix a' a θ) {l : Matrix μ' μ R}
    {l' : Matrix ι μ R}
    (hk : k' * θ = l * k) (hp : p' * θ = p + l' * k) :
    r.N a (fromRows k p) - r.N a k ≤ r.N a' (fromRows k' p') - r.N a' k' := by
  classical
  have hC : IsFiltrationCompatibleMatrix (Sum.elim a a') (Sum.elim a a') (fromBlocks (1 : Matrix ν ν R) 0 θ 1) := by
    rintro (i | i) (j | j) h <;> simp [one_apply] at h
    exacts [h.1 ▸ le_rfl, hθ i j h, h.1 ▸ le_rfl]
  have hE : (fromBlocks (1 : Matrix μ μ R) 0 (fromRows (-l) (-l')) 1 :
      Matrix (μ ⊕ (μ' ⊕ ι)) (μ ⊕ (μ' ⊕ ι)) R) *
      (fromBlocks k 0 0 (fromRows k' p') * fromBlocks (1 : Matrix ν ν R) 0 θ 1) =
      fromBlocks k 0 (fromRows 0 p) (fromRows k' p') := by
    simp [fromBlocks_multiply]
    aesop
  have hF : (1 : Matrix (μ ⊕ (μ' ⊕ ι)) (μ ⊕ (μ' ⊕ ι)) R).submatrix
      (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (Sum.inr ∘ Sum.inl)) id *
      fromBlocks k 0 (fromRows 0 p) (fromRows k' p') =
      fromBlocks (fromRows k p) (fromRows 0 p') 0 k' := by
    ext ((i | i) | i) (j | j) <;> simp [mul_apply, one_apply, Fintype.sum_sum_type]
  linarith [r.diag a a' k (fromRows k' p'),
    r.col _ _ (fromBlocks k 0 0 (fromRows k' p')) _ hC, r.matrix_rank_le_of_row_factorization (Sum.elim a a') _ hE,
    r.matrix_rank_le_of_row_factorization (Sum.elim a a') _ hF, r.upperTriangularBound a a' (fromRows k p) k' (fromRows 0 p')]

end OneSidedFilteredMatrixRank
end
section
open Matrix

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

/-- Forms the linear image of filtered input vectors satisfying the presentation's homogeneous matrix equations. -/
def presentedSubmodule (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (generated_subspace_action W k)).map (generated_subspace_action W p)

variable {U}

theorem mem_presented_submodule_iff {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ presentedSubmodule U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ generated_subspace_action W k y = 0 ∧ generated_subspace_action W p y = x := by
  simp [presentedSubmodule, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_implies, and_assoc]

theorem fromRows_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    generated_subspace_action W (fromRows k k') y = 0 ↔ generated_subspace_action W k y = 0 ∧ generated_subspace_action W k' y = 0 := by
  rw [generated_action_fromRows_apply, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem block_diagonal_action_eq_zero_iff {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    generated_subspace_action W (fromBlocks k 0 0 k') y = 0 ↔
      generated_subspace_action W k (fun j => y (.inl j)) = 0 ∧ generated_subspace_action W k' (fun j => y (.inr j)) = 0 := by
  rw [generated_action_fromBlocks_apply, ← Sum.elim_zero_zero]
  simp only [generated_subspace_action_zero_apply, add_zero, zero_add, Sum.elim_eq_iff]

theorem mem_presentation_sum_index_iff {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ presentedSubmodule U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      generated_subspace_action W k (Sum.elim y z) = 0 ∧ generated_subspace_action W p (Sum.elim y z) = x := by
  rw [mem_presented_submodule_iff]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e := Sum.elim_comp_inl_inr y
    grind
  aesop

theorem presented_submodule_matrix_map [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (presentedSubmodule U a k p).map (generated_subspace_action W t) = presentedSubmodule U a k (t * p) := by
  rw [presentedSubmodule, presentedSubmodule, generated_subspace_action_mul_comp, Submodule.map_comp]

/-- Packages finite input and relation index types, input labels, a matrix of equations and a matrix of output coordinates. -/
structure FilteredMatrixPresentation (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [generatorIndexFintype : Fintype ν]
  [relationIndexFintype : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FilteredMatrixPresentation.generatorIndexFintype FilteredMatrixPresentation.relationIndexFintype

variable (U) in
def FilteredMatrixPresentation.val (w : FilteredMatrixPresentation R T ι) : Submodule R (ι → W) := presentedSubmodule U w.a w.k w.p

/-- Submodules presented by filtered coordinate constraints and matrices form a subspace system when an unrestricted label is available. -/
theorem presented_submodules_closed {t₀ : T} (h₀ : U t₀ = ⊤) :
    IsSubspaceSystemFamily R W fun ι => Set.range (FilteredMatrixPresentation.val U : FilteredMatrixPresentation R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨⟨Empty.elim, (0 : Matrix Empty Empty R), 0⟩, eq_bot_iff.2 fun x hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, -, -, rfl⟩ := mem_presented_submodule_iff.1 hx
    simp
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    refine ⟨⟨Sum.elim w.a v.a, fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)), fromCols w.p 0⟩, Submodule.ext fun x => ?_⟩
    unfold FilteredMatrixPresentation.val
    rw [Submodule.mem_inf, mem_presentation_sum_index_iff, mem_presented_submodule_iff, mem_presented_submodule_iff]
    simp only [fromRows_action_eq_zero_iff, block_diagonal_action_eq_zero_iff, generated_action_fromCols_apply, generated_subspace_action_neg_apply, generated_subspace_action_zero_apply, add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
    grind
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    refine ⟨⟨Sum.elim w.a v.a, fromBlocks w.k 0 0 v.k, fromCols w.p v.p⟩, Submodule.ext fun x => ?_⟩
    unfold FilteredMatrixPresentation.val
    rw [Submodule.mem_sup, mem_presentation_sum_index_iff]
    simp [block_diagonal_action_eq_zero_iff, generated_action_fromCols_apply, Sum.elim_inl, Sum.elim_inr, mem_presented_submodule_iff]
    grind
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨w.a, w.k, t * w.p⟩, (presented_submodule_matrix_map _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    refine ⟨⟨Sum.elim w.a fun _ : ι => t₀, fromRows (fromCols w.k 0) (fromCols w.p (-t)), fromCols 0 1⟩, Submodule.ext fun x => ?_⟩
    unfold FilteredMatrixPresentation.val
    rw [Submodule.mem_comap, mem_presentation_sum_index_iff, mem_presented_submodule_iff]
    simp only [fromRows_action_eq_zero_iff, generated_action_fromCols_apply, generated_subspace_action_neg_apply, generated_subspace_action_zero_apply, generated_subspace_action_one_apply, add_zero, zero_add, add_neg_eq_zero, Sum.elim_inl, h₀, Submodule.mem_top, implies_true, true_and]
    simp

/-- Without relations, a presented submodule is the supremum of the separate column images. -/
theorem presented_submodule_no_relations_eq_iSup (a : ν → T) (t : Matrix κ ν R) : presentedSubmodule U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  rw [presentedSubmodule, generated_subspace_action_zero, LinearMap.ker_zero, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [generated_subspace_action_apply, Pi.single_apply]
end
section
variable {R : Type} [CommRing R] {M : SubspaceSystem.{0} R}

/-- States that a real-valued subspace function is monotone and satisfies rank-nullity for all matrix actions. -/
structure IsSubspaceRankFunction (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  rank_eq_kernel_add_image : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ Sub.pullbackTensorValuation t ⊥) + l (A.map t)

namespace IsSubspaceRankFunction
open Sub
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : IsSubspaceRankFunction l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem bottomStep : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.rank_eq_kernel_add_image (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem rank_matrix_image_of_zero_kernel (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, generated_subspace_action M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ pullbackTensorValuation t ⊥ = ⊥ := by aesop
  rw [h.rank_eq_kernel_add_image t A, e, h.bottomStep, zero_add]

private theorem rank_eq_of_injective_coordinate_map {ι' : Type} [Fintype ι'] (f : ι → ι') X A
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (reindexMatrix R f) from Sub.ext fun y => by aesop]
  exact (h.rank_matrix_image_of_zero_kernel _ X fun x hx h0 => hX x hx (by aesop)).symm

/-- A subspace has the rank of its left projection when that projection has trivial kernel on the subspace. -/
theorem rank_eq_rank_left_projection (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.rank_eq_of_injective_coordinate_map _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

/-- A subspace rank function defines a relative rank by subtracting the rank of the intersection from the rank of the first subspace. -/
theorem is_relative_rank_of_rank_function : IsRelativeRank M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_eq_zero_of_le hAB := by simp_all
  rel_eq_rel_inf_right A B := by simp
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    classical
    have hD : l (A.degree_direct_sum_of_generated B) = l A + l B := by
      rw [h.rank_eq_kernel_add_image (reindexMatrix R Sum.inl), add_comm, show (A.degree_direct_sum_of_generated B).map (reindexMatrix R Sum.inl) = A from
        Sub.ext fun y => mem_map_reindex_matrix.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (mem_subspace_direct_sum.1 hx).1,
          fun hy => ⟨Sum.elim y 0, mem_subspace_direct_sum.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
      congr 1
      refine h.rank_eq_of_injective_coordinate_map Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
        simp [mem_subspace_direct_sum] at *
      · ext (i | k)
        exacts [congrFun hx.2 i, congrFun h0 k]
      · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
          fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩
    have hI : (A.degree_direct_sum_of_generated B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
      ext y
      simp [Submodule.mem_sup, generated_action_fromCols_apply]
      exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
        fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
    have hK : l (A.degree_direct_sum_of_generated B ⊓ pullbackTensorValuation (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.pullbackTensorValuation t) := by
      refine h.rank_eq_rank_left_projection _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
        simp [mem_subspace_direct_sum, generated_action_fromCols_apply, Function.comp_def] at *
      · simp_all
      · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-generated_subspace_action M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
          add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
            e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [hI ▸ hK ▸ h.rank_eq_kernel_add_image (Matrix.fromCols t 1) (A.degree_direct_sum_of_generated B)]

end IsSubspaceRankFunction
end
open Matrix
open Sub

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : OneSidedFilteredMatrixRank R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def FilteredMatrixPresentation.presentationRank (w : FilteredMatrixPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

/-- Inclusion of realized subspaces implies the corresponding inequality between their presentation ranks. -/
theorem FilteredMatrixPresentation.presentation_rank_mono_of_submodule_le {w w' : FilteredMatrixPresentation R T ι} (h : w.val (universalFiltrationSubmodule R) ≤ w'.val (universalFiltrationSubmodule R)) :
    w.presentationRank r ≤ w'.presentationRank r := by
  obtain ⟨y, hy⟩ := exists_universal_filtered_tuple (R := R) w.a w.k
  obtain ⟨z, hz, hReflectedParameterEq, hpz⟩ := mem_presented_submodule_iff.1 (h (mem_presented_submodule_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by simp_all)
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.rank_increment_le_of_presentation_map hθ (l := l) (l' := l') (by simp_all) hl'

variable (R T) in
@[reducible] def presentedSubspaceSystem : SubspaceSystem.{0} R :=
  SubspaceSystem.ofSubspaceFamily (DigitFiltrationRelations R T) (fun ι => Set.range (FilteredMatrixPresentation.val (universalFiltrationSubmodule R) : FilteredMatrixPresentation R T ι → _)) (presented_submodules_closed universal_filtration_submodule_top)

def presentationRank (A : (presentedSubspaceSystem R T).Sub ι) : ℝ := A.2.choose.presentationRank r

theorem subspace_rank_eq_of_presentation (A : (presentedSubspaceSystem R T).Sub ι) (w : FilteredMatrixPresentation R T ι) (h : w.val (universalFiltrationSubmodule R) = A.1) :
    presentationRank r A = w.presentationRank r :=
  le_antisymm (FilteredMatrixPresentation.presentation_rank_mono_of_submodule_le r (A.2.choose_spec.trans h.symm).le)
    (FilteredMatrixPresentation.presentation_rank_mono_of_submodule_le r (h.trans A.2.choose_spec.symm).le)

/-- The ranks computed from matrix presentations give a monotone subspace function satisfying rank-nullity. -/
theorem is_rank_function_of_presentations : IsSubspaceRankFunction (M := presentedSubspaceSystem R T) (presentationRank r) where
  mono {ι} _ A B hAB := FilteredMatrixPresentation.presentation_rank_mono_of_submodule_le r (by rwa [A.2.choose_spec, B.2.choose_spec])
  rank_eq_kernel_add_image {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [subspace_rank_eq_of_presentation r A w hw, subspace_rank_eq_of_presentation r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [coe_subspace_map, ← hw]
        exact (presented_submodule_matrix_map _ _ _ _).symm),
      subspace_rank_eq_of_presentation r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [coe_subspace_inf, coe_subspace_pullback, coe_subspace_bot, ← hw]
        ext x
        simp only [FilteredMatrixPresentation.val, Submodule.mem_inf, mem_presented_submodule_iff, fromRows_action_eq_zero_iff, generated_subspace_action_mul]
        aesop)]
    simp only [FilteredMatrixPresentation.presentationRank, r.matrix_rank_append_redundant_rows]
    ring

variable (R) in
/-- Views a level of the universal filtration as an admissible unit-coordinate subspace. -/
def universalFiltrationStep (t : T) : (presentedSubspaceSystem R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_universal_filtration_step_iff {t : T} {x : Unit → DigitFiltrationRelations R T} : x ∈ (universalFiltrationStep R t).1 ↔ x () ∈ universalFiltrationSubmodule R t := by
  change x ∈ presentedSubmodule _ _ _ _ ↔ _
  simpa [mem_presented_submodule_iff] using ⟨fun h => h (), fun h _ => h⟩

theorem universal_filtration_step_top : universalFiltrationStep R (⊤ : T) = ⊤ :=
  Sub.ext fun x => by simp [mem_universal_filtration_step_iff, universal_filtration_submodule_top]

theorem rank_iSup_eq_rel_finset_sup {M : RankedSubspaceSystem.{0} R} (A : ι → M.Sub κ) :
    RankedSubspaceSystem.subspaceRank (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [RankedSubspaceSystem.subspaceRank, Finset.sup_univ_eq_iSup]

theorem OneSidedFilteredMatrixRank.exists_relative_rank_realization : ∃ (M : RankedSubspaceSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      RankedSubspaceSystem.subspaceRank (M := M) (⨆ i, localFiltrationBoxDefect (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := is_rank_function_of_presentations r
  obtain ⟨N, φ, hφ⟩ := RelativeRankSubspaceSystem.exists_relative_rank_completion (RelativeRankSubspaceSystem.ofSubspaceFamily (presentedSubspaceSystem R T) _ hx.is_relative_rank_of_rank_function)
  have key : ∀ {ι : Type} [Fintype ι] (A : (presentedSubspaceSystem R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (presentationRank r A) := fun A => by
    rw [← φ.subspace_hom_app_bot, hφ]
    simp [hx.bottomStep]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (universalFiltrationStep R s), fun _ _ h => φ.mono (subspace_le_iff_coe_le.2 fun _ hx => mem_universal_filtration_step_iff.2 (monotone_universal_filtration_submodule h (mem_universal_filtration_step_iff.1 hx))),
    by simp [universal_filtration_step_top], ?_⟩
  · rw [← φ.subspace_hom_app_top, key]
    simp
  intro ι κ _ _ a t
  rw [rank_iSup_eq_rel_finset_sup]
  simp only [← Hom.subspace_hom_app_vector_image, ← Hom.subspace_hom_app_finset_sup]
  rw [key, ENNReal.toReal_ofReal (hx.bottomStep.symm.le.trans (hx.mono bot_le)), subspace_rank_eq_of_presentation r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp [FilteredMatrixPresentation.presentationRank, r.matrix_rank_fromRows_zero_left, r.zero]
  · change presentedSubmodule _ _ _ _ = _
    rw [presented_submodule_no_relations_eq_iSup, coe_subspace_finset_sup, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [localFiltrationBoxDefect, mem_universal_filtration_step_iff, funext_iff, generated_subspace_action_apply]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩
end FilteredMatrixRankRealization
/-- Assigns nonnegative ranks to matrices with row and column filtrations and controls their behavior under composition and block decomposition. -/
structure FilteredMatrixRank (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  filtered_matrix_rank_zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  filtered_matrix_rank_mul_le : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) →
    (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  filtered_matrix_rank_block_bounds : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T)
    (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) →
    (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
theorem FilteredMatrixRank.exists_relative_rank_realization {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : FilteredMatrixRank R T) :
    ∃ (M : RankedSubspaceSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        RankedSubspaceSystem.subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  FilteredMatrixRankRealization.OneSidedFilteredMatrixRank.exists_relative_rank_realization
    { N a t := r.rk (fun _ => ⊤) a t
      zero a := by rw [r.filtered_matrix_rank_zero, NNReal.coe_zero]
      row a s t := (r.filtered_matrix_rank_mul_le _ _ a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
      col b a s t h := (r.filtered_matrix_rank_mul_le _ b a s t (fun _ _ _ => le_top) h).1
      diag a a' t t' := by
        have h := (r.filtered_matrix_rank_block_bounds _ _ a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top) fun _ _ _ => le_top).1
        simp_all
      upperTriangularBound a a' t t' w := by
        have h := (r.filtered_matrix_rank_block_bounds _ _ a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top) fun _ _ _ => le_top).2
        aesop }
namespace ScalarRestrictionCalculus
section
open scoped Kronecker
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem Matrix

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem block_diagonal_action_slice {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => generated_subspace_action W (blockDiagonal fun _ : J => t) x (k, j)) =
      generated_subspace_action W t fun i => x (i, j) := by
  funext k
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, blockDiagonal_apply]

theorem product_subspace_map_block_diagonal {M : SubspaceSystem.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.indexedSubspaceProduct A).map (blockDiagonal fun _ : J => t) = Sub.indexedSubspaceProduct fun j => (A j).map t := by
  ext y
  simp [mem_indexed_subspace_product]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (block_diagonal_action_slice t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (block_diagonal_action_slice t _ j) k).trans (congrFun (hxy j) k)⟩

theorem constant_product_map_kronecker_le {M : SubspaceSystem.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.indexedSubspaceProduct fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.indexedSubspaceProduct fun _ : J' => A := by
  refine subspace_map_le_iff_le_pullback.2 fun x hx => mem_subspace_pullback.2 (mem_indexed_subspace_product.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (mem_indexed_subspace_product.1 hx j) using 1
  funext k
  simp [generated_subspace_action_apply, Fintype.sum_prod_type, one_apply]

theorem product_subspace_map_kronecker {M : SubspaceSystem.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.indexedSubspaceProduct fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.indexedSubspaceProduct fun _ : J' => A := by
  refine le_antisymm (constant_product_map_kronecker_le P A) ?_
  have := subspace_map_mono ((1 : Matrix ι ι R) ⊗ₖ P) (constant_product_map_kronecker_le Q A)
  rwa [subspace_map_map_eq_mul, ← mul_kronecker_mul, Matrix.one_mul, h, one_kronecker_one,
    Sub.subspace_map_one] at this

omit [Fintype κ] [Fintype J] in
theorem selector_mul_eq_row_reindex (f : κ → ι) (t : Matrix ι J R) : reindexMatrix R f * t = t.submatrix f id := by
  ext k j
  rw [mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [reindexMatrix]

omit [Fintype ι] [Fintype J] in
theorem matrix_mul_selector_equiv (t : Matrix J κ R) (e : κ ≃ ι) : t * reindexMatrix R e = t.submatrix id e.symm := by
  ext j i
  rw [mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [reindexMatrix, Equiv.eq_symm_apply, eq_comm]

theorem rank_matrix_map_of_left_inverse {M : RankedSubspaceSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : subspaceRank (A.map t : M.Sub κ) = subspaceRank A := by
  rw [rank_eq_matrix_image_add_kernel t A, SubspaceSystem.Sub.matrix_comap_bot_of_left_inverse h, inf_bot_eq, subspace_rank_bot, add_zero]

theorem rank_map_selector_equiv {M : RankedSubspaceSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    subspaceRank (A.map (reindexMatrix R e) : M.Sub κ) = subspaceRank A := by
  classical
  exact rank_matrix_map_of_left_inverse (s := reindexMatrix R e.symm) (by rw [reindex_matrix_mul, e.self_comp_symm, reindex_matrix_id]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem map_prod_assoc_nested_subspaces (B : J → J' → M.Sub ι) :
    (Sub.indexedSubspaceProduct fun p => B p.2 p.1).map (reindexMatrix R (Equiv.prodAssoc ι J' J)) =
      Sub.indexedSubspaceProduct fun j => Sub.indexedSubspaceProduct fun j' => B j j' := by
  ext y
  simp only [mem_map_reindex_matrix, mem_indexed_subspace_product]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, rfl⟩⟩
  aesop
end Reindex

section RestrictionOfScalarsMatrices
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

/-- Replaces each extension-field matrix entry by the matrix of left multiplication in the specified base-field basis. -/
def basisRestrictionMatrix (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem restrict_matrix_apply_eq_repr (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    basisRestrictionMatrix b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [basisRestrictionMatrix, Algebra.leftMulMatrix_eq_repr_mul]


variable [Fintype ι] [Fintype κ] {M : RankedSubspaceSystem.{u} K}

/-- Changing the basis of the extension transforms the restricted matrix by the corresponding repeated change-of-basis matrices. -/
theorem restrict_matrix_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    basisRestrictionMatrix c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * basisRestrictionMatrix c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp [basisRestrictionMatrix, key]
  simp [mul_apply, Fintype.sum_prod_type, one_apply]

/-- The rank computed with a restricted matrix action is independent of the chosen basis of the extension. -/
theorem rank_restrict_matrix_basis_independent (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : m => A).map (basisRestrictionMatrix c t)) =
      subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : m' => A).map (basisRestrictionMatrix c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [restrict_matrix_change_basis c c' t, ← subspace_map_map_eq_mul, ← subspace_map_map_eq_mul, product_subspace_map_kronecker h₁,
    rank_matrix_map_of_left_inverse (by rw [← mul_kronecker_mul, Matrix.one_mul, h₁, one_kronecker_one])]

/-- The rank of a restricted matrix action is compatible with the basis of a tower of field extensions. -/
theorem rank_restrict_matrix_smulTower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : n × m => A).map (basisRestrictionMatrix (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : n => A).map (basisRestrictionMatrix b t)) := by
  have hRestrictionMatrixFormula : basisRestrictionMatrix (b.smulTower d) (t.map (algebraMap F E)) =
      reindexMatrix K (Equiv.prodAssoc κ n m).symm * blockDiagonal (fun _ : m => basisRestrictionMatrix b t) *
        reindexMatrix K (Equiv.prodAssoc ι n m) := by
    rw [selector_mul_eq_row_reindex, matrix_mul_selector_equiv]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [restrict_matrix_apply_eq_repr, Module.Basis.smulTower_repr, hx, blockDiagonal_apply, hp]
  rw [hRestrictionMatrixFormula, ← subspace_map_map_eq_mul, ← subspace_map_map_eq_mul, rank_map_selector_equiv,
    map_prod_assoc_nested_subspaces (fun (_ : m) (_ : n) => A), product_subspace_map_block_diagonal, subspace_rank_product_eq_sum]
  simp

/-- An algebra homomorphism between extensions gives a dimension-weighted comparison of restricted matrix ranks. -/
theorem rank_restrict_matrix_of_algHom (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : m => A).map (basisRestrictionMatrix c (t.map φ))) =
      Fintype.card m * subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : n => A).map (basisRestrictionMatrix b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have := Module.Finite.of_basis c
  have := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, rank_restrict_matrix_basis_independent c (b.smulTower d),
    rank_restrict_matrix_smulTower, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  grind

/-- The image of a replicated product under a restricted matrix is the supremum of the subspaces contributed by the expanded columns. -/
theorem restrict_matrix_product_map_eq_iSup (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.indexedSubspaceProduct fun _ : n => Sub.indexedSubspaceProduct U).map (basisRestrictionMatrix b (of fun k p => t k p.2)) =
      (⨆ p : ι × n, Sub.localFiltrationBoxDefect (fun r => basisRestrictionMatrix b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have hRestrictionMatrixFormula : basisRestrictionMatrix b (of fun k p => t k p.2) =
      (of fun r (q : Unit × (ι × n)) => basisRestrictionMatrix b t r q.2) *
        reindexMatrix K (Equiv.prodAssoc Unit ι n).symm := by
    rw [matrix_mul_selector_equiv]
    rfl
  rw [hRestrictionMatrixFormula, ← map_prod_assoc_nested_subspaces (M := M.toSubspaceSystem) fun (_ : n) => U, subspace_map_map_eq_mul, Matrix.mul_assoc,
    reindex_matrix_mul, Equiv.self_comp_symm, reindex_matrix_id, Matrix.mul_one]
  exact (RankedSubspaceSystem.iSup_column_images_eq_product_map (basisRestrictionMatrix b t) fun p => U p.1).symm
end RestrictionOfScalarsMatrices
end
section
open scoped TensorProduct
open TensorProduct

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n]
  [DecidableEq n]

/-- Contracts the scalar factor of a tensor against a linear functional and returns a base-module vector. -/
def tensorFunctional (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem tensor_functional_tmul (l : K' →ₗ[K] K) (a : K') (w : W) : tensorFunctional l (a ⊗ₜ[K] w) = l a • w := rfl

theorem tensor_functional_smul_eq_comp (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    tensorFunctional l (c • y) = tensorFunctional (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w => rfl
  | add y y' hy hy' => simp_all

def trivialObject (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F)
    (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def constraintProjection (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K :=
  b.coord l ∘ₗ π.restrictScalars K

/-- Extracts basis coefficients of a tensor family using a chosen linear map from the larger extension to the intermediate field. -/
def projectTensorBasisCoordinates (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => tensorFunctional (constraintProjection b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem projected_basis_functional_apply (l : n) (a : K') : constraintProjection b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem tensor_basis_inclusion_add (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem tensor_basis_inclusion_zero : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem tensor_basis_projection_add (y y' : ι → K' ⊗[K] W) : projectTensorBasisCoordinates b π (y + y') = projectTensorBasisCoordinates b π y + projectTensorBasisCoordinates b π y' := by
  funext p
  simp [projectTensorBasisCoordinates]

omit [Fintype n] [DecidableEq n] in
theorem tensor_basis_projection_zero : projectTensorBasisCoordinates b π (0 : ι → K' ⊗[K] W) = 0 := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem tensor_basis_inclusion_eq_sum_smul (x : ι × n → W) :
    inj K' b x = ∑ l, algebraMap F K' (b l) • trivialObject (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, trivialObject, smul_tmul', Algebra.algebraMap_eq_smul_one]

/-- Builds the matrix summing basis-weighted input coordinates separately for each output index. -/
def basisAssemblyMatrix (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem basis_assembly_matrix_action [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    generated_subspace_action (K' ⊗[K] W) ((basisAssemblyMatrix b ι).map (algebraMap F K')) (trivialObject K' x) = inj K' b x := by
  funext i
  simp [generated_subspace_action_apply, inj, trivialObject, basisAssemblyMatrix, Fintype.sum_prod_type, smul_tmul', Algebra.algebraMap_eq_smul_one]

omit [DecidableEq n] in
theorem sum_tensor_basis_repr (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, sum_tmul]
  simp [smul_tmul', Algebra.smul_def, IsScalarTower.algebraMap_apply K F K']

theorem tensor_inclusion_restrict_matrix_action [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (generated_subspace_action W (basisRestrictionMatrix b t) x) = generated_subspace_action (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, generated_subspace_action_apply, tmul_sum, Matrix.map_apply, Finset.smul_sum,
    smul_tmul', smul_eq_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [restrict_matrix_apply_eq_repr, sum_tensor_basis_repr, Fintype.sum_prod_type]

theorem tensor_projection_smul_eq_matrix_sum (s : F) (y : K' ⊗[K] W) (l : n) :
    tensorFunctional (constraintProjection b π l) (algebraMap F K' s • y) =
      ∑ m, Algebra.leftMulMatrix b s l m • tensorFunctional (constraintProjection b π m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    simp [smul_tmul', ← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct,
      Finset.sum_smul, smul_smul]
  | add y y' hy hy' => simp only [smul_add, map_add, hy, hy', Finset.sum_add_distrib]

theorem tensor_projection_matrix_action [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    projectTensorBasisCoordinates b π (generated_subspace_action (K' ⊗[K] W) (t.map (algebraMap F K')) y) = generated_subspace_action W (basisRestrictionMatrix b t) (projectTensorBasisCoordinates b π y) := by
  funext p
  simp only [projectTensorBasisCoordinates, generated_subspace_action_apply, map_sum, Matrix.map_apply, tensor_projection_smul_eq_matrix_sum, Fintype.sum_prod_type]
  rfl

theorem tensor_projection_inclusion_eq (h : π 1 = 1) (x : ι × n → W) : projectTensorBasisCoordinates b π (inj K' b x) = x := by
  funext p
  simp [projectTensorBasisCoordinates, inj, Algebra.algebraMap_eq_smul_one, h, Finsupp.single_apply]

/-- A field extension admits a linear functional to its base field that sends one to one. -/
theorem exists_linear_retraction_one (F K' : Type) [Field F] [Field K'] [Algebra F K'] :
    ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F one_ne_zero

omit [DecidableEq n] in
/-- Sufficiently large finite sums of the reconstructed basis components give back the original tensor. -/
theorem eventually_tensor_basis_reconstruction {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) :
    ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] tensorFunctional (constraintProjection b (c.coord j) l) y = y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    refine eventually_atTop.2 ⟨(c.repr a).support, fun s hs => ?_⟩
    simp only [tensor_functional_tmul, projected_basis_functional_apply, sum_tensor_basis_repr, smul_tmul', ← sum_tmul]
    conv_rhs => rw [← c.linearCombination_repr a,
      Finsupp.linearCombination_apply_of_mem_supported F ((Finsupp.mem_supported F _).2 hs)]
    simp [Algebra.smul_def, mul_comm]
  | add y y' hy hy' =>
    filter_upwards [hy, hy'] with s h h'
    simp [tmul_add, Finset.sum_add_distrib, smul_add, h, h']

omit [DecidableEq n] in
/-- A vector belongs to a submodule if every projection along an extension-field functional, reinserted through the basis, lies in that submodule. -/
theorem mem_of_all_tensor_projections_mem [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (projectTensorBasisCoordinates b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => eventually_tensor_basis_reconstruction b c (y i)).exists
  convert S.sum_mem fun j _ => S.smul_mem (c j) (h (c.coord j))
  funext i
  simpa [inj, projectTensorBasisCoordinates] using (hs i).symm
end
section
open scoped TensorProduct
open SubspaceSystem

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

/-- Submodule over a field extension defined by requiring all scalar linear projections to lie in the base submodule. -/
def baseChangeSubmodule (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => tensorFunctional l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, tensor_functional_smul_eq_comp] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem lift_mem_baseChangeSubmodule {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    trivialObject K' x ∈ baseChangeSubmodule K' A := fun l => by simpa [trivialObject, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem baseChange_generated_action_comm (t : Matrix κ ι K) (x : ι → W) :
    trivialObject K' (generated_subspace_action W t x) = generated_subspace_action (K' ⊗[K] W) (t.map (algebraMap K K')) (trivialObject K' x) := by
  funext k
  simp [trivialObject, generated_subspace_action_apply, TensorProduct.tmul_sum]

private theorem dual_comp_generated_action (l : K' →ₗ[K] K) (t : Matrix κ ι K) z :
    (fun k => tensorFunctional l (generated_subspace_action _ (t.map (algebraMap K K')) z k)) = generated_subspace_action W t fun i => tensorFunctional l (z i) := by
  funext k
  simp [generated_subspace_action_apply]

theorem mem_of_forall_dual_lift_mem {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, trivialObject K' (fun i => tensorFunctional l (y i)) ∈ S) : y ∈ S := by
  refine mem_of_all_tensor_projections_mem (Module.Basis.singleton Unit K) fun π => ?_
  convert h (constraintProjection (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, trivialObject, projectTensorBasisCoordinates]

private theorem mem_indexed_prod_subspace_iff {M : SubspaceSystem.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.indexedSubspaceProduct A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp [Sub.indexedSubspaceProduct, Submodule.mem_iInf]
  rfl
end Helpers

/-- Predicate stating that an extended submodule is represented by a base subspace over a finite intermediate extension. -/
structure HasFiniteFieldDescent {M : SubspaceSystem.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  inj_mem_extended : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, projectTensorBasisCoordinates b π y ∈ X.1

namespace HasFiniteFieldDescent
section PP
variable {M : SubspaceSystem.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem app_le_app_iff_of_order_reflecting (h : HasFiniteFieldDescent b S X) (h' : HasFiniteFieldDescent b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := exists_linear_retraction_one F K'
  exact ⟨fun hS x hx => tensor_projection_inclusion_eq b π hπ x ▸ h'.ret_mem _ (hS (h.inj_mem_extended x hx)) π,
    fun hX y hy => mem_of_all_tensor_projections_mem b fun π => h'.inj_mem_extended _ (hX (h.ret_mem y hy π))⟩


/-- Two finite-field descent subspaces representing the same extended submodule are equal. -/
theorem descent_subspace_unique (h : HasFiniteFieldDescent b S X) (h' : HasFiniteFieldDescent b S X') : X = X' :=
  le_antisymm ((h.app_le_app_iff_of_order_reflecting h').1 le_rfl) ((h'.app_le_app_iff_of_order_reflecting h).1 le_rfl)

theorem bottomStep (b : Module.Basis n K F) : HasFiniteFieldDescent b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, tensor_basis_inclusion_zero],
   fun y hy π => by aesop⟩

theorem meet_closed (h : HasFiniteFieldDescent b S X) (h' : HasFiniteFieldDescent b S' X') : HasFiniteFieldDescent b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.inj_mem_extended x hx.1, h'.inj_mem_extended x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem join_closed (h : HasFiniteFieldDescent b S X) (h' : HasFiniteFieldDescent b S' X') : HasFiniteFieldDescent b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact tensor_basis_inclusion_add (K' := K') b a a' ▸ Submodule.add_mem_sup (h.inj_mem_extended a ha) (h'.inj_mem_extended a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact tensor_basis_projection_add b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : HasFiniteFieldDescent b S X) (t : Matrix κ ι F) :
    HasFiniteFieldDescent b (S.map (generated_subspace_action _ (t.map (algebraMap F K')))) (X.map (basisRestrictionMatrix b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact tensor_inclusion_restrict_matrix_action (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.inj_mem_extended x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact tensor_projection_matrix_action b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem pullbackTensorValuation (h : HasFiniteFieldDescent b T Y) (t : Matrix κ ι F) :
    HasFiniteFieldDescent b (T.comap (generated_subspace_action _ (t.map (algebraMap F K')))) (Y.pullbackTensorValuation (basisRestrictionMatrix b t)) :=
  ⟨fun x hx => (tensor_inclusion_restrict_matrix_action (K' := K') b t x ▸ h.inj_mem_extended _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (tensor_projection_matrix_action b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem baseChangeSubmodule (b : Module.Basis n K F) (A : M.Sub ι) :
    HasFiniteFieldDescent b (baseChangeSubmodule K' A.1) (Sub.indexedSubspaceProduct fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (mem_indexed_prod_subspace_iff.1 hx m),
   fun y hy π => mem_indexed_prod_subspace_iff.2 fun j => hy (constraintProjection b π j)⟩

/-- An extended submodule with finite descent is the matrix image of its descent base change. -/
theorem eq_map_baseChangeSubmodule_descent [DecidableEq ι] (h : HasFiniteFieldDescent b S X) :
    S = (ScalarRestrictionCalculus.baseChangeSubmodule K' X.1).map (generated_subspace_action _ ((basisAssemblyMatrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_all_tensor_projections_mem b fun π => basis_assembly_matrix_action (K' := K') b
    (projectTensorBasisCoordinates b π y) ▸ Submodule.mem_map_of_mem (lift_mem_baseChangeSubmodule (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine mem_of_all_tensor_projections_mem b fun π => ?_
  rw [tensor_projection_matrix_action, tensor_inclusion_restrict_matrix_action, tensor_basis_inclusion_eq_sum_smul, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, basis_assembly_matrix_action]
  exact S.smul_mem _ (h.inj_mem_extended _ (mem_indexed_prod_subspace_iff.1 ((HasFiniteFieldDescent.baseChangeSubmodule b X).ret_mem z hz π) l))
end PP

theorem up {M : RankedSubspaceSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : HasFiniteFieldDescent b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), HasFiniteFieldDescent c S Y ∧
      Fintype.card n * RankedSubspaceSystem.subspaceRank Y = Fintype.card m * RankedSubspaceSystem.subspaceRank X := by
  classical
  have hX := h.descent_subspace_unique (h.eq_map_baseChangeSubmodule_descent ▸ (HasFiniteFieldDescent.baseChangeSubmodule (K' := K') b X).map (basisAssemblyMatrix b ι))
  refine ⟨(Sub.indexedSubspaceProduct fun _ : m => X).map (basisRestrictionMatrix c ((basisAssemblyMatrix b ι).map φ)), ?_, ?_⟩
  · simpa [Function.comp_def, hφ, ← h.eq_map_baseChangeSubmodule_descent] using
      (HasFiniteFieldDescent.baseChangeSubmodule (K' := K') c X).map ((basisAssemblyMatrix b ι).map φ)
  · rw [rank_restrict_matrix_of_algHom φ b c (basisAssemblyMatrix b ι) X, ← hX]
end HasFiniteFieldDescent

section localUpperBound
variable {M : SubspaceSystem.{u} K}

theorem baseChangeSubmodule_bot : baseChangeSubmodule K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => mem_of_forall_dual_lift_mem fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]
    simp [funext_iff, trivialObject]

/-- Base change of a subspace join equals the join of the base-changed submodules. -/
theorem baseChangeSubmodule_sup (A B : M.Sub ι) : baseChangeSubmodule K' (A ⊔ B).1 = baseChangeSubmodule K' A.1 ⊔ baseChangeSubmodule K' B.1 := by
  refine le_antisymm (fun y hy => mem_of_forall_dual_lift_mem fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show trivialObject K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (lift_mem_baseChangeSubmodule ha) (lift_mem_baseChangeSubmodule ha')

/-- Base change of a subspace map equals the map of the base-changed submodule. -/
theorem baseChangeSubmodule_map (t : Matrix κ ι K) (A : M.Sub ι) :
    baseChangeSubmodule K' (A.map t).1 = (baseChangeSubmodule K' A.1).map (generated_subspace_action _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => mem_of_forall_dual_lift_mem fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ baseChange_generated_action_comm (K' := K') t a ▸ Submodule.mem_map_of_mem (lift_mem_baseChangeSubmodule ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact dual_comp_generated_action l t z ▸ Submodule.mem_map_of_mem (hz l)

/-- Base change of a subspace comap equals the comap of the base-changed submodule. -/
theorem baseChangeSubmodule_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    baseChangeSubmodule K' (B.pullbackTensorValuation t).1 = (baseChangeSubmodule K' B.1).comap (generated_subspace_action _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [dual_comp_generated_action]
                                                 rfl
end localUpperBound
end
open scoped TensorProduct
open SubspaceSystem RankedSubspaceSystem

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

/-- Any matrix over an algebraic extension has entries in a finite intermediate field containing a given one. -/
theorem exists_finite_intermediate_matrix [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

/-- Predicate stating that an extended submodule admits a finite-field descent witness over some intermediate field. -/
def HasAlgebraicDescent (M : SubspaceSystem.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), HasFiniteFieldDescent b S X

theorem HasFiniteFieldDescent.hasAlgebraicDescent_of_witness {M : SubspaceSystem.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : HasFiniteFieldDescent b S X) :
    HasAlgebraicDescent M S := by grind [HasAlgebraicDescent]

variable {M : RankedSubspaceSystem.{u} K} [Fintype ι] [Fintype κ]

theorem card_basis_index_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem card_mul_descent_rank_eq {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : HasFiniteFieldDescent b S X)
    (hY : HasFiniteFieldDescent c S Y) : (Fintype.card m : ℝ) * subspaceRank X = Fintype.card n * subspaceRank Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, integerNodeProjectiveConv, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases integerNodeProjectiveConv.descent_subspace_unique hZ'
  refine mul_left_cancel₀ (card_basis_index_pos d).ne' ?_
  nlinarith

theorem exists_relative_rank_realization (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), HasFiniteFieldDescent b S X → subspaceRank X = Fintype.card n * r := by
  by_cases hS : HasAlgebraicDescent M.toSubspaceSystem S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨subspaceRank X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (card_basis_index_pos b₁).ne']
    linear_combination -card_mul_descent_rank_eq h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.hasAlgebraicDescent_of_witness).elim⟩

def presentationRank (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_relative_rank_realization S).choose

theorem HasFiniteFieldDescent.rank_descent_eq_card_mul {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : HasFiniteFieldDescent b S X) :
    subspaceRank X = Fintype.card n * presentationRank S :=
  (exists_relative_rank_realization S).choose_spec F n b X h

theorem hasAlgebraicDescent_bot {M : SubspaceSystem.{u} K} : HasAlgebraicDescent M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (HasFiniteFieldDescent.bottomStep (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).hasAlgebraicDescent_of_witness

variable [Algebra.IsAlgebraic K K']

theorem tight_of_eventual_support_bound {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : HasAlgebraicDescent M.toSubspaceSystem S) (hT : HasAlgebraicDescent M.toSubspaceSystem T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      HasFiniteFieldDescent b S X ∧ HasFiniteFieldDescent b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := exists_finite_intermediate_matrix t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

variable (K') in
/-- Subspace system over an algebraic extension consisting of submodules with finite-field descent. -/
def baseChangeSystem (M : RankedSubspaceSystem.{u} K) : SubspaceSystem.{u} K' :=
  SubspaceSystem.ofSubspaceFamily (K' ⊗[K] M.W) (fun _ => {S | HasAlgebraicDescent M.toSubspaceSystem S}) {
  bot_mem _ := hasAlgebraicDescent_bot
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := tight_of_eventual_support_bound (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.meet_closed hY).hasAlgebraicDescent_of_witness
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := tight_of_eventual_support_bound (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.join_closed hY).hasAlgebraicDescent_of_witness
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := tight_of_eventual_support_bound (M := M) hA hasAlgebraicDescent_bot t
    exact (hX.map s).hasAlgebraicDescent_of_witness
  matrix_preimage_mem t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := tight_of_eventual_support_bound (M := M) hasAlgebraicDescent_bot hB t
    exact (hY.pullbackTensorValuation s).hasAlgebraicDescent_of_witness }

theorem presentation_rank_mono_of_submodule_le {S T : (baseChangeSystem K' M).Sub ι} (h : S ≤ T) : presentationRank (M := M) S.1 ≤ presentationRank (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := tight_of_eventual_support_bound (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := strictMono_subspace_rank.monotone ((hX.app_le_app_iff_of_order_reflecting hY).mp h)
  rw [hX.rank_descent_eq_card_mul, hY.rank_descent_eq_card_mul] at h'
  exact le_of_mul_le_mul_left h' (card_basis_index_pos b)

variable (K') in
/-- Relative-rank subspace system over an algebraic extension induced by finite-field descent. -/
def baseChangeRelSystem (M : RankedSubspaceSystem.{u} K) : RelativeRankSubspaceSystem.{u} K' :=
  RelativeRankSubspaceSystem.ofSubspaceFamily (baseChangeSystem K' M) (fun S T => ENNReal.ofReal (presentationRank (M := M) S.1 - presentationRank (M := M) (S ⊓ T).1)) {
  rel_eq_zero_of_le h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  rel_eq_rel_inf_right A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (presentation_rank_mono_of_submodule_le hBA)) (sub_nonneg.mpr (presentation_rank_mono_of_submodule_le hCB))]
    congr 1
    ring
  rel_map t S T := by
    simp only [inf_eq_right.mpr (le_sup_right : T ≤ S.map t ⊔ T)]
    obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := tight_of_eventual_support_bound (M := M) S.2 T.2 t
    congr 1
    have e₁ : subspaceRank (M := M) (X.map (basisRestrictionMatrix b s) ⊔ Y) =
        Fintype.card n * presentationRank (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
      ((hX.map s).join_closed hY).rank_descent_eq_card_mul
    have e₄ : subspaceRank (M := M) (X ⊓ Y.pullbackTensorValuation (basisRestrictionMatrix b s)) =
        Fintype.card n * presentationRank (M := M) (S ⊓ T.pullbackTensorValuation (s.map (algebraMap F K'))).1 :=
      (hX.meet_closed (hY.pullbackTensorValuation s)).rank_descent_eq_card_mul
    have key := congrArg ENNReal.toReal (M.rel_map (basisRestrictionMatrix b s) X Y)
    rw [rel_toReal_eq_lattice_rel, rel_toReal_eq_lattice_rel] at key
    simp only [ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank,
      inf_eq_right.mpr (le_sup_right : Y ≤ X.map (basisRestrictionMatrix b s) ⊔ Y)] at key
    refine mul_left_cancel₀ (card_basis_index_pos b).ne' ?_
    linear_combination -e₁ + hY.rank_descent_eq_card_mul + hX.rank_descent_eq_card_mul - e₄ + key }

variable (K') in
/-- Bounded lattice homomorphism embedding base subspaces into the base-changed subspace system. -/
def baseChangeLatticeHom (M : RankedSubspaceSystem.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((baseChangeRelSystem K' M).toSubspaceSystem.Sub ι) where
  toFun A := ⟨baseChangeSubmodule K' A.1, (HasFiniteFieldDescent.baseChangeSubmodule (Module.finBasis K (⊥ : IntermediateField K K')) A).hasAlgebraicDescent_of_witness⟩
  map_sup' A B := Subtype.ext (baseChangeSubmodule_sup A B)
  map_inf' _ _ := Subtype.ext (SetLike.ext fun _ => forall_and)
  map_top' := Subtype.ext (eq_top_iff.2 fun _ _ _ => Submodule.mem_top)
  map_bot' := Subtype.ext baseChangeSubmodule_bot

/-- The base-change lattice homomorphism commutes with matrix images. -/
theorem baseChangeLatticeHom_map (t : Matrix κ ι K) (A : M.Sub ι) :
    baseChangeLatticeHom K' M κ (A.map t) = (baseChangeLatticeHom K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (baseChangeSubmodule_map t A)

/-- The base-change lattice homomorphism commutes with matrix preimages. -/
theorem baseChangeLatticeHom_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    baseChangeLatticeHom K' M ι (B.pullbackTensorValuation t) = (baseChangeLatticeHom K' M κ B).pullbackTensorValuation (t.map (algebraMap K K')) :=
  Subtype.ext (baseChangeSubmodule_comap t B)

/-- Scaled relative rank from bottom in the base-changed system equals the descent subspace rank. -/
theorem card_mul_baseChange_rel_bot {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (baseChangeRelSystem K' M).toSubspaceSystem.Sub ι} {X : M.Sub (ι × n)} (h : HasFiniteFieldDescent b S.1 X) :
    Fintype.card n * ((baseChangeRelSystem K' M).rel S ⊥).toReal = subspaceRank X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (HasFiniteFieldDescent.bottomStep (M := M.toSubspaceSystem) (ι := ι) (K' := K') d).rank_descent_eq_card_mul
  rw [subspace_rank_bot, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (card_basis_index_pos d).ne'
  change _ * (ENNReal.ofReal (_ - presentationRank (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.rank_descent_eq_card_mul, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (presentation_rank_mono_of_submodule_le bot_le))

/-- Every subspace in the base-changed system is a matrix image of an extended base subspace. -/
theorem exists_matrix_image_baseChange (S : (baseChangeRelSystem K' M).toSubspaceSystem.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (baseChangeLatticeHom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, (basisAssemblyMatrix b ι).map (algebraMap F K'), Subtype.ext h.eq_map_baseChangeSubmodule_descent⟩
end ScalarRestrictionCalculus
namespace ContinuousValuedLattice
variable {L L' L'' : Type*} [Lattice L] [ContinuousValuedLattice L] [Lattice L'] [ContinuousValuedLattice L'] [Lattice L'']
  [ContinuousValuedLattice L'']

private theorem eq_of_dist_le_forall_pos {a b : L} (h : ∀ ε > 0, valuationDistance a b ≤ ε) : a = b :=
  letI := valuationMetricSpace (L := L); eq_of_forall_dist_le h

private theorem dist_inf_le_add_dist (a b c d : L) : valuationDistance (a ⊓ b) (c ⊓ d) ≤ valuationDistance a c + valuationDistance b d := by
  linarith [valuation_dist_sup_inf_le_add a c b d, valuation_distance_nonneg (a ⊔ b) (c ⊔ d)]

/-- A monotone map contracting valuation differences is nonexpansive for the lattice metric. -/
theorem dist_map_le_of_val_diff_le {f : L → L'} (hf : Monotone f)
    (statusFlagWeight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    valuationDistance (f a) (f b) ≤ valuationDistance a b := by
  unfold valuationDistance
  linarith [val_le_val_of_le (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    val_le_val_of_le (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    statusFlagWeight (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

/-- Two nonexpansive maps between ranked lattices agreeing on a dense subset are equal. -/
theorem eq_of_eq_on_dense_nonexpansive {s : Set L} (dense : ∀ a, a ∈ valuationClosure s) {f g : L → L'}
    (hf : ∀ a b, valuationDistance (f a) (f b) ≤ valuationDistance a b)
    (hg : ∀ a b, valuationDistance (g a) (g b) ≤ valuationDistance a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_dist_le_forall_pos fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [valuation_distance_triangle (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, valuation_distance_comm b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'})
include val_eq inf

theorem dist_eq_of_val_and_inf_rel {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    valuationDistance a' b' = valuationDistance a b := by
  rw [valuation_distance_eq_add_sub_inf, valuation_distance_eq_add_sub_inf, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

/-- Every element in a complete ranked lattice has a nonexpansive target for a dense isometric relation. -/
theorem exists_nonexpansive_limit_pt (a : L) : ∃ c : L', ∀ x x', P x x' → valuationDistance c x' ≤ valuationDistance a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht :=
    squeeze_zero (fun n => valuation_distance_nonneg _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_valuation_cauchy y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [dist_eq_of_val_and_inf_rel val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        valuation_distance_triangle (y m) a (y n), valuation_distance_comm (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (valuationDistance a x))
    fun n => by linarith [valuation_distance_triangle c (y' n) x', valuation_distance_comm c (y' n), valuation_distance_triangle (y n) a x,
      dist_eq_of_val_and_inf_rel    val_eq inf (hy n) hxx, valuation_distance_comm (y n) a]

theorem exists_unique_extension_of_dense : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_nonexpansive_limit_pt val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact eq_of_valuation_distance_eq_zero (le_antisymm (by grind [valuationDistance]) (valuation_distance_nonneg _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ abs_val_sub_val_le_valuation_distance (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      abs_val_sub_val_le_valuation_distance x a, hf a x x' hx, valuation_distance_comm x a]
  · refine eq_of_dist_le_forall_pos fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), dist_inf_le_add_dist a b x y, hf a x x' hx, hf b y y' hy,
      dist_inf_le_add_dist (f a) (f b) x' y', valuation_distance_triangle (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      valuation_distance_comm (x' ⊓ y') (f a ⊓ f b)]
end Extend
end ContinuousValuedLattice
namespace ScalarRestrictionCalculus
open ContinuousValuedLattice SubspaceSystem RankedSubspaceSystem
open OrderDual (ofDual toDual)

@[reducible] private def dualContinuousValuation (L : Type*) [Lattice L] [ContinuousValuedLattice L] : ContinuousValuedLattice Lᵒᵈ where
  val a := -val (ofDual a)
  val_sup_add_val_inf a b := by
    rw [← neg_add, ← neg_add, ← ContinuousValuedLattice.val_sup_add_val_inf (ofDual a), add_comm]
    rfl
  strict a b h := neg_lt_neg (ContinuousValuedLattice.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ContinuousValuedLattice.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩
              exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := ContinuousValuedLattice.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩
              exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [ContinuousValuedLattice L] [Lattice L'] [ContinuousValuedLattice L'] {P : L → L' → Prop}


/-- A valuation-preserving join-compatible dense relation extends to a valuation-preserving lattice homomorphism. -/
theorem exists_latticeHom_of_dense_sup_rel (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := dualContinuousValuation L
  let _ := dualContinuousValuation L'
  obtain ⟨f, hfP, hfv, hDualInfMap⟩ := exists_unique_extension_of_dense (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => hDualInfMap (toDual a) (toDual b)⟩
  have statusFlagWeight : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => eq_of_le_of_val_le
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), statusFlagWeight⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [val_sup_add_val_inf (g a) (g b), val_sup_add_val_inf a b, statusFlagWeight a, statusFlagWeight b, statusFlagWeight (a ⊔ b), statusFlagWeight (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : RankedSubspaceSystem.{u} R}

/-- Rank of a matrix preimage expressed via top rank and the join with the matrix image. -/
theorem rank_comap_eq_top_add_sub_sup {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    subspaceRank (B.pullbackTensorValuation t : N.Sub ι) =
      subspaceRank (⊤ : N.Sub ι) + subspaceRank B - subspaceRank ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := rank_eq_matrix_image_add_kernel t (B.pullbackTensorValuation t : N.Sub ι)
  have h2 := rank_eq_matrix_image_add_kernel t (⊤ : N.Sub ι)
  rw [Sub.map_pullback_eq_range_inf, inf_of_le_right (Sub.subspace_pullback_mono t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [subspace_rank_modular ((⊤ : N.Sub ι).map t) B]

/-- A dense rank-preserving relation compatible with top, joins, and matrix maps extends to an isometric system homomorphism. -/
theorem exists_isometric_hom_of_dense_rel {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (rank_descent_eq_card_mul : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → subspaceRank A' = subspaceRank A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ valuationClosure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubspaceSystem.Hom N'.toSubspaceSystem, IsRankPreservingHom χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, statusFlagWeight⟩ := exists_latticeHom_of_dense_sup_rel (P := P ι) (fun h => by aesop)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos ((statusFlagWeight ⊥).trans ((lattice_val_eq_subspace_rank _).trans subspace_rank_bot)).le⟩,
      hP, statusFlagWeight⟩
  choose F hP statusFlagWeight using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, subspaceRank (F ι A) = subspaceRank A := by simpa
  have hActionCompatibility : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => eq_of_eq_on_dense_nonexpansive (dense _)
    (fun A B => (valuation_distance_image_le (OrderHomClass.mono _) (statusFlagWeight _) _ _).trans (lattice_dist_matrix_map_le t A B))
    (fun A B => (lattice_dist_matrix_map_le t _ _).trans (valuation_distance_image_le (OrderHomClass.mono _) (statusFlagWeight _) A B))
    fun A ⟨A', h⟩ => by grind
  exact ⟨⟨F, hActionCompatibility, (fun t B => by
    refine eq_of_le_of_rank_ge ((Sub.le_matrix_comap_map t _).trans ?_) (le_of_eq ?_)
    · rw [← hActionCompatibility]
      exact Sub.subspace_pullback_mono t (OrderHomClass.mono _ (Sub.matrix_map_comap_le t B))
    · rw [hlg, rank_comap_eq_top_add_sub_sup, rank_comap_eq_top_add_sub_sup, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, hActionCompatibility,
      TopHomClass.map_top])⟩, hlg, hP⟩
end ScalarRestrictionCalculus
structure RankedSubspaceSystem.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : RankedSubspaceSystem.{u} K)
    (N : RankedSubspaceSystem.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  rank_app_eq : ∀ ι [Fintype ι] A, RankedSubspaceSystem.subspaceRank (app ι A) = RankedSubspaceSystem.subspaceRank A
  app_map_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  app_pullback_eq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.pullbackTensorValuation t) = (app κ B).pullbackTensorValuation (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * RankedSubspaceSystem.subspaceRank (M := N) ((app ι A).map (t.map F.val)) = RankedSubspaceSystem.subspaceRank (M := M)
      ((SubspaceSystem.Sub.indexedSubspaceProduct fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), ContinuousValuedLattice.valuationDistance B ((app κ A).map t) < ε

open ScalarRestrictionCalculus ContinuousValuedLattice SubspaceSystem

private theorem lattice_dist_lt_of_rel_sum_lt {R : Type} [CommRing R] {N : RankedSubspaceSystem.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : valuationDistance C X < ε := by
  rw [valuation_distance_eq_rel_add_rel, ← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, ← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, add_comm,
    ← ENNReal.toReal_add (RankedSubspaceSystem.relative_rank_ne_top _ _) (RankedSubspaceSystem.relative_rank_ne_top _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- Every ranked subspace system over a field admits a base change to any algebraic extension. -/
theorem RankedSubspaceSystem.exists_algebraic_baseChange {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : RankedSubspaceSystem.{u} K) :
    ∃ N : RankedSubspaceSystem.{u} K', Nonempty (RankedSubspaceSystem.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := RelativeRankSubspaceSystem.exists_rel_completion_with_dense_range (baseChangeRelSystem K' M)
  have hfin : N.rel (⊤ : N.toSubspaceSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← Hom.subspace_hom_app_top φ (ι := Unit), ← Hom.subspace_hom_app_bot φ (ι := Unit), hrel]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (baseChangeLatticeHom K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← Hom.subspace_hom_app_bot φ (ι := ι), hrel]
    have h := card_mul_baseChange_rel_bot (S := baseChangeLatticeHom K' M ι A) (HasFiniteFieldDescent.baseChangeSubmodule (Module.finBasis K (⊥ : IntermediateField K K')) A)
    rw [subspace_rank_product_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simp_all
  · simp [baseChangeLatticeHom_map, φ.app_map_eq]
  · simp [baseChangeLatticeHom_comap, φ.app_pullback_eq]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map_eq, ← Hom.subspace_hom_app_bot φ (ι := κ), hrel]
    exact card_mul_baseChange_rel_bot ((HasFiniteFieldDescent.baseChangeSubmodule b A).map t)
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := exists_matrix_image_baseChange S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map_eq]
    exact lattice_dist_lt_of_rel_sum_lt hS

namespace RankedSubspaceSystem.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : RankedSubspaceSystem.{u} K} {N N' : RankedSubspaceSystem.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subspace_hom_app_direct_sum (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.degree_direct_sum_of_generated C) = (B.app ι A).degree_direct_sum_of_generated (B.app κ C) := by
  rw [Sub.subspace_direct_sum_eq_inf_pullbacks, InfHomClass.map_inf, B.app_pullback_eq, B.app_pullback_eq, reindex_matrix_map, reindex_matrix_map,
    ← Sub.subspace_direct_sum_eq_inf_pullbacks]

theorem subspace_hom_app_indexed_product {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (Sub.indexedSubspaceProduct A) = Sub.indexedSubspaceProduct fun j => B.app ι (A j) := by
  simp [Sub.indexed_product_eq_inf_pullbacks, Function.comp_def, B.app_pullback_eq, reindex_matrix_map]

variable [Algebra.IsAlgebraic K K']

private theorem baseChange_map_rank_eq_of_regular (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      subspaceRank (M := M) ((Sub.indexedSubspaceProduct fun _ : Fin n => A).map (basisRestrictionMatrix b s)) =
        subspaceRank (M := M') ((Sub.indexedSubspaceProduct fun _ : Fin n => A').map (basisRestrictionMatrix b s))) :
    subspaceRank (M := N) ((B.app ι A).map t) = subspaceRank (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := exists_finite_intermediate_matrix t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (card_basis_index_pos b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  aesop

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => t r i) (U (a i))) =
      subspaceRank (M := M) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => t r i) (B.app Unit (U (a i)))) =
      subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => t r i) (B.app Unit (U' (a i)))) := by
  classical
  rw [iSup_column_images_eq_product_map, iSup_column_images_eq_product_map, ← B.subspace_hom_app_indexed_product, ← B.subspace_hom_app_indexed_product]
  refine baseChange_map_rank_eq_of_regular B B _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = .of fun k p => s' k p.2 :=
    ⟨fun k i => s k ((), i), rfl⟩
  rw [restrict_matrix_product_map_eq_iSup, restrict_matrix_product_map_eq_iSup]
  simp_all

/-- An isometric homomorphism between base systems lifts uniquely to an isometric homomorphism between their algebraic base changes. -/
theorem existsUnique_baseChange_hom (B' : BaseChange M' N') (ψ : M.toSubspaceSystem.Hom M'.toSubspaceSystem) (hψ : IsRankPreservingHom ψ) :
    ∃! χ : N.toSubspaceSystem.Hom N'.toSubspaceSystem, IsRankPreservingHom χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have hBaseChangeRel (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → subspaceRank C' = subspaceRank C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (baseChange_map_rank_eq_of_regular B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.subspace_hom_app_indexed_product, ← ψ.app_map_eq]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.degree_direct_sum_of_generated A₂, Matrix.fromCols t₁ t₂,
      by rw [B.subspace_hom_app_direct_sum, Sub.matrix_map_direct_sum_fromCols],
      by rw [ψ.subspace_hom_app_direct_sum, B'.subspace_hom_app_direct_sum, Sub.matrix_map_direct_sum_fromCols]⟩
  have hActionCompatibility {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, Sub.subspace_map_map_eq_mul _ _ _, Sub.subspace_map_map_eq_mul _ _ _⟩
  have hBaseChangeDense (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ valuationClosure {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    grind
  obtain ⟨χ, hχ, hHomExtendsRel⟩ := exists_isometric_hom_of_dense_rel hlg
    (fun ι _ => by simpa using hBaseChangeRel ι ⊤) hsup hActionCompatibility hBaseChangeDense
  have hHomAppComm (ι : Type) [Fintype ι] (A : M.Sub ι) :=
    hHomExtendsRel ι _ _ (hBaseChangeRel ι A)
  refine ⟨χ, ⟨hχ, hHomAppComm⟩, fun χ' ⟨hχ', hHomAppCommAlt⟩ => Hom.ext fun ι _ C => eq_of_valuation_distance_eq_zero ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valuation_distance_nonneg _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := valuation_distance_triangle (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.valuationDistance, χ'.app_map_eq, hHomAppCommAlt, ← hHomAppComm, ← χ.app_map_eq, hχ.valuationDistance, valuation_distance_comm _ C] at h₁
  linarith

theorem exists_equivariant_group_action {G : Type} [Group G] (a : SubspaceSystemAction G M) :
    ∃ b : SubspaceSystemAction G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.existsUnique_baseChange_hom B (a.hom g) (a.group_hom_is_rank_preserving g)
  choose χ hχ using fun g => (hE g).exists
  have branchPlace :=
    (hE 1).unique (hχ 1) ⟨IsRankPreservingHom.identityHom N, fun ι _ A => by rw [Hom.identity_subspace_hom_app, a.one]⟩
  have hmul (g h : G) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [Hom.subspace_hom_comp_app, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by simp_all, fun g h ι _ A => by
    simp_all⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end RankedSubspaceSystem.BaseChange
