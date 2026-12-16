module

public import Valuation.Local.PrimePlaceData
import ShuktaDegree.LatticeDegrees
import RankedSubspace.ConstraintRealization

/-! Composes prime localization with residue-field reduction to construct Shukta reduction data over the prime field. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space

namespace SaturatedSubspaceEmbedding
variable {M : RankedSubspaceSystem.{0} ℚ} {T} (b : SaturatedSubspaceEmbedding M T) {K : Type} [Field K] (r : T.SubspaceReduction K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Composition of prime localization with the residue-field reduction order homomorphism. -/
private def reducedSubspaceHom : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.localSubspaceOrderHom

private theorem stepBoxUnion_mem_sublattice S : b.localSubspaceOrderHom S ∈ T.C ι := (b.pure S).1.1
private theorem local_lift_le_base_pow S : b.localSubspaceOrderHom S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem reducedSubspaceHom_preserves_rank (S : M.Sub ι) : RankedSubspaceSystem.subspaceRank (b.reducedSubspaceHom r S) = RankedSubspaceSystem.subspaceRank S :=
  (r.reduce_preserves_rank _ (b.stepBoxUnion_mem_sublattice S) (b.local_lift_le_base_pow S)).trans (b.pure S).2

private theorem reduction_preserves_direct_sum S (S' : M.Sub κ) :
    b.reducedSubspaceHom r (S.degree_direct_sum_of_generated S' : M.Sub (ι ⊕ κ)) = (b.reducedSubspaceHom r S).degree_direct_sum_of_generated (b.reducedSubspaceHom r S') := by
  show r.ρ (b.localSubspaceOrderHom _) = (r.ρ (b.localSubspaceOrderHom S)).degree_direct_sum_of_generated (r.ρ (b.localSubspaceOrderHom S'))
  rw [b.degree_direct_sum_of_generated, r.reduce_direct_sum _ (b.stepBoxUnion_mem_sublattice S) (b.local_lift_le_base_pow S) _ (b.stepBoxUnion_mem_sublattice S') (b.local_lift_le_base_pow S')]

private theorem reduction_map_le_and_defect_le (t : Matrix κ ι ℤ) S :
    (b.reducedSubspaceHom r S).map (castIntMatrix K t) ≤ b.reducedSubspaceHom r (S.map (castIntMatrix ℚ t)) ∧
    r.M.rel (b.reducedSubspaceHom r (S.map (castIntMatrix ℚ t))) ((b.reducedSubspaceHom r S).map (castIntMatrix K t)) ≤
      T.rel (b.localSubspaceOrderHom (S.map (castIntMatrix ℚ t))) ((b.localSubspaceOrderHom S).map t) := by
  show (r.ρ (b.localSubspaceOrderHom S)).map _ ≤ r.ρ (b.localSubspaceOrderHom _) ∧ r.M.rel (r.ρ (b.localSubspaceOrderHom _)) ((r.ρ (b.localSubspaceOrderHom S)).map _) ≤ _
  rw [← r.reduce_matrix_map t _ (b.stepBoxUnion_mem_sublattice S) (b.local_lift_le_base_pow S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.reduced_rel_eq_rel_truncate (b.stepBoxUnion_mem_sublattice _) (b.local_lift_le_base_pow _) (T.map_mem_closed t _ (b.stepBoxUnion_mem_sublattice S)) ((b.map t S).trans (b.local_lift_le_base_pow _))]
  exact RelativeRankSubspaceSystem.rel_le_rel_of_right_ge _ _ le_sup_left

open RankedSubspaceSystem in
private theorem reducedSubspaceHom_inf_rank_of_sup {S S' : M.Sub ι} (h : b.localSubspaceOrderHom (S ⊔ S') = b.localSubspaceOrderHom S ⊔ b.localSubspaceOrderHom S') :
    subspaceRank (b.reducedSubspaceHom r S ⊓ b.reducedSubspaceHom r S') = subspaceRank (S ⊓ S') := by
  have e : b.reducedSubspaceHom r S ⊔ b.reducedSubspaceHom r S' = b.reducedSubspaceHom r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.localSubspaceOrderHom _)
    rw [h, r.reduce_sup_of_bounded_closed _ (b.stepBoxUnion_mem_sublattice S) (b.local_lift_le_base_pow S) _ (b.stepBoxUnion_mem_sublattice S') (b.local_lift_le_base_pow S')]
  have h1 := subspace_rank_modular (b.reducedSubspaceHom r S) (b.reducedSubspaceHom r S')
  have h2 := subspace_rank_modular S S'
  rw [e, b.reducedSubspaceHom_preserves_rank r, b.reducedSubspaceHom_preserves_rank r, b.reducedSubspaceHom_preserves_rank r] at h1
  linarith

open SubspaceSystem in
private theorem reduced_int_comb_rank_eq_local_rank (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    RankedSubspaceSystem.subspaceRank (M := r.M) (⨆ i, Sub.localFiltrationBoxDefect (fun j ↦ castIntMatrix K v j i) (b.reducedSubspaceHom r (U i))) =
      T.endomorphismRank (Sub.matrixSupSubspace v fun i ↦ b.localSubspaceOrderHom (U i)) := by
  have hV : ∀ i, b.localSubspaceOrderHom (U i) ∈ T.C Unit ∧ b.localSubspaceOrderHom (U i) ≤ T.o.pow Unit := fun i ↦ ⟨b.stepBoxUnion_mem_sublattice _, b.local_lift_le_base_pow _⟩
  have hs : Sub.matrixSupSubspace v (fun i ↦ b.localSubspaceOrderHom (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ ↦ (b.map (Matrix.of fun j _ ↦ v j i) (U i)).trans (b.local_lift_le_base_pow _)
  rw [← r.reduce_preserves_rank _ (T.matrixSup_mem_closed v fun i ↦ (hV i).1) hs, r.reduce_matrix_sup_subspace v hV, Sub.matrixSupSubspace,
    Finset.sup_univ_eq_iSup]
  rfl

end SaturatedSubspaceEmbedding

namespace ShuktaConstructionData.PrimeLocalData
variable {Z : ShuktaConstructionData} {P} [hP : Fact P.Prime] (D : Z.PrimeLocalData P) (r : D.R.T.SubspaceReduction (ZMod P))

open RankedSubspaceSystem in
private theorem filteredReductionHom_of_zmod_red {a : SubspaceSystemAction (finiteRenamingGroup RichIndex) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.localizationMorphism.reducedSubspaceHom r S) = D.localizationMorphism.reducedSubspaceHom r ((Z.toFilteredSubspaceSystem2.act.hom g).app Unit S)) :
    Z.toFilteredSubspaceSystem2.FilteredReductionHom r.M (D.localizationMorphism.reducedSubspaceHom r) a where
  subspaceRank := D.localizationMorphism.reducedSubspaceHom_preserves_rank r
  top := by
    show r.ρ (D.localizationMorphism.localSubspaceOrderHom (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.localizationMorphism.local_subspace_map_top Z.toFilteredSubspaceSystem2.mass, r.reduce_base_pow_eq_top]
  act := ha
  pair x x' hx hx' c c' := by
    rw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
    exact D.localizationMorphism.reducedSubspaceHom_inf_rank_of_sup r (D.loc_step_sup_exact Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, castIntMatrix (ZMod P) w = v :=
      ⟨Matrix.of fun i j ↦ (v i j).cast, by ext i j; simp [castIntMatrix]⟩
    have e1 : ∀ i, D.localizationMorphism.localSubspaceOrderHom ((Z.F (cp.pow (x i))).step (a' i)) = D.R.upperRayWithBot _ _ :=
      fun i ↦ D.loc_step_eq_limit _ _ (cp.hasFiniteSupport_replication_pow (h i)).1
    have e2 : ∀ i, D.localizationMorphism.localSubspaceOrderHom ((Z.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a' i)) = D.R.upperRayWithBot _ _ :=
      fun i ↦ D.loc_step_eq_limit _ _ (cp.hasFiniteSupport_replication_pow (h i)).2
    have hIntersectionComparison := D.localizationMorphism.reduced_int_comb_rank_eq_local_rank r w fun i ↦ (Z.F (cp.pow (x i))).step (a' i)
    have hComplementaryIdentity := D.localizationMorphism.reduced_int_comb_rank_eq_local_rank r w fun i ↦ (Z.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at hIntersectionComparison hComplementaryIdentity
    exact hIntersectionComparison.trans ((D.prime_local_rank_power_invariant Fact.out cp w x a' h).trans hComplementaryIdentity.symm)

/-- Produces ShuktaReductionData over ZMod P from prime-local realization data at P. -/
theorem nonempty_zmod_reduction_data : Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_zmod_reduction P (D.has_prime_shift_action Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.exists_equivariant_group_action ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.localizationMorphism.reducedSubspaceHom r S) = D.localizationMorphism.reducedSubspaceHom r ((Z.toFilteredSubspaceSystem2.act.hom g).app ι S) :=
    fun g ι _ S ↦ (ha g ι _ (D.localizationMorphism.stepBoxUnion_mem_sublattice S) (D.localizationMorphism.local_lift_le_base_pow S)).trans
      (congrArg r.ρ (D.exists_equivariant_local_action Fact.out g S))
  have hc := D.filteredReductionHom_of_zmod_red r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.shukta_witness_of_extremal_flat, D.localizationMorphism.reducedSubspaceHom r, D.localizationMorphism.reducedSubspaceHom_preserves_rank r, fun _ _ _ ↦ rfl, fun g ι _ S ↦ (hact g ι S).symm,
    D.localizationMorphism.reduction_preserves_direct_sum r, D.localizationMorphism.reduction_map_le_and_defect_le r⟩⟩
end ShuktaConstructionData.PrimeLocalData

end Shukta
