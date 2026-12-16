module

public import Filtration.Partition.QuantileGeometry

/-! Bounds matrix-span rank loss under projection to a chain and proves equality when the input subspaces lie on the same side of every chain node. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.ChainProjection
open MetricCone MatrixFiltration SubspaceSystem.Sub RankedSubspaceSystem
universe u

variable {K : Type} [Field K] {M M' : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem boxDefect_inf_le_pow_inf w (Z U : M.Sub Unit) : localFiltrationBoxDefect w (Z ⊓ U) ≤ Z.pow ρ ⊓ localFiltrationBoxDefect w U := by
  have integerNodeProjectiveConv : localFiltrationBoxDefect w Z ≤ Z.pow ρ := by
    have := matrix_map_pow_le (M := M.toSubspaceSystem) (Matrix.of fun i (_ : Unit) ↦ w i) Z
    rwa [subspace_pow_unit_eq] at this
  exact le_inf ((subspace_vector_image_mono w inf_le_left).trans integerNodeProjectiveConv) (subspace_vector_image_mono w inf_le_right)

theorem pow_filtration_mean_eq_card_mul (z : M.F) : (replicateFiltration ρ z).slopeMoment = Fintype.card ρ * z.slopeMoment := by
  rw [ValuedFiltration.slope_moment_eq_integral_strict_center, ValuedFiltration.slope_moment_eq_integral_strict_center, ← integral_const_mul]
  congr 1 with a
  simp only [replicate_filtration_step, lattice_val_eq_subspace_rank, subspace_rank_pow_eq_card_mul, RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem matrixFiltration_convolve_step_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (z : M.F) y β b :
    (matrixFiltrationObj statusFlagWeight (fun i ↦ z ⊞₂ y i) β).step b ≤ (replicateFiltration ρ z ⊞₂ matrixFiltrationObj statusFlagWeight y β).step b := by
  rw [matrixFiltrationObj_step]
  refine matrixSpanSubspace_le_of_forall fun i ↦ ?_
  rw [ValuedFiltration.filtration_box_step, ValuedFiltration.filtration_box_step]
  refine le_iInf₂ fun b' hb' ↦ ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (subspace_vector_image_mono _ (iInf₂_le _ hc)).trans ?_
  show map _ (⨆ a, _) ≤ _
  rw [matrix_map_iSup]
  refine iSup_le fun a ↦ le_iSup_of_le a ((boxDefect_inf_le_pow_inf _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [matrixFiltrationObj_step]
  convert boxDefect_le_matrixSpanSubspace v (fun k ↦ (y k).step (b' - a - β k)) i using 3
  ring

private theorem chainProj_sup_le_of_comparable {ι} [Fintype ι] (C : M.FiniteSubspaceChain) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) T :
    C.associatedGradedSubspace ι (S ⊔ T) ≤ C.associatedGradedSubspace ι S ⊔ C.associatedGradedSubspace ι T := by
  have gradedSlice : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
  refine le_of_le_of_eq ?_ (CompleteRelativeRankSystem.ranked_lift_sup _ _).symm
  refine subspace_le_iff_coe_le.2 fun x hx ↦ ?_
  have := fun j ↦ Submodule.mem_sup.1 (subspace_le_iff_coe_le.1 (gradedSlice j) ((C.mem_lift_graded_subspace_iff _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p ↦ a p.2.2 p.1, (C.mem_lift_graded_subspace_iff S _).2 ha,
    fun p ↦ b p.2.2 p.1, (C.mem_lift_graded_subspace_iff T _).2 hb, funext fun p ↦ ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

omit [Fintype κ] in
theorem matrixSpan_subspaceMap_le (d : RankPreservingSubspaceMorphism M M') U :
    matrixSpanSubspace v (fun i ↦ d.gradedTarget Unit (U i)) ≤ d.gradedTarget ρ (matrixSpanSubspace v U) :=
  matrixSpanSubspace_le_of_forall fun i ↦ (d.map_le _ (U i)).trans ((d.gradedTarget ρ).mono (boxDefect_le_matrixSpanSubspace v U i))

omit [Fintype κ] in
theorem rank_matrixSpan_subspaceMap_le (d : RankPreservingSubspaceMorphism M M') U :
    subspaceRank (matrixSpanSubspace v fun i ↦ d.gradedTarget Unit (U i)) ≤ subspaceRank (matrixSpanSubspace v U) :=
  (MatrixFiltration.subspace_rank_mono (matrixSpan_subspaceMap_le d U)).trans_eq (d.preserves_subspace_rank ρ _)

theorem chainProj_map_le_of_comparable {ι : Type} [Fintype ι] (C : M.FiniteSubspaceChain) {t : Matrix ρ ι K}
    (exists_output_row_eq_input : ∀ N : RankedSubspaceSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.associatedGradedSubspace ρ (S.map t) ≤ (C.associatedGradedSubspace ι S).map t := by
  have hChainProjPreservesRank : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), subspaceRank (C.associatedGradedSubspace μ
      A) = subspaceRank A := fun A ↦ C.inducedRankedMorphism.preserves_subspace_rank _ A
  have pullback_limit_eq_of_eq_seq : ∀ {N : RankedSubspaceSystem.{u} K} {A B : N.Sub ρ}, A ≤ B → subspaceRank B ≤ subspaceRank A → A = B :=
    fun l e ↦ eq_of_le_of_not_lt l fun hlt ↦ (strictMono_subspace_rank hlt).not_ge e
  have ker : ∀ N : RankedSubspaceSystem.{u} K,
      subspaceRank ((⊥ : N.Sub ρ).pullbackTensorValuation t) = Fintype.card ι * N.totalValuation - Fintype.card ρ * N.totalValuation := by
    intro N
    have := rank_eq_matrix_image_add_kernel t (⊤ : N.Sub ι)
    rw [exists_output_row_eq_input N, top_inf_eq, rank_top_eq_card_mul_system_rank, rank_top_eq_card_mul_system_rank] at this
    linarith
  have hbot := (pullback_limit_eq_of_eq_seq bot_le (by rw [hChainProjPreservesRank, subspace_rank_bot, subspace_rank_bot])).symm
  have hTotalValuationComparison : C.gradedTarget.totalValuation = M.totalValuation := by rw [RankedSubspaceSystem.totalValuation, ← C.inducedRankedMorphism.image_top_eq_top Unit]; exact hChainProjPreservesRank _
  have hY := pullback_map_eq_sup_ker t S
  have hMapComapMapEq : ((S.map t).pullbackTensorValuation t).map t = S.map t := by rw [map_pullback_eq_range_inf, exists_output_row_eq_input M, top_inf_eq]
  have hRankPreimage := rank_eq_matrix_image_add_kernel t ((S.map t).pullbackTensorValuation t)
  rw [hMapComapMapEq, inf_eq_right.2 (le_sup_right.trans hY.ge)] at hRankPreimage
  have hRankProjPreimage := rank_eq_matrix_image_add_kernel t (C.associatedGradedSubspace ι ((S.map t).pullbackTensorValuation t))
  have hi : subspaceRank (C.associatedGradedSubspace ι ((S.map t).pullbackTensorValuation t) ⊓ pullbackTensorValuation t ⊥) ≤ subspaceRank ((⊥ : C.gradedTarget.Sub ρ).pullbackTensorValuation t) :=
    MatrixFiltration.subspace_rank_mono inf_le_right
  rw [ker, hTotalValuationComparison, ← ker M] at hi
  have hle :=
    (C.graded_subspace_map_le t _).trans_eq (by rw [hMapComapMapEq])
  rw [← pullback_limit_eq_of_eq_seq hle (by rw [hChainProjPreservesRank] at hRankProjPreimage ⊢; linarith), hY]
  have hK : C.associatedGradedSubspace ι ((⊥ : M.Sub ρ).pullbackTensorValuation t) ≤ (⊥ : C.gradedTarget.Sub ρ).pullbackTensorValuation t := by
    simpa [hbot] using C.graded_subspace_comap_le t (⊥ : M.Sub ρ)
  refine (subspace_map_mono t (chainProj_sup_le_of_comparable C h _)).trans ?_
  rw [subspace_map_sup]
  exact sup_le le_rfl ((subspace_map_mono t hK).trans ((matrix_map_comap_le t ⊥).trans bot_le))

open Matrix in
/-- Chain projection preserves matrix-span rank when all input subspaces lie on the same side of every chain node. -/
theorem rank_matrixSpan_chainProj_eq [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) = subspaceRank (matrixSpanSubspace v U) := by
  refine le_antisymm (rank_matrixSpan_subspaceMap_le C.inducedRankedMorphism U) ?_
  have hSpanningFamily : ∀ {N : RankedSubspaceSystem.{u} K} (W : κ → N.Sub Unit),
      matrixSpanSubspace v W = (indexedSubspaceProduct W).map (of fun k (p : Unit × κ) ↦ (v k p.2 : K)) :=
    fun W ↦ iSup_column_images_eq_product_map (of fun k i ↦ (v k i : K)) W
  have exists_output_row_eq_input : ∀ N : RankedSubspaceSystem.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (of fun k (p : Unit × κ) ↦ (v k p.2 :
          K)) = ⊤ := fun N ↦ by
    convert matrixSpanSubspace_top_of_stdCols (M := N) statusFlagWeight using 1
    rw [hSpanningFamily]
    exact congrArg _ indexed_subspace_product_top.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ indexedSubspaceProduct U ∨ indexedSubspaceProduct U ≤ (C.c j).pow (Unit ×
      κ) := fun j ↦
    (h j).imp (fun hj x hx ↦ mem_indexed_subspace_product.2 fun i ↦ hj i (mem_subspace_coordinate_power.1 hx ((), i)))
      (fun hj x hx ↦ mem_subspace_coordinate_power.2 fun p ↦ hj p.2 (mem_indexed_subspace_product.1 hx p.2))
  have hpi : C.associatedGradedSubspace (Unit × κ) (indexedSubspaceProduct U) ≤ indexedSubspaceProduct fun i ↦ C.associatedGradedSubspace Unit (U i) := by
    rw [indexed_product_eq_inf_pullbacks (fun i ↦ C.associatedGradedSubspace Unit (U i))]
    refine Finset.le_inf fun i _ ↦ ((C.associatedGradedSubspace _).mono ?_).trans (C.graded_subspace_comap_le _ _)
    exact (indexed_product_eq_inf_pullbacks U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [hSpanningFamily, hSpanningFamily]
  exact (C.inducedRankedMorphism.preserves_subspace_rank ρ _).symm.le.trans
    ((MatrixFiltration.subspace_rank_mono (chainProj_map_le_of_comparable C exists_output_row_eq_input hcomp)).trans
      (MatrixFiltration.subspace_rank_mono (subspace_map_mono _ hpi)))

open Finset in
/-- Upper bound on rank loss under chain projection when input subspaces lie in a comparable interval. -/
theorem rank_matrixSpan_sub_chainProj_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) ≤ Fintype.card κ * (subspaceRank A - subspaceRank B) := by
  have hconst := rank_matrixSpan_chainProj_eq (v := v) statusFlagWeight C (U := fun _ : κ ↦ B)
    fun j ↦ (h j).imp (fun l _ ↦ l) (fun l _ ↦ l)
  have hsum := sum_le_card_nsmul univ (fun i ↦ subspaceRank (U i) - subspaceRank B) _
    fun i _ ↦ sub_le_sub_right (MatrixFiltration.subspace_rank_mono (hA i)) _
  rw [card_univ, nsmul_eq_mul] at hsum
  linarith [rank_matrixSpan_sub_le_of_le v U (fun _ ↦ B) hB,
    MatrixFiltration.subspace_rank_mono (matrixSpanSubspace_mono v fun i ↦ (C.associatedGradedSubspace Unit).mono (hB i))]

end Shukta.ChainProjection
