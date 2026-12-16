module

public import Shukta.Filtration.Partition.QuantileGeometry

/-! Bounds matrix-span rank loss under projection to a chain and proves equality when the input subspaces lie on the same side of every chain node. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.ChainProjection
open MetricCone MatrixFiltration SubspaceSystem.Sub RankedSubspaceSystem
universe u

variable {K : Type} [Field K] {M M' : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem pow_filtration_mean_eq_card_mul (z : M.F) : (replicateFiltration ρ z).slopeMoment = Fintype.card ρ * z.slopeMoment := by
  simp [ValuedFiltration.slopeMoment, EndomorphismRankCalculus.replicate_filtration_slope_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

theorem matrixFiltration_convolve_step_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (z : M.F) y β b :
    (matrixFiltrationObj statusFlagWeight (fun i ↦ z ⊞₂ y i) β).step b ≤ (replicateFiltration ρ z ⊞₂ matrixFiltrationObj statusFlagWeight y β).step b := by
  simp only [matrixFiltrationObj_step, ValuedFiltration.filtration_box_step, replicate_filtration_step]
  refine matrixSpanSubspace_le_of_forall fun i ↦ le_iInf₂ fun b' hb' ↦ ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (subspace_vector_image_mono _ (iInf₂_le _ hc)).trans ?_
  rw [localFiltrationBoxDefect, matrix_map_iSup]
  refine iSup_le fun a ↦ le_iSup_of_le a ((matrix_map_inf_le _ _ _).trans (inf_le_inf ?_ ?_))
  · nth_rw 1 [← subspace_pow_unit_eq (z.step a)]
    exact matrix_map_pow_le _ _
  · rw [sub_right_comm b']
    exact boxDefect_le_matrixSpanSubspace v (fun k ↦ (y k).step (b' - a - β k)) i

omit [Fintype κ] in
theorem rank_matrixSpan_subspaceMap_le (d : RankPreservingSubspaceMorphism M M') U :
    subspaceRank (matrixSpanSubspace v fun i ↦ d.gradedTarget Unit (U i)) ≤ subspaceRank (matrixSpanSubspace v U) :=
  (strictMono_subspace_rank.monotone (matrixSpanSubspace_le_of_forall fun i ↦
    (d.map_le _ (U i)).trans ((d.gradedTarget ρ).mono (boxDefect_le_matrixSpanSubspace v U i)))).trans_eq
    (d.preserves_subspace_rank ρ _)

open Matrix in
/-- Chain projection preserves matrix-span rank when all input subspaces lie on the same side of every chain node. -/
theorem rank_matrixSpan_chainProj_eq [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) = subspaceRank (matrixSpanSubspace v U) := by
  refine le_antisymm (rank_matrixSpan_subspaceMap_le C.inducedRankedMorphism U) ?_
  classical
  choose f hf using statusFlagWeight
  let t := of fun j (p : Unit × κ) ↦ (v j p.2 : K)
  let S := indexedSubspaceProduct U
  -- The standard basis columns give the matrix a right inverse.
  have ht : t * (1 : Matrix (Unit × κ) (Unit × κ) K).submatrix (Equiv.refl _) (fun j ↦ ((), f j)) = 1 := by
    rw [mul_submatrix_one (Equiv.refl _)]
    ext i j
    simp [t, hf, Matrix.one_apply]
  have hcomp j : (C.c j).pow _ ≤ S ∨ S ≤ (C.c j).pow _ := by
    have hp : (C.c j).pow _ = indexedSubspaceProduct fun _ : κ ↦ C.c j := by
      ext
      simp only [mem_subspace_coordinate_power, mem_indexed_subspace_product]
      exact ⟨fun hp i ↦ hp ((), i), fun hp p ↦ hp p.2⟩
    rw [hp]
    exact (h j).imp indexed_subspace_product_mono indexed_subspace_product_mono
  rw [← C.inducedRankedMorphism.preserves_subspace_rank ρ (matrixSpanSubspace v U)]
  simp only [matrixSpanSubspace_eq_matrixSup, subspace_restrict_le]
  refine strictMono_subspace_rank.monotone ((?_ : _ ≤ (C.associatedGradedSubspace _ S).map t).trans
    (subspace_map_mono t ?_))
  · refine CompleteRelativeRankSystem.ranked_lift_le_iff.1 ?_
    erw [CompleteRelativeRankSystem.ranked_lift_matrix_map]
    refine le_sup_of_le_left fun x hx ↦ ?_
    -- Comparability lets us lift the intersection in each graded slice.
    have hs j (B : M.Sub Unit) :
        S.map t ⊓ (C.c j).pow ρ ⊔ B.pow ρ ≤ (S ⊓ (C.c j).pow _ ⊔ B.pow _).map t := by
      rw [subspace_map_sup, matrix_map_pow_of_right_inverse ht]
      refine sup_le_sup_right ?_ _
      rcases hcomp j with hj | hj
      · rw [inf_eq_right.2 hj, matrix_map_pow_of_right_inverse ht]
        exact inf_le_right
      · rw [inf_eq_left.2 hj]
        exact inf_le_left
    choose y hy he using fun j : Fin C.n ↦ mem_subspace_map.1
      (hs j.castSucc (C.c j.succ) ((C.mem_lift_graded_subspace_iff (S.map t) x).1 hx j))
    refine mem_subspace_map.2 ⟨fun p ↦ y p.2.2 p.1, (C.mem_lift_graded_subspace_iff S _).2 hy, ?_⟩
    rw [RankedSubquotientCalculus.matrix_identity_factor_action]
    exact funext fun p ↦ congrFun (he p.2.2) p.1
  · simp only [S, indexed_product_eq_inf_pullbacks]
    exact Finset.le_inf fun i hi ↦ ((C.associatedGradedSubspace _).mono (Finset.inf_le hi)).trans
      (C.graded_subspace_comap_le _ _)

open Finset in
/-- Upper bound on rank loss under chain projection when input subspaces lie in a comparable interval. -/
theorem rank_matrixSpan_sub_chainProj_le [DecidableEq ρ] (statusFlagWeight : HasStdBasisCols v) (C : M.FiniteSubspaceChain) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit (U i)) ≤ Fintype.card κ * (subspaceRank A - subspaceRank B) := by
  have hconst := rank_matrixSpan_chainProj_eq (v := v) statusFlagWeight C (U := fun _ : κ ↦ B)
    fun j ↦ (h j).imp (fun l _ ↦ l) (fun l _ ↦ l)
  have hsum := sum_le_card_nsmul univ (fun i ↦ subspaceRank (U i) - subspaceRank B) _
    fun i _ ↦ sub_le_sub_right (strictMono_subspace_rank.monotone (hA i)) _
  rw [card_univ, nsmul_eq_mul] at hsum
  linarith [rank_matrixSpan_sub_le_of_le v U (fun _ ↦ B) hB,
    strictMono_subspace_rank.monotone (matrixSpanSubspace_mono v fun i ↦ (C.associatedGradedSubspace Unit).mono (hB i))]

end Shukta.ChainProjection
