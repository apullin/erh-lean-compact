module

public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.Elimination.LocalMatrixDefects

/-! Defines pivot elimination derivations that track adelic matrix defects, dual scores, and weighted rank entropy. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ArithmeticShukta
namespace SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem subspace_ext_mem {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := SubspaceSystem.Sub.ext h

omit [Fintype κ] in
theorem action_reindexingPermutationMatrix (e : ι ≃ κ) x : generated_subspace_action A.M.W (reindexingPermutationMatrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [generated_subspace_action_apply, reindexingPermutationMatrix, ← Equiv.eq_symm_apply]

theorem action_leftBlockProjectionMatrix x : generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [generated_subspace_action_apply, castIntMatrix, leftBlockProjectionMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix x : generated_subspace_action A.M.W (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [generated_subspace_action_apply, castIntMatrix, rightBlockInclusionMatrix]

theorem mem_subspace_bot_iff {x} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_shuktaSubspaceDirectSum_iff {S} {T} {x : ι ⊕ κ → A.M.W} :
    x ∈ (shuktaSubspaceDirectSum S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindexShuktaSubspace_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexShuktaSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  refine ⟨?_, fun h ↦ ⟨x ∘ e, h, by rw [action_reindexingPermutationMatrix]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [action_reindexingPermutationMatrix, Function.comp_def] using hy

theorem mem_flat_iff {S} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_rightBlockInclusionMatrix]

theorem mem_leftProjectionSubspace_iff {S : A.M.Sub (ι ⊕ κ)} {x} : x ∈ (leftProjectionSubspace S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨_, hz, by rw [action_leftBlockProjectionMatrix (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, action_leftBlockProjectionMatrix (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem mem_iInf_subspace_iff {B : κ → A.M.Sub ι} {x} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toSubspaceSystem.iInf_mem_subspace_system fun j ↦ (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j ↦ (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD ↦ (le_iInf fun j ↦ hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (PolynomialFiltrations.coordinateProduct U).1 ↔ ∀ j, (fun _ : Unit ↦ x j) ∈ (U j).1 := by
  classical
  rw [PolynomialFiltrations.coordinateProduct, mem_iInf_subspace_iff]; refine forall_congr' fun j ↦ ?_
  change generated_subspace_action A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [generated_subspace_action]

theorem mem_repeatShuktaSubspace_iff {n} {S} {x : ι × Fin n → A.M.W} :
    x ∈ (repeatShuktaSubspace n S).1 ↔ ∀ j, (fun i ↦ x (i, j)) ∈ S.1 := SubspaceSystem.Sub.mem_indexed_subspace_product

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem reindexShuktaSubspace_refl : reindexShuktaSubspace (Equiv.refl ι) S = S := subspace_ext_mem fun x ↦ by rw [mem_reindexShuktaSubspace_iff]; rfl

theorem reindexShuktaSubspace_trans e (f : κ ≃ μ) : reindexShuktaSubspace (e.trans f) S = reindexShuktaSubspace f (reindexShuktaSubspace e S) := subspace_ext_mem fun x ↦ by rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]; rfl

theorem reindexShuktaSubspace_symm_eq {e : ι ≃ κ} (h : reindexShuktaSubspace e S = T) : reindexShuktaSubspace e.symm T = S := by
  subst h
  exact subspace_ext_mem fun x ↦ by
    rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem reindex_direct_sum_sumCongr {ι' κ'} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    reindexShuktaSubspace (e.sumCongr f) (shuktaSubspaceDirectSum S T) = shuktaSubspaceDirectSum (reindexShuktaSubspace e S) (reindexShuktaSubspace f T) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]
  rfl

theorem reindex_direct_sum_comm : reindexShuktaSubspace (Equiv.sumComm ι κ) (shuktaSubspaceDirectSum S T) = shuktaSubspaceDirectSum T S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
  exact and_comm

theorem reindex_direct_sum_assoc : reindexShuktaSubspace (Equiv.sumAssoc ι κ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) = shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, and_assoc]
  rfl

/-- Involution swapping the first two summands of ι ⊕ (κ ⊕ μ). -/
def sumSwapLeftEquiv (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem reindex_direct_sum_swap_left : reindexShuktaSubspace (sumSwapLeftEquiv ι κ μ) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) = shuktaSubspaceDirectSum T (shuktaSubspaceDirectSum S V) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
  exact and_left_comm

theorem reindex_direct_sum_empty [IsEmpty κ] : reindexShuktaSubspace (Equiv.sumEmpty ι κ) (shuktaSubspaceDirectSum S T) = S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k ↦ isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem subspace_eq_of_isEmpty_index [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := subspace_ext_mem fun x ↦ by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

open PolynomialFiltrations in
theorem box_subspace_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    coordinateProduct (Sum.elim U U') = shuktaSubspaceDirectSum (coordinateProduct U) (coordinateProduct U') := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff, mem_shuktaSubspaceDirectSum_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]
  rfl

theorem reindex_box_subspace_eq (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : reindexShuktaSubspace e (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct (U ∘ e.symm) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_coordinate_product_iff, mem_coordinate_product_iff]
  exact ⟨fun h k ↦ by simpa using h (e.symm k), fun h i ↦ by simpa using h (e i)⟩

theorem coordinate_product_unit_const (U : A.M.Sub Unit) : PolynomialFiltrations.coordinateProduct (fun _ : Unit ↦ U) = U := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem coordinate_product_bot : PolynomialFiltrations.coordinateProduct (fun _ : ι ↦ (⊥ : A.M.Sub Unit)) = ⊥ := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff, mem_subspace_bot_iff]
  exact ⟨fun h ↦ funext fun i ↦ congrFun (mem_subspace_bot_iff.1 (h i)) (), by rintro rfl j; exact mem_subspace_bot_iff.2 rfl⟩

/-- Equivalence identifying ι ⊕ (ι × Fin n) with ι × Fin (n + 1). -/
def sumProdFinSuccEquiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i ↦ (i, 0)) fun p ↦ (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j ↦ Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem reindex_direct_sum_repeat_succ (n : ℕ) : reindexShuktaSubspace (sumProdFinSuccEquiv ι n) (shuktaSubspaceDirectSum S (repeatShuktaSubspace n S)) = repeatShuktaSubspace (n + 1) S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_repeatShuktaSubspace_iff, mem_repeatShuktaSubspace_iff, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

open Equiv in
theorem flat_reindex_sumSumSumComm : flat (reindexShuktaSubspace (sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum Q (shuktaSubspaceDirectSum V T'))) = shuktaSubspaceDirectSum (flat Q) T' := subspace_ext_mem fun x ↦ by
  rw [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_flat_iff]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ ↦ rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ ↦ rfl
  rw [h1, h2, h3]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem leftProj_reindex_sumSumSumComm : leftProjectionSubspace (reindexShuktaSubspace (Equiv.sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum Q (shuktaSubspaceDirectSum V T'))) = shuktaSubspaceDirectSum (leftProjectionSubspace Q) V := subspace_ext_mem fun x ↦ by
  rw [mem_leftProjectionSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_leftProjectionSubspace_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, statusFlagWeight⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact statusFlagWeight
    · convert T'.1.zero_mem using 1
      funext n; rfl

open Matrix in
omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem leftBlockProj_sum_eq_submatrix_blocks : leftBlockProjectionMatrix (ι ⊕ μ) (κ ⊕ ν) = (fromBlocks (leftBlockProjectionMatrix ι κ) 0 0 (leftBlockProjectionMatrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [leftBlockProjectionMatrix, fromBlocks, submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

open Matrix in
theorem leftBlockProj_mul_fromRows_one [DecidableEq ι] (t : Matrix κ ι ℤ) :
    leftBlockProjectionMatrix κ ι * fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [mul_apply, leftBlockProjectionMatrix, fromRows_apply_inl]

end SubspaceAlgebra
end ArithmeticShukta
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
variable (A : ArithmeticShukta)

open Classical in
/-- Codimension-one integer matrix eliminating the pivot coordinate e none using row weights -v. -/
def pivotEliminationMatrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k ↦ (e.symm k).elim (-v j) fun j' ↦ if j = j' then 1 else 0

open Classical Real RankedSubspaceSystem in
/-- Inductive derivation tracking adelic matrix defects and dual scores under pivot eliminations. -/
inductive EliminationDerivation : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : EliminationDerivation ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      EliminationDerivation ι' (integerMatrixSubspaceImage (pivotEliminationMatrix e v) S) (fun j ↦ a (e (some j)))
        (fun j ↦ c (e (some j)) + if v j = 0 then 0 else 1) X y →
      EliminationDerivation ι S a c (A.matrixDefectLogSumENNReal (pivotEliminationMatrix e v) S + X)
        (y + a (e none) * (subspaceRank S - subspaceRank (integerMatrixSubspaceImage (pivotEliminationMatrix e v) S)) - log (1 + c (e none)))

/-- Sum over coordinates of a_j * rank(U_j) plus the binary entropy of rank(U_j). -/
def weightedRankEntropySum {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) :=
  ∑ j, (a j * RankedSubspaceSystem.subspaceRank (U j) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

open EliminationEntropyBound Matrix in
private theorem pivotEliminationMatrix_isSplitCodimOne [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    IsSplitCodimOne (pivotEliminationMatrix e v) (optionSomeInclusionMatrix e) (optionPivotVec e v) (optionNoneProjMatrix e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [mul_apply, pivotEliminationMatrix, optionSomeInclusionMatrix, one_apply, ← e.sum_comp]
  · simp [mul_apply, pivotEliminationMatrix, colVecMatrix, optionPivotVec, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [mul_apply, pivotEliminationMatrix, optionSomeInclusionMatrix, colVecMatrix, optionPivotVec, optionNoneProjMatrix,
        one_apply]

open EliminationEntropyBound in
private theorem EliminationDerivation.unfold (h : A.EliminationDerivation ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      EliminationChainWitness S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ ↦ S, 0, EliminationChainWitness.elimChainWitness_empty S a c⟩
  | step e v S a c X y statusFlagWeight _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, EliminationChainWitness.elimChainWitness_step e (pivotEliminationMatrix_isSplitCodimOne e v) statusFlagWeight hT⟩

theorem EliminationDerivation.elim_defect_add_score_le_entropy {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (h : A.EliminationDerivation ι (PolynomialFiltrations.coordinateProduct U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weightedRankEntropySum U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.elim_defect_add_score_le_entropy hU

omit [Fintype ι] in
private theorem mul_reindexingPermutationMatrix_eq {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexingPermutationMatrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, reindexingPermutationMatrix]

open RankedSubspaceSystem in
private theorem rank_reindexShuktaSubspace (e : ι ≃ κ) (S : A.M.Sub ι) : subspaceRank (reindexShuktaSubspace e S) = subspaceRank S := by
  refine le_antisymm (subspace_rank_matrix_map_le _ _) ?_
  simpa only [SubspaceAlgebra.reindexShuktaSubspace_symm_eq rfl] using subspace_rank_matrix_map_le (reindexingPermutationMatrix ℚ e.symm) (reindexShuktaSubspace e S)

theorem EliminationDerivation.reindexShuktaSubspace (h : A.EliminationDerivation ι S a c X y) (e : ι ≃ κ) :
    A.EliminationDerivation κ (reindexShuktaSubspace e S) (fun k ↦ a (e.symm k)) (fun k ↦ c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact EliminationDerivation.nil κ _ _ _
  | step p v S a c X y statusFlagWeight hX =>
    have h₁ : integerMatrixSubspaceImage (pivotEliminationMatrix (p.trans e) v) (reindexShuktaSubspace e S) = integerMatrixSubspaceImage (pivotEliminationMatrix p v) S := by
      simp only [integerMatrixSubspaceImage, reindexShuktaSubspace, SubspaceSystem.Sub.subspace_map_map_eq_mul]
      congr 1
      rw [mul_reindexingPermutationMatrix_eq]
      ext j k
      simp [castIntMatrix, pivotEliminationMatrix]
    have h₂ : A.matrixDefectLogSumENNReal (pivotEliminationMatrix (p.trans e) v) (reindexShuktaSubspace e S) = A.matrixDefectLogSumENNReal (pivotEliminationMatrix p v) S := by
      simp only [matrixDefectLogSumENNReal]
      congr 1
      funext ℓ
      rw [← A.localMatrixDefect_submatrix_reindex ℓ e (Equiv.refl _) (pivotEliminationMatrix p v) S]
      rfl
    have := EliminationDerivation.step (p.trans e) v (reindexShuktaSubspace e S) (fun k ↦ a (e.symm k)) (fun k ↦ c (e.symm k)) X y
      (by simpa using statusFlagWeight) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, rank_reindexShuktaSubspace] at this
    simpa using this

theorem EliminationDerivation.shift (h : A.EliminationDerivation ι S a c X y) (α : ℝ) :
    A.EliminationDerivation ι S (fun j ↦ a j + α) c X (y + α * RankedSubspaceSystem.subspaceRank S) := by
  induction h with
  | nil ι S a c =>
    rw [SubspaceAlgebra.subspace_eq_of_isEmpty_index S ⊥, RankedSubspaceSystem.subspace_rank_bot, mul_zero, add_zero]
    exact EliminationDerivation.nil ι _ _ _
  | step e v S a c X y statusFlagWeight _ ih =>
    convert EliminationDerivation.step e v S (fun j ↦ a j + α) c X _ (fun j hj ↦ by linarith [statusFlagWeight j hj]) ih
      using 1
    ring

open Real in
private theorem log_one_add_sum_le_add_log m n :
    log (1 + (m + n : ℕ)) ≤ log (1 + m) + log (1 + n) := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem EliminationDerivation.proj_plane_norm_sq_ineq (h : A.EliminationDerivation ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.EliminationDerivation ι S a (fun j ↦ c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, EliminationDerivation.nil ι _ _ _⟩
  | step e v S a c X y statusFlagWeight _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j ↦ c' (e (some j))
    refine ⟨_, ?_, EliminationDerivation.step e v S a (fun j ↦ c j + c' j) X y' statusFlagWeight ?_⟩
    · have := log_one_add_sum_le_add_log (c (e none)) (c' (e none))
      rw [EliminationEntropyBound.sum_option_equiv_split e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end ArithmeticShukta
end Shukta
end
end
end
