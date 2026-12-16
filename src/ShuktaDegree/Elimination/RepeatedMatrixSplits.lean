module

public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.Elimination.CertificateTransfer
public import Mathlib

/-! Uses repeated split comparisons to bound matrix gains by generating-step entropy and records these gains in the group completion. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ArithmeticShukta
namespace CertificateSubspaces
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subspace_ext_mem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubspaceSystem.Sub.ext h

omit [Fintype κ] in
theorem generated_subspace_action_apply (t : Matrix κ ι ℚ) x k : generated_subspace_action A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_subspace_map t (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (SubspaceSystem.Sub.map t S).1 ↔ ∃ y ∈ S.1, generated_subspace_action A.M.W t y = x := Iff.rfl

theorem mem_subspace_pullback t (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (SubspaceSystem.Sub.pullbackTensorValuation t S).1 ↔ generated_subspace_action A.M.W t x ∈ S.1 := Iff.rfl

theorem mem_shuktaSubspaceDirectSum_iff S S' (x : ι ⊕ κ → A.M.W) :
    x ∈ (shuktaSubspaceDirectSum S S').1 ↔ (fun i ↦ x (.inl i)) ∈ S.1 ∧ (fun k ↦ x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_indexed_subspace_product {J} [Fintype J] (S : J → A.M.Sub ι) x :
    x ∈ (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i ↦ x (i, j)) ∈ (S j).1 :=
  SubspaceSystem.Sub.mem_indexed_subspace_product

theorem mem_subspace_bot_iff x : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_reindexShuktaSubspace_iff (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (reindexShuktaSubspace e S).1 ↔ (fun i ↦ x (e i)) ∈ S.1 :=
  SubspaceDegreeConstruction.mem_reindexShuktaSubspace_iff

theorem mem_leftProjectionSubspace_iff (S : A.M.Sub (ι ⊕ κ)) x : x ∈ (leftProjectionSubspace S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 :=
  SubspaceDegreeConstruction.mem_leftProjectionSubspace_iff

theorem mem_flat_iff (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ ↦ 0) x ∈ S.1 :=
  SubspaceDegreeConstruction.mem_flat_iff

open SubspaceSystem PolynomialFiltrations in
theorem step_power_eq_projector_image (U : ι → A.M.Sub Unit) : coordinateProduct U = reindexShuktaSubspace (Equiv.uniqueProd ι Unit) (Sub.indexedSubspaceProduct U) :=
  subspace_ext_mem fun x ↦ by
    rw [SubspaceDegreeConstruction.mem_coordinate_product_iff, mem_reindexShuktaSubspace_iff, mem_indexed_subspace_product]
    simp

end CertificateSubspaces
namespace CertificateSubspaces
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def ShiftedSystemIso (S : A.M.Sub ι) (S' : A.M.Sub κ) := ∃ e : ι ≃ κ, reindexShuktaSubspace e S = S'

theorem reindex_eq_of_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i ↦ x (e i)) ∈ S.1 ↔ x ∈ S'.1) : reindexShuktaSubspace e S = S' := by
  refine subspace_ext_mem fun x ↦ ?_
  rw [mem_reindexShuktaSubspace_iff]
  exact h x

theorem ShiftedSystemIso.reductionChain_refl (S : A.M.Sub ι) : ShiftedSystemIso S S := ⟨_, reindexShuktaSubspace_refl⟩

theorem ShiftedSystemIso.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : ShiftedSystemIso S S') : ShiftedSystemIso S' S :=
  let ⟨_, he⟩ := h; ⟨_, reindexShuktaSubspace_symm_eq he⟩

theorem ShiftedSystemIso.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : ShiftedSystemIso S S') (h' : ShiftedSystemIso S' S'') :
    ShiftedSystemIso S S'' :=
  let ⟨e, he⟩ := h; let ⟨f, hf⟩ := h'; ⟨e.trans f, by rw [reindexShuktaSubspace_trans, he, hf]⟩

theorem ShiftedSystemIso.shuktaSubspaceDirectSum {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : ShiftedSystemIso S S') (h' : ShiftedSystemIso T T') :
    ShiftedSystemIso (shuktaSubspaceDirectSum S T) (shuktaSubspaceDirectSum S' T') :=
  let ⟨e, he⟩ := h; let ⟨f, hf⟩ := h'; ⟨e.sumCongr f, by rw [reindex_direct_sum_sumCongr, he, hf]⟩

theorem mem_iff_of_reindex_eq {S} {S'} {e : ι ≃ κ} (h : reindexShuktaSubspace e S = S') (x : κ → A.M.W) :
    (fun i ↦ x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (mem_reindexShuktaSubspace_iff e S x).symm

theorem ShiftedSystemIso.repeatShuktaSubspace {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : ShiftedSystemIso S S') (n : ℕ) : ShiftedSystemIso (repeatShuktaSubspace n S) (repeatShuktaSubspace n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), reindex_eq_of_mem_iff _ fun x ↦ ?_⟩
  simp only [mem_indexed_subspace_product, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j ↦ mem_iff_of_reindex_eq he fun k ↦ x (k, j)

theorem direct_sum_comm_reindex_equiv (S : A.M.Sub ι) (T : A.M.Sub κ) : ShiftedSystemIso (shuktaSubspaceDirectSum S T) (shuktaSubspaceDirectSum T S) := ⟨_, reindex_direct_sum_comm⟩

theorem direct_sum_assoc_reindex_equiv (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    ShiftedSystemIso (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) := ⟨_, reindex_direct_sum_assoc⟩

theorem direct_sum_empty_right_reindex_equiv [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : ShiftedSystemIso (shuktaSubspaceDirectSum S T) S := ⟨_, reindex_direct_sum_empty⟩

theorem repeat_direct_sum_reindex_equiv n (S : A.M.Sub ι) (T : A.M.Sub κ) :
    ShiftedSystemIso (repeatShuktaSubspace n (shuktaSubspaceDirectSum S T)) (shuktaSubspaceDirectSum (repeatShuktaSubspace n S) (repeatShuktaSubspace n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), reindex_eq_of_mem_iff _ fun x ↦ by
  simp [repeatShuktaSubspace, mem_indexed_subspace_product, mem_shuktaSubspaceDirectSum_iff, forall_and]⟩

theorem repeat_unit_direct_sum_eq n (U : ι → A.M.Sub Unit) :
    repeatShuktaSubspace n (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct fun p : ι × Fin n ↦ U p.1 := by
  refine subspace_ext_mem fun x ↦ ?_
  simp only [repeatShuktaSubspace, mem_indexed_subspace_product, SubspaceDegreeConstruction.mem_coordinate_product_iff, Prod.forall]
  exact forall_comm

theorem repeat_repeat_reindex_equiv m n (S : A.M.Sub ι) : ShiftedSystemIso (repeatShuktaSubspace m (repeatShuktaSubspace n S)) (repeatShuktaSubspace (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    reindex_eq_of_mem_iff _ fun x ↦ ?_⟩
  simp only [repeatShuktaSubspace, mem_indexed_subspace_product, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

theorem direct_sum_repeat_succ_reindex_equiv n (S : A.M.Sub ι) : ShiftedSystemIso (shuktaSubspaceDirectSum S (repeatShuktaSubspace n S)) (repeatShuktaSubspace (n + 1) S) := ⟨_, reindex_direct_sum_repeat_succ n⟩

open RankedSubspaceSystem in
theorem rank_map_eq_of_action_injective {t} (ht : Function.Injective (generated_subspace_action A.M.W t)) (S : A.M.Sub ι) :
    subspaceRank (SubspaceSystem.Sub.map t S : A.M.Sub κ) = subspaceRank S := by
  have hk : SubspaceSystem.Sub.pullbackTensorValuation t (⊥ : A.M.Sub κ) = ⊥ := subspace_ext_mem fun x ↦ by
    rw [mem_subspace_pullback, mem_subspace_bot_iff, mem_subspace_bot_iff]
    exact ⟨fun hx ↦ ht (hx.trans (map_zero _).symm), fun hx ↦ hx ▸ map_zero _⟩
  rw [rank_eq_matrix_image_add_kernel t S, hk, inf_bot_eq, subspace_rank_bot, add_zero]

theorem ShiftedSystemIso.rank_descent_eq_card_mul {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : ShiftedSystemIso S S') : RankedSubspaceSystem.subspaceRank S = RankedSubspaceSystem.subspaceRank S' := by
  obtain ⟨e, rfl⟩ := h
  refine (rank_map_eq_of_action_injective (fun x y hxy ↦ ?_) S).symm
  rw [action_reindexingPermutationMatrix, action_reindexingPermutationMatrix] at hxy
  funext i
  simpa using congrFun hxy (e i)



open RankedSubspaceSystem in
theorem rank_repeat_subspace n (S : A.M.Sub ι) : subspaceRank (repeatShuktaSubspace n S) = n * subspaceRank S := by
  rw [repeatShuktaSubspace, subspace_rank_product_eq_sum]
  simp

open RankedSubspaceSystem in
theorem rank_coordinate_product_eq_sum (U : ι → A.M.Sub Unit) : subspaceRank (PolynomialFiltrations.coordinateProduct U) = ∑ j, subspaceRank (U j) := by
  rw [step_power_eq_projector_image, ← ShiftedSystemIso.rank_descent_eq_card_mul ⟨Equiv.uniqueProd ι Unit, rfl⟩, subspace_rank_product_eq_sum]

open RankedSubspaceSystem in
theorem unit_subspace_bin_entropy_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (subspaceRank U) := by
  have h0 : 0 ≤ subspaceRank U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((strictMono_subspace_rank.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [rank_top_eq_card_mul_system_rank, A.mass]
  simp

/-- Places copies of the same integer matrix on the diagonal of a block matrix. -/
abbrev repeatBlockDiagonalMatrix (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ ↦ t

omit [Fintype κ] in
theorem action_repeat_block_diagonal_apply n t (x : ι × Fin n → A.M.W) (k : κ) j :
    generated_subspace_action A.M.W (castIntMatrix ℚ (repeatBlockDiagonalMatrix n t)) x (k, j) = generated_subspace_action A.M.W (castIntMatrix ℚ t) (fun i ↦ x (i, j)) k := by
  simp [generated_subspace_action_apply, repeatBlockDiagonalMatrix, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

open SubspaceSystem in
theorem image_repeat_block_diagonal n (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    integerMatrixSubspaceImage (repeatBlockDiagonalMatrix n t) (repeatShuktaSubspace n S) = repeatShuktaSubspace n (integerMatrixSubspaceImage t S) := by
  refine Sub.ext fun y ↦ ?_
  simp only [Sub.mem_subspace_map, Sub.mem_indexed_subspace_product]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k ↦ (action_repeat_block_diagonal_apply ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p ↦ x p.2 p.1, hx, funext fun p ↦ (action_repeat_block_diagonal_apply ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem repeat_block_diagonal_mulvec_injective n {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (repeatBlockDiagonalMatrix n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k ↦ by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem repeat_block_log_entry_le (n : ℕ) {t : Matrix κ ι ℤ} {r}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : repeatBlockDiagonalMatrix n t p q ≠ 0) :
    Real.log |(repeatBlockDiagonalMatrix n t p q : ℝ)| ≤ r := by
  simp only [repeatBlockDiagonalMatrix, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

open Finset in
theorem log_row_support_repeat_block_diagonal n (t : Matrix κ ι ℤ) : matrixLogRowSupport (repeatBlockDiagonalMatrix n t) = n * matrixLogRowSupport t := by
  rw [matrixLogRowSupport, matrixLogRowSupport, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp [card_filter, Fintype.sum_prod_type, repeatBlockDiagonalMatrix, Matrix.blockDiagonal_apply, ite_and]

theorem ennreal_matrix_defect_of_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) S :
    A.matrixDefectLogSumENNReal t' (reindexShuktaSubspace e S) = A.matrixDefectLogSumENNReal t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [matrixDefectLogSumENNReal, localMatrixDefect_submatrix_reindex]

theorem ennreal_matrix_defect_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) S S' :
    A.matrixDefectLogSumENNReal (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.matrixDefectLogSumENNReal t S + A.matrixDefectLogSumENNReal t' S' := by
  simp [matrixDefectLogSumENNReal, localMatrixDefect_fromBlocks_diag, mul_add, ENNReal.tsum_add]

theorem ennreal_matrix_defect_repeat (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (repeatBlockDiagonalMatrix n t) (repeatShuktaSubspace n S) = n * A.matrixDefectLogSumENNReal t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * repeatBlockDiagonalMatrix 0 t = 1 := Subsingleton.elim _ _
    simp [matrixDefectLogSumENNReal, localMatrixDefect_eq_zero_of_left_inv _ h0]
  | succ n ih =>
    rw [← reindex_direct_sum_repeat_succ, ennreal_matrix_defect_of_reindex _ (sumProdFinSuccEquiv κ n) (t := Matrix.fromBlocks t 0 0 (repeatBlockDiagonalMatrix n t)) ?_, ennreal_matrix_defect_block_diagonal, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [sumProdFinSuccEquiv, repeatBlockDiagonalMatrix, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem repeat_subspace_is_generated n {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (repeatShuktaSubspace n S) :=
  isGeneratedSubspace_pi_subspace fun _ ↦ h

theorem ShiftedSystemIso.certificate_lower_bound_of_reindex_equiv {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : ShiftedSystemIso S S') {α s : ℝ}
    (hs : A.HasCertificateLowerBound S α s) : A.HasCertificateLowerBound S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.reindexShuktaSubspace e

/-- Lifts a bound from repeated injective images to repeated sources, adjusting it by the entry bound, defect, and row support. -/
theorem repeat_cert_of_injective_matrix_image {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    (hS : A.IsGeneratedSubspace S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s}
    (h : A.HasCertificateLowerBound (repeatShuktaSubspace n (integerMatrixSubspaceImage g S)) (α - r) s) :
    A.HasCertificateLowerBound (repeatShuktaSubspace n S) α (s + n * A.matrixDefectLogSum g S - n * matrixLogRowSupport g) := by
  rw [← image_repeat_block_diagonal] at h
  have := HasCertificateLowerBound.graphComparison (α := α) (repeat_block_diagonal_mulvec_injective n hg) (by simpa using repeat_block_log_entry_le n hr) h
  rwa [ennreal_matrix_defect_repeat, log_row_support_repeat_block_diagonal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← eq_of_dual_action_on_basis (matrix_defect_lt_top_of_generated g hS)] at this

/-- Repeats a subspace and groups the copies of its left and right coordinate blocks separately. -/
def distributedRepeatSubspace n (S : A.M.Sub (ι ⊕ κ)) :=
  reindexShuktaSubspace (Equiv.sumProdDistrib ι κ (Fin n)) (repeatShuktaSubspace n S)

theorem repeat_reindex_equiv_distributed n (S : A.M.Sub (ι ⊕ κ)) : ShiftedSystemIso (repeatShuktaSubspace n S) (distributedRepeatSubspace n S) :=
  ⟨_, rfl⟩

theorem distributed_repeat_is_generated n {S : A.M.Sub (ι ⊕ κ)} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (distributedRepeatSubspace n S) :=
  isGeneratedSubspace_map _ (repeat_subspace_is_generated n h)

theorem mem_distributed_repeat_iff (n : ℕ) S (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (distributedRepeatSubspace n S).1 ↔
      ∀ j, Sum.elim (fun i ↦ x (i, j)) (fun k ↦ z (k, j)) ∈ S.1 := by
  simp only [distributedRepeatSubspace, mem_reindexShuktaSubspace_iff, mem_indexed_subspace_product]
  congr! 2
  ext (_ | _) <;> rfl

theorem flat_distributed_repeat (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (distributedRepeatSubspace n S) = repeatShuktaSubspace n (flat S) :=
  SubspaceSystem.Sub.ext fun x ↦ by
    simp only [mem_flat_iff, mem_distributed_repeat_iff, mem_indexed_subspace_product]

theorem left_projection_distributed_repeat n (S : A.M.Sub (ι ⊕ κ)) :
    leftProjectionSubspace (distributedRepeatSubspace n S) = repeatShuktaSubspace n (leftProjectionSubspace S) :=
  SubspaceSystem.Sub.ext fun x ↦ by
    rw [mem_subspace_map]
    simp only [distributedRepeatSubspace, mem_reindexShuktaSubspace_iff, mem_indexed_subspace_product]
    simp only [mem_subspace_map, MatrixDefectCalculus.action_leftBlockProjectionMatrix]
    refine ⟨fun ⟨y, hy, hx⟩ j ↦ ⟨_, hy j, hx ▸ rfl⟩, fun h ↦ ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p ↦ w p.2 (.inl p.1)) fun p ↦ w p.2 (.inr p.1),
      fun j ↦ by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p ↦ congrFun (hx p.2) p.1⟩

theorem projection_log_defect_distributed_repeat n {S : A.M.Sub (ι ⊕ κ)} (h : A.IsGeneratedSubspace S) :
    A.matrixDefectLogSum (leftBlockProjectionMatrix _ _) (distributedRepeatSubspace n S) = n * A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) S := by
  rw [eq_of_dual_action_on_basis (matrix_defect_lt_top_of_generated _ (distributed_repeat_is_generated n h)), distributedRepeatSubspace,
    ennreal_matrix_defect_of_reindex (Equiv.sumProdDistrib _ _ _) (.refl _) (t := repeatBlockDiagonalMatrix n (leftBlockProjectionMatrix ι κ)) ?_, ennreal_matrix_defect_repeat]
  · simp [eq_of_dual_action_on_basis (matrix_defect_lt_top_of_generated _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [leftBlockProjectionMatrix, repeatBlockDiagonalMatrix, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end CertificateSubspaces
namespace CertificateSubspaces
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem zero_mem_shukta_subspace (S : A.M.Sub ι) : (fun _ : ι ↦ (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem flat_direct_sum (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (shuktaSubspaceDirectSum S T) = T :=
  subspace_ext_mem fun x ↦ by
    rw [mem_flat_iff, mem_shuktaSubspaceDirectSum_iff]
    simp [zero_mem_shukta_subspace]

private theorem left_projection_direct_sum (S : A.M.Sub ι) (T : A.M.Sub κ) : leftProjectionSubspace (shuktaSubspaceDirectSum S T) = S :=
  subspace_ext_mem fun x ↦ by
    rw [mem_leftProjectionSubspace_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ((mem_shuktaSubspaceDirectSum_iff _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (mem_shuktaSubspaceDirectSum_iff _ _ _).2 ⟨hx, zero_mem_shukta_subspace T⟩⟩

open RankedSubspaceSystem in
private theorem rank_direct_sum_eq_add (S : A.M.Sub ι) (T : A.M.Sub κ) : subspaceRank (shuktaSubspaceDirectSum S T) = subspaceRank S + subspaceRank T := subspace_rank_direct_sum S T

theorem cert_lower_bound_direct_sum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.HasCertificateLowerBound S α s) (hT : A.HasCertificateLowerBound T α s') :
    A.HasCertificateLowerBound (shuktaSubspaceDirectSum S T) α (s + s') := by
  have h1 : A.HasCertificateLowerBound (flat (shuktaSubspaceDirectSum S T)) α s' := by rwa [flat_direct_sum]
  have h2 : A.HasCertificateLowerBound (leftProjectionSubspace (shuktaSubspaceDirectSum S T)) α s := by rwa [left_projection_direct_sum]
  exact (HasCertificateLowerBound.of_flat_and_left_projection h1 h2).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

/-- Combines certificate bounds for a flat and projection with auxiliary summands and adds the original logarithmic projection defect. -/
theorem cert_of_padded_flat_and_projection {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.IsGeneratedSubspace X) (hY : A.IsGeneratedSubspace Y)
    (integerNodeProjectiveConv : A.IsGeneratedSubspace Z) (hopen : A.HasCertificateLowerBound (shuktaSubspaceDirectSum (flat X) Z) α s') (hProjectionSumCertificate : A.HasCertificateLowerBound (shuktaSubspaceDirectSum (leftProjectionSubspace X) Y) α s) :
    A.HasCertificateLowerBound (shuktaSubspaceDirectSum X (shuktaSubspaceDirectSum Y Z)) α (s + s' + A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) X) := by
  have h3 := HasCertificateLowerBound.of_flat_and_left_projection (S := reindexShuktaSubspace (Equiv.sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum X (shuktaSubspaceDirectSum Y Z)))
    (by rwa [flat_reindex_sumSumSumComm]) (by rwa [leftProj_reindex_sumSumSumComm])
  rw [ennreal_matrix_defect_of_reindex _ (.refl _) (t := Matrix.fromBlocks (leftBlockProjectionMatrix ι κ) 0 0 (leftBlockProjectionMatrix μ ν)) ?_, ennreal_matrix_defect_block_diagonal,
    ENNReal.toReal_add (matrix_defect_lt_top_of_generated _ hX) (matrix_defect_lt_top_of_generated _ (isGeneratedSubspace_direct_sum hY integerNodeProjectiveConv)),
    ← eq_of_dual_action_on_basis (matrix_defect_lt_top_of_generated _ hX)] at h3
  · refine (ShiftedSystemIso.symm ⟨_, rfl⟩).certificate_lower_bound_of_reindex_equiv (h3.mono ?_)
    linarith [ENNReal.toReal_nonneg (a := A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix μ ν) (shuktaSubspaceDirectSum Y Z))]
  · intro k i
    rw [leftBlockProj_sum_eq_submatrix_blocks, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Bounds the certificate value of a projection adjoined to repeated copies using the bound for the split subspace. -/
theorem cert_projection_sum_repeat_lower_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsGeneratedSubspace X) (hmid : A.HasCertificateLowerBound (shuktaSubspaceDirectSum (flat X) (leftProjectionSubspace X)) α s)
    (q : ℕ) :
    A.HasCertificateLowerBound (shuktaSubspaceDirectSum (leftProjectionSubspace X) (repeatShuktaSubspace q X)) α (α * RankedSubspaceSystem.subspaceRank (leftProjectionSubspace X) + q * (s + A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) X)) := by
  induction q with
  | zero =>
    exact ((direct_sum_empty_right_reindex_equiv (leftProjectionSubspace X) (repeatShuktaSubspace 0 X)).symm.certificate_lower_bound_of_reindex_equiv (HasCertificateLowerBound.constant_weight_rank_certificate _ α)).mono (by simp)
  | succ q ih =>
    have hLeftProjection : A.IsGeneratedSubspace (leftProjectionSubspace X) := isGeneratedSubspace_map _ hX
    have h1 := cert_of_padded_flat_and_projection hX (repeat_subspace_is_generated q hX) hLeftProjection hmid ih
    have hiso :=
      ((direct_sum_assoc_reindex_equiv X (repeatShuktaSubspace q X) (leftProjectionSubspace X)).symm.trans (direct_sum_comm_reindex_equiv _ _)).trans
        ((ShiftedSystemIso.reductionChain_refl _).shuktaSubspaceDirectSum (direct_sum_repeat_succ_reindex_equiv q X))
    exact (hiso.certificate_lower_bound_of_reindex_equiv h1).mono (le_of_eq (by push_cast; ring))

/-- Bounds the certificate value of successor-many copies using a certificate for the split subspace and the projection defect. -/
theorem cert_repeat_succ_of_split_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsGeneratedSubspace X) (hmid : A.HasCertificateLowerBound (shuktaSubspaceDirectSum (flat X) (leftProjectionSubspace X)) α s)
    (q : ℕ) : A.HasCertificateLowerBound (repeatShuktaSubspace (q + 1) X) α (α * RankedSubspaceSystem.subspaceRank X + q * s + (q + 1) * A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) X) := by
  have h0 :=
    (direct_sum_empty_right_reindex_equiv (flat X) (repeatShuktaSubspace 0 X)).symm.certificate_lower_bound_of_reindex_equiv (HasCertificateLowerBound.constant_weight_rank_certificate _ α)
  have h1 := cert_of_padded_flat_and_projection hX (repeat_subspace_is_generated q hX) (repeat_subspace_is_generated 0 hX) h0 (cert_projection_sum_repeat_lower_bound hX hmid q)
  have hiso : ShiftedSystemIso (shuktaSubspaceDirectSum X (shuktaSubspaceDirectSum (repeatShuktaSubspace q X) (repeatShuktaSubspace 0 X))) (repeatShuktaSubspace (q + 1) X) :=
    ((ShiftedSystemIso.reductionChain_refl X).shuktaSubspaceDirectSum (direct_sum_empty_right_reindex_equiv _ _)).trans (direct_sum_repeat_succ_reindex_equiv q X)
  exact (hiso.certificate_lower_bound_of_reindex_equiv h1).mono (le_of_eq (by linear_combination α * MatrixDefectCalculus.rank_eq_projection_rank_add_flat_rank X))

open RankedSubspaceSystem PolynomialFiltrations Finset in
/-- Removes generating steps from a repeated certificate comparison under a rank identity, paying their total binary entropy per copy. -/
theorem repeat_cert_sub_filtration_entropy {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps) (hc : ShiftedSystemIso (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum I K) (coordinateProduct U)) (shuktaSubspaceDirectSum S T))
    (hl : subspaceRank I + subspaceRank K = subspaceRank S) (n : ℕ) (h : A.HasCertificateLowerBound (repeatShuktaSubspace n S) α s) :
    A.HasCertificateLowerBound (shuktaSubspaceDirectSum (repeatShuktaSubspace n K) (repeatShuktaSubspace n I)) α (s - n * ∑ j, Real.binEntropy (subspaceRank (U j))) := by
  have hT : subspaceRank T = ∑ j, subspaceRank (U j) := by
    have h' := hc.rank_descent_eq_card_mul
    simp only [rank_direct_sum_eq_add, rank_coordinate_product_eq_sum] at h'
    linarith
  have h2 := cert_lower_bound_direct_sum h (HasCertificateLowerBound.constant_weight_rank_certificate (repeatShuktaSubspace n T) α)
  rw [rank_repeat_subspace] at h2
  have h3 := ((repeat_direct_sum_reindex_equiv n S T).symm.trans ((hc.symm.repeatShuktaSubspace n).trans ((repeat_direct_sum_reindex_equiv n _ _).trans
    (((repeat_direct_sum_reindex_equiv n I K).trans (direct_sum_comm_reindex_equiv _ _)).shuktaSubspaceDirectSum (.reductionChain_refl _))))).certificate_lower_bound_of_reindex_equiv h2
  rw [repeat_unit_direct_sum_eq] at h3
  refine (HasCertificateLowerBound.of_filtration_steps (U := fun p : μ × Fin n ↦ U p.1) (fun p ↦ hU p.1) h3).mono (le_of_eq ?_)
  simp only [weightedRankEntropySum, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, hT]
  ring

end CertificateSubspaces
end ArithmeticShukta
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
variable {A : ArithmeticShukta}

/-- Records an injective integer matrix, an entry bound, and a reindexing from its split image with generating steps to the source with a complement. -/
structure MatrixFiltrationComparison (A : ArithmeticShukta) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
  S : A.M.Sub ι
  word : A.IsGeneratedSubspace S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.generatingFiltrationSteps
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  split_image_steps_reindex_eq : reindexShuktaSubspace e (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum (leftProjectionSubspace (integerMatrixSubspaceImage g S)) (flat (integerMatrixSubspaceImage g S))) (PolynomialFiltrations.coordinateProduct U)) = shuktaSubspaceDirectSum S T

namespace MatrixFiltrationComparison
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : MatrixFiltrationComparison A ι κ₁ κ₂ μ θ)
def valuationFiltrationPairingSum := A.matrixDefectLogSum c.g c.S + A.matrixDefectLogSum (leftBlockProjectionMatrix κ₁ κ₂) (integerMatrixSubspaceImage c.g c.S) - RankedSubspaceSystem.subspaceRank c.S * c.r - matrixLogRowSupport c.g -
  ∑ j, Real.binEntropy (RankedSubspaceSystem.subspaceRank (c.U j))
open CertificateSubspaces in
theorem discretizeLevels (q N : ℕ) {α s : ℝ} (h : A.HasCertificateLowerBound (repeatShuktaSubspace N c.S) (α - c.r) s) :
    A.HasCertificateLowerBound (repeatShuktaSubspace (N * (q + 1)) c.S) α
      ((α - c.r) * (N * RankedSubspaceSystem.subspaceRank c.S) + q * (s - N * ∑ j, Real.binEntropy (RankedSubspaceSystem.subspaceRank (c.U j))) +
        (q + 1) * N * (A.matrixDefectLogSum c.g c.S + A.matrixDefectLogSum (leftBlockProjectionMatrix κ₁ κ₂) (integerMatrixSubspaceImage c.g c.S) - matrixLogRowSupport c.g)) := by
  have hw : A.IsGeneratedSubspace (integerMatrixSubspaceImage c.g c.S) := isGeneratedSubspace_map _ c.word
  have hmid := repeat_cert_sub_filtration_entropy c.steps ⟨c.e, c.split_image_steps_reindex_eq⟩
    (by rw [← MatrixDefectCalculus.rank_eq_projection_rank_add_flat_rank, SubspaceDegreeConstruction.rank_image_eq_of_int_matrix_injective c.inj]) N h
  rw [← flat_distributed_repeat, ← left_projection_distributed_repeat] at hmid
  have hs := cert_repeat_succ_of_split_bound (distributed_repeat_is_generated N hw) hmid q
  rw [projection_log_defect_distributed_repeat N hw, ← (repeat_reindex_equiv_distributed N _).rank_descent_eq_card_mul, rank_repeat_subspace,
    SubspaceDegreeConstruction.rank_image_eq_of_int_matrix_injective c.inj] at hs
  have hg := repeat_cert_of_injective_matrix_image c.inj c.word c.bound (N * (q + 1))
    ((((repeat_reindex_equiv_distributed N _).symm.repeatShuktaSubspace (q + 1)).trans
      (repeat_repeat_reindex_equiv (q + 1) N _)).certificate_lower_bound_of_reindex_equiv hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

/-- Expresses a geometric iteration that propagates a bound across successive scales. -/
theorem geometricIteration (hc : 0 ≤ c.valuationFiltrationPairingSum) (L : ℕ) (hL : 1 ≤ L) k (hk : k ≤ L) α :
    A.HasCertificateLowerBound (repeatShuktaSubspace (L ^ k) c.S) α (α * (L ^ k * RankedSubspaceSystem.subspaceRank c.S) +
      c.valuationFiltrationPairingSum * L ^ k * k / 2) := by
  induction k generalizing α with
  | zero =>
    refine (HasCertificateLowerBound.constant_weight_rank_certificate (repeatShuktaSubspace (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [CertificateSubspaces.rank_repeat_subspace]
    simp
  | succ k ih =>
    have h := c.discretizeLevels (L - 1) (L ^ k) (ih (by omega) (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (RankedSubspaceSystem.subspaceRank (c.U j)) :=
      Finset.sum_nonneg fun j _ ↦ CertificateSubspaces.unit_subspace_bin_entropy_nonneg _
    have hk' : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
    have hp : (0 : ℝ) ≤ L ^ k := by positivity
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold valuationFiltrationPairingSum at *
    nlinarith [mul_nonneg hp hH, mul_nonneg hp hc, mul_nonneg (mul_nonneg hp hc) (sub_nonneg.2 hk')]

/-- The combined matrix and projection defects cannot exceed the entry, row-support, and filtration entropy costs. -/
theorem valuation_filtration_pairing_sum_nonpos : c.valuationFiltrationPairingSum ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := exists_fin_bound_of_generated c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.valuationFiltrationPairingSum)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.geometricIteration hpos.le (k + 1) (by omega) (k + 1) le_rfl 0)
  push_cast at hr
  have hp : (0 : ℝ) < (k + 1) ^ (k + 1) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end MatrixFiltrationComparison

end ArithmeticShukta
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem log_row_support_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : matrixLogRowSupport (q • g) = matrixLogRowSupport g := by
  simp only [matrixLogRowSupport, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem log_row_support_reindex_rows (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : matrixLogRowSupport (g.submatrix f id) = matrixLogRowSupport g :=
  Fintype.sum_equiv f _ _ fun _ ↦ rfl


open Finset in
private theorem card_filter_sum_of_left_only {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp} {dq}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@filter _ p dp univ).card = (@filter _ q dq univ).card := by
  have e : @filter _ p dp univ = (@filter _ q dq univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, card_map]

open Finset in
private theorem card_filter_sum_of_right_only {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp} {dq}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@filter _ p dp univ).card = (@filter _ q dq univ).card := by
  have e : @filter _ p dp univ = (@filter _ q dq univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, card_map]

theorem log_row_support_block_diagonal (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    matrixLogRowSupport (Matrix.fromBlocks g 0 0 g') = matrixLogRowSupport g + matrixLogRowSupport g' := by
  simp only [matrixLogRowSupport, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · exact congrArg (fun n : ℕ ↦ Real.log (1 + (n : ℝ)))
      (card_filter_sum_of_left_only (fun i ↦ by exact Iff.rfl) (fun i ↦ by simp))
  · exact congrArg (fun n : ℕ ↦ Real.log (1 + (n : ℝ)))
      (card_filter_sum_of_right_only (fun i ↦ by simp) (fun i ↦ by exact Iff.rfl))

open Finset in
theorem log_row_support_identity [DecidableEq ι] : matrixLogRowSupport (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k ↦ by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [matrixLogRowSupport, e, card_singleton, Nat.cast_one, one_add_one_eq_two, sum_const,
    card_univ, nsmul_eq_mul]

theorem int_identity_mulvec_injective [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h ↦ by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem mulvec_injective_reindex_rows {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h ↦ hg <| funext fun k ↦ by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

/-- Records a generated subspace, an injective integer matrix with split target, and a positive entry bound. -/
structure BoundedMatrixSplit (A : ArithmeticShukta) : Type 1 where
  {ι κ₁ κ₂ : Type}
  [fin : Fintype ι]
  [integrable_point_from_shifted_base : Fintype κ₁]
  [integrable_shifted_point_from_base : Fintype κ₂]
  S : A.M.Sub ι
  word : A.IsGeneratedSubspace S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
open BoundedMatrixSplit in
attribute [instance] fin integrable_point_from_shifted_base integrable_shifted_point_from_base

namespace BoundedMatrixSplit
variable (p p' : BoundedMatrixSplit A)

theorem split_matrix_image_is_generated : A.IsGeneratedSubspace (integerMatrixSubspaceImage p.g p.S) := isGeneratedSubspace_map _ p.word
/-- Returns the source of the comparison, represented by its reindexing class for matrix splits. -/
def comparisonSource := inducedValuation p.S p.word
/-- Returns the sum of the reindexing classes of the flat and left projection of the matrix image. -/
def splitTargetClass :=
  inducedValuation (leftProjectionSubspace (integerMatrixSubspaceImage p.g p.S)) (isGeneratedSubspace_map _ p.split_matrix_image_is_generated) + inducedValuation (flat (integerMatrixSubspaceImage p.g p.S)) (isGeneratedSubspace_comap _ p.split_matrix_image_is_generated)
def val := A.matrixDefectLogSum p.g p.S + A.matrixDefectLogSum (leftBlockProjectionMatrix p.κ₁ p.κ₂) (integerMatrixSubspaceImage p.g p.S) - RankedSubspaceSystem.subspaceRank p.S * Real.log p.R - matrixLogRowSupport p.g

open Nat in
def scaleFiltration (q : ℕ) (hq : 1 ≤ q) : BoundedMatrixSplit A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      mul_le_mul_left q (p.bound k i)

private theorem split_target_class_of_image_eq {X} (e : integerMatrixSubspaceImage p.g p.S = X) h :
    p.splitTargetClass = inducedValuation (leftProjectionSubspace X) (isGeneratedSubspace_map _ h) + inducedValuation (flat X) (isGeneratedSubspace_comap _ h) := by
  subst e; rfl

theorem split_target_class_scale q (hq : 1 ≤ q) : (p.scaleFiltration q hq).splitTargetClass = p.splitTargetClass :=
  ((p.scaleFiltration q hq).split_target_class_of_image_eq (int_matrix_image_smul_of_ne_zero (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.split_matrix_image_is_generated).trans rfl

theorem split_gain_scale (q : ℕ) (hq : 1 ≤ q) : (p.scaleFiltration q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.matrixDefectLogSum ((q : ℤ) • p.g) p.S + A.matrixDefectLogSum (leftBlockProjectionMatrix p.κ₁ p.κ₂) (integerMatrixSubspaceImage ((q : ℤ) • p.g) p.S) -
      RankedSubspaceSystem.subspaceRank p.S * Real.log ((q * p.R : ℕ) : ℝ) - matrixLogRowSupport ((q : ℤ) • p.g) = p.val
  rw [matrix_defect_log_sum_smul hq p.inj p.word, int_matrix_image_smul_of_ne_zero (show (q : ℤ) ≠ 0 by omega), log_row_support_smul_of_ne_zero (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev replicateSubspace : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

open Matrix in
theorem tensor_basis_inclusion_add : Function.Injective ((fromBlocks p.g 0 0 p'.g).submatrix (p.replicateSubspace p').symm id).mulVec := by
  intro x y h
  have h₁ := mulvec_injective_reindex_rows (g := fromBlocks p.g 0 0 p'.g) (fun x y h ↦ ?_) (p.replicateSubspace p').symm h
  · exact h₁
  rw [fromBlocks_mulVec, fromBlocks_mulVec] at h
  simp only [zero_mulVec, zero_mulVec, add_zero, zero_add] at h
  have l := p.inj (funext fun k ↦ congrFun h (Sum.inl k))
  have r := p'.inj (funext fun k ↦ congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : BoundedMatrixSplit A where
  S := shuktaSubspaceDirectSum p.S p'.S
  word := isGeneratedSubspace_direct_sum p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.replicateSubspace p').symm id
  inj := p.tensor_basis_inclusion_add p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.replicateSubspace p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    exacts [p.bound k' i, by simp, by simp, h ▸ p'.bound k' i]

theorem split_image_add_eq_reindex (h : p'.R = p.R) :
    integerMatrixSubspaceImage (p.add p' h).g (p.add p' h).S = reindexShuktaSubspace (p.replicateSubspace p') (shuktaSubspaceDirectSum (integerMatrixSubspaceImage p.g p.S) (integerMatrixSubspaceImage p'.g p'.S)) := by
  show integerMatrixSubspaceImage ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.replicateSubspace p').symm id) (shuktaSubspaceDirectSum p.S p'.S) = _
  rw [image_submatrix_rows_eq_reindex, image_block_diagonal_direct_sum]

theorem split_target_class_add (h : p'.R = p.R) : (p.add p' h).splitTargetClass = p.splitTargetClass + p'.splitTargetClass := by
  have e₁ :=
    (congrArg leftProjectionSubspace (p.split_image_add_eq_reindex p' h)).trans (left_projection_reindex_direct_sum _ _)
  have e₂ :=
    (congrArg flat (p.split_image_add_eq_reindex p' h)).trans (flat_reindex_direct_sum _ _)
  calc (p.add p' h).splitTargetClass
      = inducedValuation (shuktaSubspaceDirectSum (leftProjectionSubspace (integerMatrixSubspaceImage p.g p.S)) (leftProjectionSubspace (integerMatrixSubspaceImage p'.g p'.S)))
          (isGeneratedSubspace_direct_sum (isGeneratedSubspace_map _ p.split_matrix_image_is_generated) (isGeneratedSubspace_map _ p'.split_matrix_image_is_generated)) +
        inducedValuation (shuktaSubspaceDirectSum (flat (integerMatrixSubspaceImage p.g p.S)) (flat (integerMatrixSubspaceImage p'.g p'.S)))
          (isGeneratedSubspace_direct_sum (isGeneratedSubspace_comap _ p.split_matrix_image_is_generated) (isGeneratedSubspace_comap _ p'.split_matrix_image_is_generated)) :=
        congrArg₂ (· + ·) (cls_eq_of_eventually_eq e₁ _ _) (cls_eq_of_eventually_eq e₂ _ _)
    _ = p.splitTargetClass + p'.splitTargetClass := by
        rw [subspace_class_direct_sum (isGeneratedSubspace_map _ p.split_matrix_image_is_generated) (isGeneratedSubspace_map _ p'.split_matrix_image_is_generated),
          subspace_class_direct_sum (isGeneratedSubspace_comap _ p.split_matrix_image_is_generated) (isGeneratedSubspace_comap _ p'.split_matrix_image_is_generated)]
        exact add_add_add_comm _ _ _ _

open RankedSubspaceSystem in
theorem split_gain_add (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.matrixDefectLogSum (p.add p' h).g (p.add p' h).S = A.matrixDefectLogSum p.g p.S + A.matrixDefectLogSum p'.g p'.S := by
    have e := matrix_defect_log_sum_reindex (Equiv.refl _) (p.replicateSubspace p') (Matrix.fromBlocks p.g 0 0 p'.g) (shuktaSubspaceDirectSum p.S p'.S)
    rw [reindexShuktaSubspace_refl, matrix_defect_log_sum_block_diagonal _ _ p.word p'.word] at e
    exact e
  have t₂ : A.matrixDefectLogSum (leftBlockProjectionMatrix (p.add p' h).κ₁ (p.add p' h).κ₂) (integerMatrixSubspaceImage (p.add p' h).g (p.add p' h).S) =
      A.matrixDefectLogSum (leftBlockProjectionMatrix p.κ₁ p.κ₂) (integerMatrixSubspaceImage p.g p.S) + A.matrixDefectLogSum (leftBlockProjectionMatrix p'.κ₁ p'.κ₂) (integerMatrixSubspaceImage p'.g p'.S) := by
    have e := matrix_defect_log_sum_reindex (p.replicateSubspace p') (Equiv.refl _)
      (Matrix.fromBlocks (leftBlockProjectionMatrix p.κ₁ p.κ₂) 0 0 (leftBlockProjectionMatrix p'.κ₁ p'.κ₂)) (shuktaSubspaceDirectSum (integerMatrixSubspaceImage p.g p.S) (integerMatrixSubspaceImage p'.g p'.S))
    rw [matrix_defect_log_sum_block_diagonal _ _ p.split_matrix_image_is_generated p'.split_matrix_image_is_generated, ← SubspaceAlgebra.leftBlockProj_sum_eq_submatrix_blocks, ← split_image_add_eq_reindex p p' h] at e
    exact e
  have l : subspaceRank (p.add p' h).S = subspaceRank p.S + subspaceRank p'.S := subspace_rank_direct_sum p.S p'.S
  have m : matrixLogRowSupport (p.add p' h).g = matrixLogRowSupport p.g + matrixLogRowSupport p'.g :=
    (log_row_support_reindex_rows _ (p.replicateSubspace p').symm).trans (log_row_support_block_diagonal _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end BoundedMatrixSplit

/-- A bounded injective matrix and its split image realize a comparison with at least the specified gain. -/
def HasMatrixSplitGain a b v := ∃ p : BoundedMatrixSplit A, p.comparisonSource = a ∧ p.splitTargetClass = b ∧ v ≤ p.val

theorem HasMatrixSplitGain.mono {a b : ShiftedSystemIso A} {v v' : ℝ} (h : HasMatrixSplitGain a b v) (statusFlagWeight : v' ≤ v) : HasMatrixSplitGain a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, statusFlagWeight.trans h₃⟩

open BoundedMatrixSplit in
theorem HasMatrixSplitGain.add {a b a' b' : ShiftedSystemIso A} {v v'} (h : HasMatrixSplitGain a b v) (h' : HasMatrixSplitGain a' b' v') : HasMatrixSplitGain (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, statusFlagWeight⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.scaleFiltration p.R p.one_le).R = (p.scaleFiltration p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.scaleFiltration p'.R p'.one_le).add (p'.scaleFiltration p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact subspace_class_direct_sum p.word p'.word _
  · rw [split_target_class_add, split_target_class_scale, split_target_class_scale]
  · rw [split_gain_add, split_gain_scale, split_gain_scale]
    linarith

private theorem log_max_one_nat n : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem HasMatrixSplitGain.integerMatrixSubspaceImage {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S} h :
    HasMatrixSplitGain (inducedValuation S h) (inducedValuation (ArithmeticShukta.integerMatrixSubspaceImage g S) (isGeneratedSubspace_map _ h)) (A.matrixDefectLogSum g S - RankedSubspaceSystem.subspaceRank S * Real.log (intMatrixMaxAbs g) - matrixLogRowSupport g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : BoundedMatrixSplit A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := mulvec_injective_reindex_rows hg f
      R := max 1 (intMatrixMaxAbs g)
      one_le := le_max_left _ _
      bound := fun k i ↦ le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι ↦ (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : ArithmeticShukta.integerMatrixSubspaceImage p.g p.S = reindexShuktaSubspace f.symm (ArithmeticShukta.integerMatrixSubspaceImage g S) := image_submatrix_rows_eq_reindex g f.symm S
  have e₁ : leftProjectionSubspace (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S) = ArithmeticShukta.integerMatrixSubspaceImage g S := by
    rw [hI]
    refine subspace_ext_mem fun y ↦ ?_
    rw [mem_leftProjectionSubspace_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact (mem_reindexShuktaSubspace_iff.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, mem_reindexShuktaSubspace_iff.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show inducedValuation (leftProjectionSubspace (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S)) _ + inducedValuation (flat (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S)) _ = _
    rw [subspace_class_eq_zero_of_is_empty (isGeneratedSubspace_comap _ p.split_matrix_image_is_generated), add_zero, cls_eq_of_eventually_eq e₁ _ (isGeneratedSubspace_map _ h)]
  · have t : A.matrixDefectLogSum p.g p.S = A.matrixDefectLogSum g S := by
      have e := matrix_defect_log_sum_reindex (Equiv.refl ι) f.symm g S
      rw [reindexShuktaSubspace_refl] at e
      exact e
    have hn : 0 ≤ A.matrixDefectLogSum (leftBlockProjectionMatrix κ Empty) (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S) := defect_nonneg_of_generated _ p.split_matrix_image_is_generated
    show _ ≤ A.matrixDefectLogSum p.g p.S + A.matrixDefectLogSum (leftBlockProjectionMatrix κ Empty) (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S) - RankedSubspaceSystem.subspaceRank S * Real.log ((max 1 (intMatrixMaxAbs g) : ℕ) : ℝ) -
      matrixLogRowSupport (g.submatrix f id)
    rw [t, log_max_one_nat, log_row_support_reindex_rows]
    linarith

open Real in
theorem HasMatrixSplitGain.restrictToDigitInterval {S} (h : A.IsGeneratedSubspace S) :
    HasMatrixSplitGain (inducedValuation S h) (inducedValuation (flat S) (isGeneratedSubspace_comap _ h) + inducedValuation (leftProjectionSubspace S) (isGeneratedSubspace_map _ h))
      (A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) S - Fintype.card (ι ⊕ κ) * log 2) := by
  classical
  let p : BoundedMatrixSplit A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := int_identity_mulvec_injective
      R := 1
      one_le := le_rfl
      bound := fun k i ↦ by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e := int_matrix_image_one S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.split_target_class_of_image_eq e h]
    exact add_comm _ _
  · have t := defect_nonneg_of_generated (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.matrixDefectLogSum (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.matrixDefectLogSum (leftBlockProjectionMatrix ι κ) (ArithmeticShukta.integerMatrixSubspaceImage p.g p.S) -
      RankedSubspaceSystem.subspaceRank S * log ((1 : ℕ) : ℝ) - matrixLogRowSupport (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, log_row_support_identity, Nat.cast_one, log_one, mul_zero, sub_zero]
    linarith

theorem HasMatrixSplitGain.reductionChain_refl (c : ShiftedSystemIso A) : ∃ w, HasMatrixSplitGain c c w := by
  classical
  induction c using ShiftedSystemIso.unitStep with
  | h ι S h =>
    have o := HasMatrixSplitGain.integerMatrixSubspaceImage (int_identity_mulvec_injective (ι := ι)) h
    rw [cls_eq_of_eventually_eq (int_matrix_image_one S) _ h] at o
    exact ⟨_, o⟩

open Finset in
theorem HasMatrixSplitGain.inducedConstruction : HasMatrixSplitGain (0 : ShiftedSystemIso A) 0 0 := by
  have o := HasMatrixSplitGain.integerMatrixSubspaceImage (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ ↦ Subsingleton.elim x y) (isGeneratedSubspace_bot (A := A))
  rw [subspace_class_eq_zero_of_is_empty (isGeneratedSubspace_map _ isGeneratedSubspace_bot)] at o
  refine o.mono ?_
  have t := defect_nonneg_of_generated (0 : Matrix Empty Empty ℤ) (isGeneratedSubspace_bot (A := A))
  simp only [intMatrixMaxAbs, matrixLogRowSupport, univ_eq_empty, sup_empty, sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem HasMatrixSplitGain.closed_under_nsmul {a b : ShiftedSystemIso A} {v} (h : HasMatrixSplitGain a b v) (n : ℕ) : HasMatrixSplitGain (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (HasMatrixSplitGain.inducedConstruction : HasMatrixSplitGain (0 : ShiftedSystemIso A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end Shukta.SubspaceDegreeConstruction
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta}

/-- A subspace class has a generating-step presentation with the specified total binary entropy. -/
def HasGeneratingStepEntropy (u : ShiftedSystemIso A) (h : ℝ) :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.generatingFiltrationSteps),
    inducedValuation (PolynomialFiltrations.coordinateProduct U) (is_generated_coordinate_product fun j ↦ isGeneratedSubspace_of_mem_gen (hU j)) = u ∧
      ∑ j, Real.binEntropy (RankedSubspaceSystem.subspaceRank (U j)) = h

theorem HasGeneratingStepEntropy.inducedConstruction : HasGeneratingStepEntropy (0 : ShiftedSystemIso A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), subspace_class_eq_zero_of_is_empty _, by simp⟩

theorem HasGeneratingStepEntropy.add_degree_step {U : A.M.Sub Unit} (hU : U ∈ A.generatingFiltrationSteps) :
    HasGeneratingStepEntropy (inducedValuation U (isGeneratedSubspace_of_mem_gen hU)) (Real.binEntropy (RankedSubspaceSystem.subspaceRank U)) :=
  ⟨Unit, inferInstance, fun _ ↦ U, fun _ ↦ hU,
    cls_eq_of_eventually_eq (SubspaceSystem.Sub.ext fun _ ↦ by rw [PolynomialFiltrations.mem_coordinate_product_iff, Unique.forall_iff]) _ _, by simp⟩

theorem HasGeneratingStepEntropy.add {u u' : ShiftedSystemIso A} {h h'} (hu : HasGeneratingStepEntropy u h) (hu' : HasGeneratingStepEntropy u' h') :
    HasGeneratingStepEntropy (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    cls_eq_of_eventually_eq (box_subspace_sum_elim U U') _ _, Fintype.sum_sum_type _⟩

theorem HasGeneratingStepEntropy.closed_under_nsmul {u : ShiftedSystemIso A} {h} (hu : HasGeneratingStepEntropy u h) (n : ℕ) : HasGeneratingStepEntropy (n • u) (n * h) := by
  induction n with
  | zero => simpa using HasGeneratingStepEntropy.inducedConstruction
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

open Int in
/-- If the split target plus generating steps equals the source plus a complement, the split gain is bounded by the step entropy. -/
theorem HasMatrixSplitGain.matrix_split_gain_le_step_entropy {a b u t : ShiftedSystemIso A} {v h} (hInducedComparison : HasMatrixSplitGain a b v) (hu : HasGeneratingStepEntropy u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, statusFlagWeight⟩ := hInducedComparison
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using ShiftedSystemIso.unitStep with | _ θ T hT
  obtain ⟨f, hf⟩ := quotient_proj_eq_iff_sub_mem_low.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk ↦ by
    refine Real.log_le_log (abs_pos.2 (cast_ne_zero.2 hk)) ?_
    rw [← cast_abs, abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : MatrixFiltrationComparison A _ _ _ _ _).valuation_filtration_pairing_sum_nonpos
  simp only [MatrixFiltrationComparison.valuationFiltrationPairingSum] at hc
  simp only [BoundedMatrixSplit.val] at statusFlagWeight
  linarith

theorem nsmul_add_eq_of_add_eq {M} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

/-- A matrix split gain is bounded by the entropy of the balancing generating steps even when the balance uses an auxiliary summand. -/
theorem HasMatrixSplitGain.gain_le_entropy_of_stable_balance {a b u t c : ShiftedSystemIso A} {v h : ℝ} (hInducedComparison : HasMatrixSplitGain a b v) (hu : HasGeneratingStepEntropy u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := HasMatrixSplitGain.reductionChain_refl c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hInducedComparison.closed_under_nsmul n).add hw).matrix_split_gain_le_step_entropy (hu.closed_under_nsmul n) (t := n • t) ?_
    have := nsmul_add_eq_of_add_eq e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

/-- Denotes a completion, given for the subspace monoid by its additive Grothendieck group. -/
abbrev ArithmeticShuktaCompletion A := Algebra.GrothendieckAddGroup (ShiftedSystemIso A)
abbrev gradedTarget : ShiftedSystemIso A →+ ArithmeticShuktaCompletion A := Algebra.GrothendieckAddGroup.of

theorem group_completion_eq_iff_add_eq {a b : ShiftedSystemIso A} : gradedTarget a = gradedTarget b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ ↦ ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ ↦ ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

/-- Bounds the gain of a class in the group completion by a matrix split gain minus the cost of added generating steps. -/
def HasGroupCompletionGain (x : ArithmeticShuktaCompletion A) γ :=
  ∃ a b u t v h, HasMatrixSplitGain a b v ∧ HasGeneratingStepEntropy u h ∧ x = gradedTarget b + gradedTarget u - (gradedTarget a + gradedTarget t) ∧ γ ≤ v - h

theorem HasGroupCompletionGain.inducedConstruction : HasGroupCompletionGain (0 : ArithmeticShuktaCompletion A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, HasMatrixSplitGain.inducedConstruction, HasGeneratingStepEntropy.inducedConstruction, by simp, by simp⟩

theorem HasGroupCompletionGain.add {x y : ArithmeticShuktaCompletion A} {γ δ : ℝ} (hx : HasGroupCompletionGain x γ) (hy : HasGroupCompletionGain y δ) :
    HasGroupCompletionGain (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, hInducedComparison, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', hSecondSplitGain, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', hInducedComparison.add hSecondSplitGain, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem HasGroupCompletionGain.closed_under_nsmul {x : ArithmeticShuktaCompletion A} {γ : ℝ} (hx : HasGroupCompletionGain x γ) (n : ℕ) : HasGroupCompletionGain (n • x) (n * γ) := by
  induction n with
  | zero => simpa using HasGroupCompletionGain.inducedConstruction
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

/-- Builds a new comparison or transports a bound from the given input comparison. -/
theorem HasGroupCompletionGain.ofComparison {a b : ShiftedSystemIso A} {v : ℝ} (h : HasMatrixSplitGain a b v) : HasGroupCompletionGain (gradedTarget b - gradedTarget a) v :=
  ⟨a, b, 0, 0, v, 0, h, HasGeneratingStepEntropy.inducedConstruction, by simp, by simp⟩

theorem HasGroupCompletionGain.of_filtration_steps {u : ShiftedSystemIso A} {h : ℝ} (hu : HasGeneratingStepEntropy u h) : HasGroupCompletionGain (gradedTarget u) (-h) :=
  ⟨0, 0, u, 0, 0, h, HasMatrixSplitGain.inducedConstruction, hu, by simp, by simp⟩

/-- Forms the negated input or transports the relevant condition through negation. -/
theorem HasGroupCompletionGain.negateInput (t : ShiftedSystemIso A) : HasGroupCompletionGain (-gradedTarget t) 0 :=
  ⟨0, 0, 0, t, 0, 0, HasMatrixSplitGain.inducedConstruction, HasGeneratingStepEntropy.inducedConstruction, by simp, by simp⟩

theorem HasGroupCompletionGain.base_frame_pairing_bound {γ : ℝ} (h : HasGroupCompletionGain (0 : ArithmeticShuktaCompletion A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', hInducedComparison, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, group_completion_eq_iff_add_eq] at e
  obtain ⟨c, hc⟩ := e
  linarith [hInducedComparison.gain_le_entropy_of_stable_balance hu hc]

end Shukta.SubspaceDegreeConstruction
end
namespace Shukta.AdditiveSeparation

variable {V : Type*} [AddCommGroup V]

/-- Every element with zero first coordinate has a nonpositive real coordinate. -/
def HasNonpositiveVerticalPart (S : AddSubmonoid (V × ℝ)) := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

open AddSubmonoid in
/-- Adjoining an excluded point to a maximal monoid yields a positive vertical element using a positive multiple of that point. -/
theorem exists_positive_vertical_of_not_mem {M} (hM : Maximal HasNonpositiveVerticalPart M) {x : V × ℝ}
    (hx : x ∉ M) : ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  by_contra! h
  refine hx (hM.2 (y := M ⊔ closure {x}) (fun t ht ↦ ?_) le_sup_left (mem_sup_right (subset_closure rfl)))
  obtain ⟨s, hs, y, hy, hsum⟩ := mem_sup.1 ht
  obtain ⟨k, rfl⟩ := mem_closure_singleton.1 hy
  by_contra! ht0
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 ht0)
  · exact h s hs k hk t ht0 hsum

/-- A maximal additive monoid with nonpositive vertical part contains each point or its negative. -/
theorem mem_or_neg_mem_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal HasNonpositiveVerticalPart M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra! hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := exists_positive_vertical_of_not_mem hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := exists_positive_vertical_of_not_mem hM hc.2
  have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
    simp only [smul_add, smul_neg, smul_comm k' k x]; abel
  rw [h1, h2] at this
  have := hM.1 (k' * ε + k * ε') (by simpa [← this] using add_mem (nsmul_mem hs k') (nsmul_mem hs' k))
  nlinarith [mul_pos (Nat.cast_pos.2 hk') hε, mul_pos (Nat.cast_pos.2 hk) hε']

theorem HasNonpositiveVerticalPart.add_le_zero_of_opposite_fibers {M : AddSubmonoid (V × ℝ)} (hM : HasNonpositiveVerticalPart M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) v := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : HasNonpositiveVerticalPart M) (hPointwiseSquaredBound : ∀ v, ∃ t, (v, t) ∈ M)
include hM hPointwiseSquaredBound

theorem level_measure_comparison {v : V} {t} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := hPointwiseSquaredBound (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) ↦ by linarith [hM.add_le_zero_of_opposite_fibers hs ht']⟩ h

omit hM in
theorem fiber_sup_add_le_of_pointwise {v w : V} {r} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := hPointwiseSquaredBound v
  obtain ⟨b, hb⟩ := hPointwiseSquaredBound w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' ↦
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) ↦ by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) ↦ by linarith [h1 t' ht']
  linarith

theorem fiber_sup_superadditive (v w : V) : top M v + top M w ≤ top M (v + w) :=
  fiber_sup_add_le_of_pointwise hPointwiseSquaredBound fun _ _ ht ht' ↦ level_measure_comparison hM hPointwiseSquaredBound (add_mem ht ht')

end Top

theorem fiber_sup_neg_of_maximal {M : AddSubmonoid (V × ℝ)} (hM : Maximal HasNonpositiveVerticalPart M)
    (hPointwiseSquaredBound : ∀ v, ∃ t, (v, t) ∈ M) v :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    fiber_sup_add_le_of_pointwise hPointwiseSquaredBound fun _ _ ht ht' ↦ hM.1.add_le_zero_of_opposite_fibers ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases mem_or_neg_mem_of_maximal hM (v, t) with h | h <;> linarith [level_measure_comparison hM.1 hPointwiseSquaredBound h]

/-- A monoid with nonpositive vertical part and nonempty fibers has an additive real majorant. -/
theorem HasNonpositiveVerticalPart.exists_additive_majorant {S : AddSubmonoid (V × ℝ)} (hS : HasNonpositiveVerticalPart S)
    (hPointwiseSquaredBound : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := zorn_le_nonempty₀ {M | HasNonpositiveVerticalPart M} (fun c hc hch N hN ↦ ⟨sSup c, fun t ht ↦
    let ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht; hc hP t htP, fun _ ↦ le_sSup⟩) S hS
  have hE := fun v ↦ (hPointwiseSquaredBound v).imp fun _ h ↦ hSM h
  refine ⟨AddMonoidHom.mk' (top M) fun v w ↦ ?_, fun v t h ↦ level_measure_comparison hM.1 hE (hSM h)⟩
  have h1 := fiber_sup_superadditive hM.1 hE v w
  have h2 := fiber_sup_superadditive hM.1 hE (-v) (-w)
  simp only [← neg_add, fiber_sup_neg_of_maximal hM hE] at h2
  linarith

end Shukta.AdditiveSeparation
end
end
