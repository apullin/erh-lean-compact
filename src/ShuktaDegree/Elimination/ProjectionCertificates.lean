module

public import ShuktaDegree.Elimination.PivotDerivations
import RankedSubspace.ConstraintRealization

/-! Bounds logarithmic defects under composition and projection and constructs certificates for split maps and appended identity columns. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open RankedSubspaceSystem EliminationEntropyBound

namespace MatrixDefectCalculus
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
open ArithmeticShukta
open SubspaceSystem.Sub (subspace_map_map_eq_mul subspace_pullback_pullback_eq_mul
  mem_subspace_map mem_subspace_inf_iff mem_subspace_pullback)
open SubspaceAlgebra (mem_shuktaSubspaceDirectSum_iff mem_subspace_bot_iff action_rightBlockInclusionMatrix)

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    castIntMatrix ℚ (s * t) = castIntMatrix ℚ s * castIntMatrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem int_image_comp_eq_mul (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) : integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage (s * t) S := by
  simp [integerMatrixSubspaceImage, subspace_map_map_eq_mul, cast_int_matrix_mul]

open LinearMap Matrix in
theorem rank_int_image_of_mulVec_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    subspaceRank (integerMatrixSubspaceImage g S) = subspaceRank S := by
  classical
  have hInt : LinearIndependent ℤ (castIntMatrix ℚ g).col :=
    (mulVec_injective_iff.1 hg).map' ((Int.castAddHom ℚ).toIntLinearMap.compLeft κ)
      (ker_eq_bot.2 fun _ _ h ↦ funext fun k ↦ Int.cast_injective (α := ℚ) (congrFun h k))
  have hRat := mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hInt)
  obtain ⟨f, hf⟩ := exists_leftInverse_of_injective (toLin' (castIntMatrix ℚ g))
    (ker_eq_bot.2 hRat)
  have hLeft : toMatrix' f * castIntMatrix ℚ g = 1 := by
    simpa [toMatrix'_comp] using congrArg toMatrix' hf
  simpa [SubspaceSystem.Sub.matrix_comap_bot_of_left_inverse hLeft, subspace_rank_bot] using
    (rank_eq_matrix_image_add_kernel (castIntMatrix ℚ g) S).symm

theorem matrixDefectLogSum_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) S :
    A.matrixDefectLogSumENNReal t S = 0 := by simp [matrixDefectLogSumENNReal, localMatrixDefect_eq_zero_of_left_inv _ h S]

open Nat Real in
theorem tsum_log_mul_add_le_of_pointwise {f₁ f₂ g₁ g₂ : Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    let L (f : Primes → ℝ≥0∞) := ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * f ℓ
    L f₁ + L f₂ ≤ L g₁ + L g₂ := by
  simp only [← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ ↦ mul_le_mul_of_nonneg_left (h ℓ) zero_le

/-- Subadditivity of the adelic matrix defect log-sum under matrix multiplication. -/
theorem matrixDefectLogSum_mul_le_add (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (s * t) S ≤ A.matrixDefectLogSumENNReal s (integerMatrixSubspaceImage t S) + A.matrixDefectLogSumENNReal t S := by
  have h ℓ := (add_zero _).trans_le (localMatrixDefect_mul_le_add ℓ s t S)
  simpa [matrixDefectLogSumENNReal] using tsum_log_mul_add_le_of_pointwise h

/-- Reindexing by a permutation matrix incurs zero adelic defect and transports an elimination derivation. -/
theorem elim_derivation_reindex_perm (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexingPermutationMatrix ℤ e.symm) {S}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.EliminationDerivation κ (integerMatrixSubspaceImage t S) a c X y) :
    A.matrixDefectLogSumENNReal t S = 0 ∧ A.EliminationDerivation ι S (fun i ↦ a (e.symm i)) (fun i ↦ c (e.symm i)) X y := by
  classical
  subst ht
  have he : reindexingPermutationMatrix ℤ e * reindexingPermutationMatrix ℤ e.symm = 1 := by
    ext i j
    simp [Matrix.mul_apply, reindexingPermutationMatrix, Matrix.one_apply, eq_comm]
  refine ⟨matrixDefectLogSum_eq_zero_of_left_inv he S, ?_⟩
  have hc : reindexShuktaSubspace e.symm S =
      integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e.symm) S := by
    change S.map _ = S.map _
    congr 1
    ext k i
    simp [reindexingPermutationMatrix]
  exact SubspaceAlgebra.reindexShuktaSubspace_symm_eq hc ▸ h.reindexShuktaSubspace e

variable {κ' : Type} [Fintype κ']

theorem action_leftBlockProjectionMatrix x :
    generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = fun i ↦ x (.inl i) := SubspaceAlgebra.action_leftBlockProjectionMatrix x

theorem right_inclusion_transpose_mul_self [DecidableEq κ] : (rightBlockInclusionMatrix ι κ).transpose * rightBlockInclusionMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, rightBlockInclusionMatrix, Matrix.one_apply, eq_comm]

private theorem right_inclusion_image_eq_direct_sum (T : A.M.Sub κ) :
    integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) T = shuktaSubspaceDirectSum ⊥ T := by
  apply SubspaceSystem.Sub.ext
  intro x
  simp only [mem_subspace_map, action_rightBlockInclusionMatrix,
    mem_shuktaSubspaceDirectSum_iff, mem_subspace_bot_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rfl, hz⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, by rw [← h, Sum.elim_comp_inl_inr]⟩

theorem left_projection_kernel_eq_embedded_flat (S : A.M.Sub (ι ⊕ κ)) :
    integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S =
      integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) (flat S) := by
  rw [right_inclusion_image_eq_direct_sum]
  apply SubspaceSystem.Sub.ext
  intro x
  simp only [mem_subspace_inf_iff, mem_subspace_pullback,
    mem_shuktaSubspaceDirectSum_iff, mem_subspace_bot_iff,
    SubspaceAlgebra.action_leftBlockProjectionMatrix, action_rightBlockInclusionMatrix]
  rw [and_comm]
  exact and_congr_right fun h ↦ by rw [← h, Sum.elim_comp_inl_inr]

theorem right_inclusion_image_injective :
    Function.Injective (integerMatrixSubspaceImage (A := A) (rightBlockInclusionMatrix ι κ)) := by
  apply Function.LeftInverse.injective (g := flat)
  intro T
  rw [right_inclusion_image_eq_direct_sum]
  exact SubspaceSystem.Sub.ext fun x ↦ by
    simp [mem_shuktaSubspaceDirectSum_iff, action_rightBlockInclusionMatrix]

theorem rank_eq_projection_rank_add_flat_rank (S : A.M.Sub (ι ⊕ κ)) :
    subspaceRank S = subspaceRank (leftProjectionSubspace S) + subspaceRank (flat S) := by
  rw [rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) S]
  change _ + subspaceRank (integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S) = _
  rw [left_projection_kernel_eq_embedded_flat, right_inclusion_image_eq_direct_sum]
  simp [shuktaSubspaceDirectSum, subspace_rank_direct_sum, subspace_rank_bot]

theorem kernel_part_image_eq_image_kernel_part (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    integerMatrixKernelPart s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage t (integerMatrixKernelPart (s * t) S) := by
  dsimp only [integerMatrixKernelPart, integerMatrixSubspaceImage]
  rw [cast_int_matrix_mul, ← subspace_pullback_pullback_eq_mul, SubspaceSystem.Sub.subspace_inf_pullback_map]

section ProjectionCompatibleMaps
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : leftBlockProjectionMatrix ι κ' * p = leftBlockProjectionMatrix ι κ) (h₂ : p * rightBlockInclusionMatrix ι κ = rightBlockInclusionMatrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem left_projection_image_eq_of_commute : leftProjectionSubspace (integerMatrixSubspaceImage p S) = leftProjectionSubspace S := by
  show integerMatrixSubspaceImage _ (integerMatrixSubspaceImage p S) = integerMatrixSubspaceImage _ S
  rw [int_image_comp_eq_mul, h₁]

include h₂

theorem flat_image_eq_of_commute : flat (integerMatrixSubspaceImage p S) = integerMatrixSubspaceImage q (flat S) := by
  apply right_inclusion_image_injective (ι := ι)
  rw [← left_projection_kernel_eq_embedded_flat, kernel_part_image_eq_image_kernel_part, h₁, left_projection_kernel_eq_embedded_flat, int_image_comp_eq_mul, h₂, int_image_comp_eq_mul]

/-- Bounds the combined logarithmic defects of the projection and flat maps by those of the full map and the image projection. -/
theorem projection_defect_log_sum_le :
    A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + A.matrixDefectLogSumENNReal q (flat S) ≤ A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ') (integerMatrixSubspaceImage p S) + A.matrixDefectLogSumENNReal p S := by
  apply tsum_log_mul_add_le_of_pointwise
  intro ℓ
  classical
  have e := localMatrixDefect_mul_add_ker_eq ℓ (leftBlockProjectionMatrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  simp only [left_projection_kernel_eq_embedded_flat, flat_image_eq_of_commute h₁ h₂,
    loc_int_image_of_left_inv ℓ right_inclusion_transpose_mul_self]
  rw [subspace_map_map_eq_mul, h₂, ← subspace_map_map_eq_mul,
    (A.pl ℓ).T.rel_matrix_map_of_left_inverse right_inclusion_transpose_mul_self]
  rfl

end ProjectionCompatibleMaps

/-- Extends an equivalence on an optional right index to a sum, placing the extra index in the right block. -/
def optionSumRightEquiv (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ :=
  (Equiv.optionEquivSumPUnit (ι ⊕ κ')).trans
    ((Equiv.sumAssoc ι κ' PUnit.{1}).trans
      ((Equiv.refl ι).sumCongr ((Equiv.optionEquivSumPUnit κ').symm.trans e)))

omit [Fintype κ] in
theorem left_projection_mul_right_shear (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    leftBlockProjectionMatrix ι κ' * pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) = leftBlockProjectionMatrix ι κ := by
  classical
  ext i (i' | k)
  case' inr => rcases e.surjective k with ⟨_ | _, rfl⟩
  all_goals simp [Matrix.mul_apply, leftBlockProjectionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

theorem right_shear_mul_right_inclusion (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) * rightBlockInclusionMatrix ι κ = rightBlockInclusionMatrix ι κ' * pivotEliminationMatrix e v := by
  classical
  ext (i | m) k <;> rcases e.surjective k with ⟨_ | _, rfl⟩ <;>
    simp [Matrix.mul_apply, rightBlockInclusionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

variable {ι' : Type} [Fintype ι']

open Fintype in
private theorem finite_option_induction {P : (ι : Type) → Fintype ι → Prop}
    (empty : ∀ (ι : Type) [i : Fintype ι] [IsEmpty ι], P ι i)
    (step : ∀ (ι κ : Type) [i : Fintype ι] [k : Fintype κ], Option κ ≃ ι → P κ k → P ι i)
    (ι : Type) (i : Fintype ι) : P ι i := by
  generalize hn : @card ι i = n
  induction n generalizing ι with
  | zero =>
    let _ := i
    have := card_eq_zero_iff.mp hn
    exact empty ι
  | succ n ih =>
    let _ := i
    exact step ι (Fin n) (equivOfCardEq (by simpa using hn.symm)) (ih _ _ (card_fin n))

open Classical in
/-- Appends an identity block to the columns of an integer matrix. -/
def appendIdentityColumns {ι κ : Type} (g : Matrix κ ι ℤ) := Matrix.fromCols g (1 : Matrix κ κ ℤ)

/-- Extends an equivalence on an optional left index to a sum, placing the extra index in the left block. -/
def optionSumLeftEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ :=
  ((Equiv.optionCongr (Equiv.sumComm ι' κ)).trans (optionSumRightEquiv κ e)).trans (Equiv.sumComm κ ι)

open Matrix in
omit [Fintype ι] in
theorem append_identity_mul_left_shear (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    appendIdentityColumns (g.submatrix id fun i ↦ e (some i)) *
      pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none)) = appendIdentityColumns g := by
  classical
  ext k (i | k')
  case' inl => rcases e.surjective i with ⟨_ | _, rfl⟩
  all_goals simp [appendIdentityColumns, pivotEliminationMatrix, optionSumLeftEquiv, optionSumRightEquiv,
    Equiv.optionCongr, mul_apply, one_apply]

/-- Transfers a certificate through a rank-preserving appended-identity matrix under entry bounds, accounting for row support and the logarithmic defect. -/
theorem exists_source_cert_of_append_identity {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (ι : Type) [Fintype ι] :
    ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      subspaceRank (integerMatrixSubspaceImage (appendIdentityColumns g) S) = subspaceRank S →
      A.EliminationDerivation κ (integerMatrixSubspaceImage (appendIdentityColumns g) S) b (fun k ↦ c k + rowSupportCard g k) X y →
      ∃ X', X + A.matrixDefectLogSumENNReal (appendIdentityColumns g) S ≤ X' ∧ A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction ι, ‹Fintype ι› using finite_option_induction with
  | empty ι =>
    intro g S a c _ _ h
    obtain ⟨h0, h1⟩ := elim_derivation_reindex_perm (Equiv.emptySum ι κ).symm (by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [appendIdentityColumns, reindexingPermutationMatrix, Matrix.one_apply, eq_comm]) h
    refine ⟨X, by simp_all, ?_⟩
    convert h1 using 1 <;> ext (i | k) <;>
      first | exact isEmptyElim i | simp [rowSupportCard]
  | step ι ι' e ih =>
    intro g S a c hab hlg h
    let f := optionSumLeftEquiv e κ
    let v : ι' ⊕ κ → ℤ := Sum.elim 0 fun k ↦ -g k (e none)
    let p := pivotEliminationMatrix f v
    let S₁ := integerMatrixSubspaceImage p S
    let g' := g.submatrix id fun i ↦ e (some i)
    have hm : appendIdentityColumns g' * p = appendIdentityColumns g :=
      append_identity_mul_left_shear e g
    have hi : integerMatrixSubspaceImage (appendIdentityColumns g') S₁ =
        integerMatrixSubspaceImage (appendIdentityColumns g) S := by
      dsimp only [S₁]
      rw [int_image_comp_eq_mul, hm]
    have hr : subspaceRank S₁ = subspaceRank S := by
      apply (subspace_rank_matrix_map_le (castIntMatrix ℚ p) S).antisymm
      rw [← hlg, ← hi]
      exact subspace_rank_matrix_map_le _ _
    obtain ⟨X₁, hX₁, h₁⟩ := ih g' S₁ (fun i ↦ a (e (some i)))
      (fun k ↦ c k + if g k (e none) = 0 then 0 else 1) (fun k i hki ↦ hab k _ hki)
      (hi ▸ hlg.trans hr.symm) (by
        convert hi ▸ h using 1
        funext k
        simp only [rowSupportCard]
        conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_option]
        rw [add_assoc]
        rfl)
    have hs := EliminationDerivation.step f v S (Sum.elim a b) (Sum.elim 0 c) X₁ y
      (by
        rintro (i | k) hj
        · simp [v] at hj
        · simpa [f, v, optionSumLeftEquiv, optionSumRightEquiv] using hab k (e none) (by simpa [v] using hj))
      (by
        convert h₁ using 1 <;>
          funext j <;> rcases j with i | k <;> simp [f, v, optionSumLeftEquiv, optionSumRightEquiv])
    have hd := matrixDefectLogSum_mul_le_add (appendIdentityColumns g') p S
    rw [hm] at hd
    refine ⟨A.matrixDefectLogSumENNReal p S + X₁, ?_, ?_⟩
    · refine (add_le_add_right hd X).trans ?_
      simpa only [add_assoc, add_left_comm, add_comm] using
        add_le_add_left hX₁ (A.matrixDefectLogSumENNReal p S)
    · convert hs using 1
      change y = y + _ * (subspaceRank S - subspaceRank S₁) - _
      simp [hr, f, optionSumLeftEquiv, optionSumRightEquiv]

open Classical in
/-- Inserts a zero middle block while keeping the outer coordinate blocks. -/
def middleZeroInclusionMatrix (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (rightBlockInclusionMatrix κ μ)

theorem middle_inclusion_transpose_mul_self [DecidableEq ι] [DecidableEq μ] : (middleZeroInclusionMatrix ι κ μ).transpose * middleZeroInclusionMatrix ι κ μ = 1 := by
  simp [middleZeroInclusionMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    right_inclusion_transpose_mul_self, Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

open Matrix in
theorem append_identity_mul_middle_inclusion [DecidableEq μ] (g : Matrix κ ι ℤ) :
    appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ)) * middleZeroInclusionMatrix ι κ μ = fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext (k | m) (i | m') <;>
    simp [appendIdentityColumns, middleZeroInclusionMatrix, rightBlockInclusionMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem image_block_diagonal_direct_sum {ν : Type} [Fintype ν]
    (g : Matrix κ ι ℤ) (f : Matrix ν μ ℤ) (S : A.M.Sub ι) (T : A.M.Sub μ) :
    integerMatrixSubspaceImage (Matrix.fromBlocks g 0 0 f) (shuktaSubspaceDirectSum S T) =
      shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) (integerMatrixSubspaceImage f T) := by
  simp only [integerMatrixSubspaceImage, castIntMatrix, Matrix.fromBlocks_map,
    Int.cast_zero, Matrix.map_zero, SubspaceSystem.Sub.matrix_map_direct_sum_fromBlocks]

theorem middle_inclusion_image_direct_sum (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    integerMatrixSubspaceImage (middleZeroInclusionMatrix ι κ μ) (shuktaSubspaceDirectSum S S') =
      shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S') := by
  classical
  rw [middleZeroInclusionMatrix, image_block_diagonal_direct_sum, right_inclusion_image_eq_direct_sum]
  simp [integerMatrixSubspaceImage, SubspaceSystem.Sub.subspace_map_one]

end MatrixDefectCalculus

namespace ArithmeticShukta
open MatrixDefectCalculus Matrix
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem EliminationDerivation.of_flat_and_left_projection {S} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.EliminationDerivation κ (flat S) a' c' X' y') (h : A.EliminationDerivation ι (leftProjectionSubspace S) a c X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  generalize hT : flat S = T at h'
  revert h
  induction h' with
  | nil κ T a' c' =>
    intro h
    obtain ⟨h0, hS⟩ := elim_derivation_reindex_perm (Equiv.sumEmpty ι κ).symm (t := leftBlockProjectionMatrix ι κ)
      (by
        ext i (j | j)
        · simp [leftBlockProjectionMatrix, reindexingPermutationMatrix]
          aesop
        · exact isEmptyElim j) h
    refine ⟨X, by simp_all, ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' statusFlagWeight _ ih =>
    intro h
    subst hT
    have h₁ := left_projection_mul_right_shear (ι := ι) e v
    have h₂ := right_shear_mul_right_inclusion (ι := ι) e v
    have hP := left_projection_image_eq_of_commute h₁ S
    have hF := flat_image_eq_of_commute h₁ h₂ S
    obtain ⟨X₁, hX, hr⟩ := ih hF (hP ▸ h)
    have hn : optionSumRightEquiv ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert EliminationDerivation.step (optionSumRightEquiv ι e) (Sum.elim 0 v) S
        (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
        (by aesop)
        (by convert hr using 1 <;> ext (i | k) <;> simp [optionSumRightEquiv]; congr) using 1
      simp only [hn, Sum.elim_inr, rank_eq_projection_rank_add_flat_rank, hP, hF]
      ring⟩
    have hd := add_le_add_right (projection_defect_log_sum_le h₁ h₂ S) (X' + X)
    refine ((le_of_eq ?_).trans hd).trans ?_
    · ac_rfl
    · simpa only [add_assoc, add_left_comm, add_comm] using
        add_le_add_right hX (A.matrixDefectLogSumENNReal _ S)

theorem EliminationDerivation.constant_weight_rank_certificate (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.EliminationDerivation ι S (fun _ ↦ α) 0 X (α * RankedSubspaceSystem.subspaceRank S) := by
  suffices ∃ X, A.EliminationDerivation ι S (fun _ ↦ 0) 0 X 0 from
    let ⟨X, hX⟩ := this
    ⟨X, by simpa using hX.shift α⟩
  induction ι, ‹Fintype ι› using finite_option_induction with
  | empty ι => exact ⟨0, EliminationDerivation.nil ι S _ _⟩
  | step ι ι' e ih =>
    obtain ⟨X, hX⟩ := ih (integerMatrixSubspaceImage (pivotEliminationMatrix e 0) S)
    have hs := EliminationDerivation.step e 0 S (fun _ ↦ (0 : ℝ)) 0 X 0
      (fun _ h ↦ (h rfl).elim) (by simpa [Pi.zero_def] using hX)
    exact ⟨_, by simpa using hs⟩

theorem EliminationDerivation.graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    {S'} {a : ι → ℝ} {b : κ → ℝ} {a'}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.EliminationDerivation (κ ⊕ μ) (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrixDefectLogSumENNReal g S ≤ X' ∧ y - matrixLogRowSupport g ≤ y' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  let g' := fromRows g (0 : Matrix μ ι ℤ)
  let T := shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')
  let j := middleZeroInclusionMatrix ι κ μ
  have hm : appendIdentityColumns g' * j = fromBlocks g 0 0 (1 : Matrix μ μ ℤ) :=
    append_identity_mul_middle_inclusion g
  have hA : integerMatrixSubspaceImage (appendIdentityColumns g') T =
      shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S' := by
    dsimp only [T]
    rw [← middle_inclusion_image_direct_sum, int_image_comp_eq_mul,
      hm, image_block_diagonal_direct_sum]
    simp [integerMatrixSubspaceImage, SubspaceSystem.Sub.subspace_map_one]
  have hd : A.matrixDefectLogSumENNReal g S ≤ A.matrixDefectLogSumENNReal (appendIdentityColumns g') T := by
    have hd := matrixDefectLogSum_mul_le_add (appendIdentityColumns g') j (shuktaSubspaceDirectSum S S')
    rw [hm, middle_inclusion_image_direct_sum,
      matrixDefectLogSum_eq_zero_of_left_inv middle_inclusion_transpose_mul_self, add_zero] at hd
    simpa only [matrixDefectLogSumENNReal, localMatrixDefect_fromBlocks_diag,
      localMatrixDefect_eq_zero_of_left_inv _ (one_mul (1 : Matrix μ μ ℤ)), add_zero] using hd
  obtain ⟨y₁, hy₁, h₁⟩ := h.proj_plane_norm_sq_ineq (rowSupportCard g')
  obtain ⟨X', hX', hTransferredCertificate⟩ := exists_source_cert_of_append_identity ι g' T a 0 (by
    rintro (k | m) i hki
    · simpa [g'] using hab k i (by simpa [g'] using hki)
    · simp [g'] at hki) (by
    rw [hA]
    simp [T, shuktaSubspaceDirectSum, subspace_rank_direct_sum, subspace_rank_bot, rank_int_image_of_mulVec_injective hg])
    (hA ▸ h₁)
  have hp := hTransferredCertificate.reindexShuktaSubspace (Equiv.sumAssoc ι κ μ).symm
  have hs := SubspaceAlgebra.reindexShuktaSubspace_symm_eq
    (SubspaceAlgebra.reindex_direct_sum_assoc (S := S) (T := (⊥ : A.M.Sub κ)) (V := S'))
  rw [hs] at hp
  refine ⟨X', y₁, (add_le_add le_rfl hd).trans hX', ?_, ?_⟩
  · convert hy₁ using 2
    simp [g', matrixLogRowSupport, rowSupportCard, Finset.card_filter]
    rfl
  · convert hp using 1 <;> ext ((i | k) | m) <;> rfl
end ArithmeticShukta
end Shukta
end
end
end
