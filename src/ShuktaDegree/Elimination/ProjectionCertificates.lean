module

public import ShuktaDegree.Elimination.PivotDerivations
import RankedSubspace.ConstraintRealization

/-! Bounds logarithmic defects under composition and projection and constructs certificates for split maps and appended identity columns. -/

section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace MatrixDefectCalculus
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section SubspaceSystemAction
variable {R : Type} [CommRing R]

theorem generated_subspace_action_apply {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) x k :
    generated_subspace_action W t x k = ∑ i, t k i • x i := rfl



variable {M : SubspaceSystem.{u} R}

theorem mem_subspace_map {t} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, generated_subspace_action M.W t x = y := Iff.rfl



theorem mem_subspace_bot_iff {x} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem mem_subspace_direct_sum {S : M.Sub ι} {S'} {x : ι ⊕ κ → M.W} :
    x ∈ (S.degree_direct_sum_of_generated S').1 ↔ (fun i ↦ x (.inl i)) ∈ S.1 ∧ (fun k ↦ x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem subspace_ext_mem {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubspaceSystem.Sub.ext h



theorem inf_comap_bot_eq_bot_of_left_inv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot R).2 ?_
  have h0 := (Submodule.mem_bot R).1 hx.2
  calc x = generated_subspace_action M.W (s * t) x := by rw [h, generated_subspace_action_one_apply]
    _ = 0 := by rw [generated_subspace_action_mul, h0, map_zero]




theorem subspace_rank_matrix_map_le {N : RankedSubspaceSystem.{u} R} (t : Matrix κ ι R) S : RankedSubspaceSystem.subspaceRank (M := N) (S.map t) ≤ RankedSubspaceSystem.subspaceRank S := RankedSubspaceSystem.subspace_rank_matrix_map_le t S

open RankedSubspaceSystem in
theorem rank_map_eq_of_left_inv {N : RankedSubspaceSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : subspaceRank (M := N) (S.map t) = subspaceRank S := by
  have e := rank_eq_matrix_image_add_kernel t S
  rw [inf_comap_bot_eq_bot_of_left_inv (M := N.toSubspaceSystem) h S, subspace_rank_bot, add_zero] at e
  exact e.symm

end SubspaceSystemAction

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castIntMatrix ℚ (s * t) = castIntMatrix ℚ s * castIntMatrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem cast_int_matrix_one [DecidableEq ι] : castIntMatrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

open LinearMap Matrix in
theorem exists_left_rat_inv_of_int_inj [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * castIntMatrix ℚ g = 1 := by
  classical
  have integerNodeProjectiveConv : LinearIndependent ℤ (castIntMatrix ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, castIntMatrix, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i ↦ congrFun (hg h0) i
  have hQ :=
    mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 integerNodeProjectiveConv)
  obtain ⟨f, hf⟩ := exists_leftInverse_of_injective (toLin' (castIntMatrix ℚ g))
    (ker_eq_bot.2 fun x y hxy ↦ hQ (by simpa [toLin'_apply] using hxy))
  refine ⟨toMatrix' f, ?_⟩
  rw [← toMatrix'_toLin' (castIntMatrix ℚ g), ← toMatrix'_comp, hf, toMatrix'_id]

variable {A : ArithmeticShukta}
open ArithmeticShukta

theorem int_image_comp_eq_mul (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) : integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage (s * t) S := by
  simp only [integerMatrixSubspaceImage, SubspaceSystem.Sub.subspace_map_map_eq_mul, cast_int_matrix_mul]

theorem rank_int_image_of_mulVec_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage g S) = RankedSubspaceSystem.subspaceRank S := by
  classical exact (exists_left_rat_inv_of_int_inj hg).elim fun _ hs ↦ rank_map_eq_of_left_inv hs S

theorem matrixDefectLogSum_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) S :
    A.matrixDefectLogSumENNReal t S = 0 := by simp [matrixDefectLogSumENNReal, localMatrixDefect_eq_zero_of_left_inv _ h S]

open Nat Real in
theorem tsum_log_mul_add_le_of_pointwise {f₁ f₂ g₁ g₂ : Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * f₁ ℓ + ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * g₁ ℓ + ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

/-- Subadditivity of the adelic matrix defect log-sum under matrix multiplication. -/
theorem matrixDefectLogSum_mul_le_add (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (s * t) S ≤ A.matrixDefectLogSumENNReal s (integerMatrixSubspaceImage t S) + A.matrixDefectLogSumENNReal t S := by
  unfold matrixDefectLogSumENNReal
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (localMatrixDefect_mul_le_add ℓ s t S) zero_le

private theorem reindexingPermutationMatrix_mul_symm R [CommRing R] {ι κ} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    reindexingPermutationMatrix R e * reindexingPermutationMatrix R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [reindexingPermutationMatrix, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [reindexingPermutationMatrix, Ne.symm hk]
  · simp

open SubspaceSystem in
/-- Reindexing by a permutation matrix incurs zero adelic defect and transports an elimination derivation. -/
theorem elim_derivation_reindex_perm (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexingPermutationMatrix ℤ e.symm) {S}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.EliminationDerivation κ (integerMatrixSubspaceImage t S) a c X y) :
    A.matrixDefectLogSumENNReal t S = 0 ∧ A.EliminationDerivation ι S (fun i ↦ a (e.symm i)) (fun i ↦ c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨matrixDefectLogSum_eq_zero_of_left_inv (reindexingPermutationMatrix_mul_symm ℤ e) S, ?_⟩
  have hc : castIntMatrix ℚ (reindexingPermutationMatrix ℤ e.symm) = reindexingPermutationMatrix ℚ e.symm := by
    ext k i; simp only [castIntMatrix, reindexingPermutationMatrix, Matrix.map_apply]; split_ifs <;> simp
  have hS : reindexShuktaSubspace e (integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e.symm) S) = S := by
    show Sub.map (reindexingPermutationMatrix ℚ e) (Sub.map (castIntMatrix ℚ (reindexingPermutationMatrix ℤ e.symm)) S) = S
    rw [Sub.subspace_map_map_eq_mul, hc, reindexingPermutationMatrix_mul_symm, Sub.subspace_map_one]
  exact hS ▸ h.reindexShuktaSubspace e

end MatrixDefectCalculus
namespace MatrixDefectCalculus
open ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem action_leftBlockProjectionMatrix x :
    generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = fun i ↦ x (.inl i) := by
  classical
  ext i
  simp [generated_subspace_action_apply, leftBlockProjectionMatrix, castIntMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix (z : κ → A.M.W) :
    generated_subspace_action A.M.W (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) z = Sum.elim (fun _ ↦ 0) z := by
  classical
  ext (i | k) <;> simp [generated_subspace_action_apply, rightBlockInclusionMatrix, castIntMatrix]

theorem right_inclusion_transpose_mul_self [DecidableEq κ] : (rightBlockInclusionMatrix ι κ).transpose * rightBlockInclusionMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, rightBlockInclusionMatrix, Matrix.one_apply, eq_comm]

theorem left_projection_kernel_eq_embedded_flat (S : A.M.Sub (ι ⊕ κ)) : integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S = integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) (flat S) := by
  ext x
  simp only [SubspaceSystem.Sub.mem_subspace_pullback, SubspaceSystem.Sub.mem_subspace_map, action_rightBlockInclusionMatrix]
  refine ⟨fun ⟨hx, h0⟩ ↦ ⟨fun k ↦ x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ ↦ 0) (fun k ↦ x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [action_leftBlockProjectionMatrix] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [action_leftBlockProjectionMatrix]; rfl)⟩

theorem right_inclusion_image_injective {T T' : A.M.Sub κ} (h : integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) T = integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ).transpose (integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) T) = T := by
    rw [int_image_comp_eq_mul, right_inclusion_transpose_mul_self, integerMatrixSubspaceImage, cast_int_matrix_one, SubspaceSystem.Sub.subspace_map_one]
  rw [← key T, h, key]

open RankedSubspaceSystem in
theorem rank_eq_projection_rank_add_flat_rank (S : A.M.Sub (ι ⊕ κ)) :
    subspaceRank S = subspaceRank (leftProjectionSubspace S) + subspaceRank (flat S) := by
  classical
  rw [rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) S]
  change _ + subspaceRank (integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S) = _
  rw [left_projection_kernel_eq_embedded_flat, integerMatrixSubspaceImage, rank_map_eq_of_left_inv (s := castIntMatrix ℚ (rightBlockInclusionMatrix ι κ).transpose)
    (by rw [← cast_int_matrix_mul, right_inclusion_transpose_mul_self, cast_int_matrix_one])]

theorem kernel_part_image_eq_image_kernel_part (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    integerMatrixKernelPart s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage t (integerMatrixKernelPart (s * t) S) := by
  dsimp only [integerMatrixKernelPart, integerMatrixSubspaceImage]
  rw [cast_int_matrix_mul, ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul, SubspaceSystem.Sub.subspace_inf_pullback_map]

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

open RankedSubspaceSystem in
theorem rank_loss_eq_flat_rank_loss :
    subspaceRank S - subspaceRank (integerMatrixSubspaceImage p S) = subspaceRank (flat S) - subspaceRank (integerMatrixSubspaceImage q (flat S)) := by
  rw [rank_eq_projection_rank_add_flat_rank S, rank_eq_projection_rank_add_flat_rank (integerMatrixSubspaceImage p S), left_projection_image_eq_of_commute h₁, flat_image_eq_of_commute h₁ h₂]
  ring

/-- Bounds the sum of two prime-local defects using the commuting projection and inclusion squares. -/
theorem local_projection_add_flat_defect_le (ℓ : Nat.Primes) :
    A.localMatrixDefectENNReal ℓ (leftBlockProjectionMatrix ι κ) S + A.localMatrixDefectENNReal ℓ q (flat S) ≤
      A.localMatrixDefectENNReal ℓ (leftBlockProjectionMatrix ι κ') (integerMatrixSubspaceImage p S) + A.localMatrixDefectENNReal ℓ p S := by
  classical
  have e := localMatrixDefect_mul_add_ker_eq ℓ (leftBlockProjectionMatrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [left_projection_kernel_eq_embedded_flat, left_projection_kernel_eq_embedded_flat, flat_image_eq_of_commute h₁ h₂, loc_int_image_of_left_inv ℓ right_inclusion_transpose_mul_self,
    loc_int_image_of_left_inv ℓ right_inclusion_transpose_mul_self, SubspaceSystem.Sub.subspace_map_map_eq_mul, h₂, ← SubspaceSystem.Sub.subspace_map_map_eq_mul,
    (A.pl ℓ).T.rel_matrix_map_of_left_inverse right_inclusion_transpose_mul_self]
  rfl

/-- Bounds the combined logarithmic defects of the projection and flat maps by those of the full map and the image projection. -/
theorem projection_defect_log_sum_le :
    A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + A.matrixDefectLogSumENNReal q (flat S) ≤ A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ') (integerMatrixSubspaceImage p S) + A.matrixDefectLogSumENNReal p S := tsum_log_mul_add_le_of_pointwise fun ℓ ↦ local_projection_add_flat_defect_le h₁ h₂ S ℓ

end ProjectionCompatibleMaps

/-- Extends an equivalence on an optional right index to a sum, placing the extra index in the right block. -/
def optionSumRightEquiv (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k ↦ e (some k))
  invFun := Sum.elim (fun i ↦ some (.inl i)) fun k ↦ (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem left_projection_mul_right_shear (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    leftBlockProjectionMatrix ι κ' * pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) = leftBlockProjectionMatrix ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, leftBlockProjectionMatrix, pivotEliminationMatrix, optionSumRightEquiv, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, leftBlockProjectionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

theorem right_shear_mul_right_inclusion (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) * rightBlockInclusionMatrix ι κ = rightBlockInclusionMatrix ι κ' * pivotEliminationMatrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, rightBlockInclusionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

/-- Combines certificates for the flat and left projection, adding the logarithmic projection defect. -/
theorem of_flat_and_left_projection {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.EliminationDerivation κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.EliminationDerivation ι (leftProjectionSubspace S) a c X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := elim_derivation_reindex_perm (Equiv.sumEmpty ι κ).symm (t := leftBlockProjectionMatrix ι κ)
      (by
        ext i (j | j)
        · simp only [leftBlockProjectionMatrix, reindexingPermutationMatrix]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' statusFlagWeight _ ih =>
    subst hT
    have h₁ := left_projection_mul_right_shear (ι := ι) e v
    have h₂ := right_shear_mul_right_inclusion (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (flat_image_eq_of_commute h₁ h₂ S).symm (by rwa [left_projection_image_eq_of_commute h₁])
    have key := EliminationDerivation.step (optionSumRightEquiv ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, statusFlagWeight k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [optionSumRightEquiv] <;> congr)
    have hn : optionSumRightEquiv ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, rank_loss_eq_flat_rank_loss h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι _) S + A.matrixDefectLogSumENNReal (pivotEliminationMatrix e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (projection_defect_log_sum_le h₁ h₂ S) le_rfl
      _ = _ + (X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι _) (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end MatrixDefectCalculus
namespace MatrixDefectCalculus
open ArithmeticShukta
variable {A : ArithmeticShukta} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem exists_index_outside {n} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

open Fintype in
/-- Every subspace admits a certificate with zero weights, counters, and real value. -/
private theorem exists_zero_weight_certificate (n : ℕ) : ∀ (ι : Type) [Fintype ι], card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.EliminationDerivation ι S (fun _ ↦ 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := card_eq_zero_iff.mp hι
    exact ⟨0, EliminationDerivation.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := exists_index_outside hι
    obtain ⟨X, hX⟩ := ih (Fin n) (card_fin n) (integerMatrixSubspaceImage (pivotEliminationMatrix e 0) S)
    have hX' : A.EliminationDerivation (Fin n) (integerMatrixSubspaceImage (pivotEliminationMatrix e 0) S) (fun j ↦ (fun _ ↦ (0 : ℝ)) (e (some j)))
        (fun j ↦ (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := EliminationDerivation.step e 0 S (fun _ ↦ (0 : ℝ)) 0 X 0 (fun j hj ↦ absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

/-- Constant coordinate weights admit a certificate whose real value is the weight times the rank. -/
theorem constant_weight_rank_certificate (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.EliminationDerivation ι S (fun _ ↦ α) 0 X (α * RankedSubspaceSystem.subspaceRank S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := exists_zero_weight_certificate (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

/-- Counts the nonzero entries in a specified matrix row. -/
def matrixRowSupportCount (g : Matrix κ ι ℤ) k := ∑ i, if g k i = 0 then 0 else 1

open Classical in
/-- Appends an identity block to the columns of an integer matrix. -/
def appendIdentityColumns {ι κ : Type} (g : Matrix κ ι ℤ) := Matrix.fromCols g (1 : Matrix κ κ ℤ)

/-- Extends an equivalence on an optional left index to a sum, placing the extra index in the left block. -/
def optionSumLeftEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i ↦ e (some i)) id)
  invFun := Sum.elim (fun i ↦ (e.symm i).map .inl) fun k ↦ some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

open Matrix in
omit [Fintype ι] in
theorem append_identity_mul_left_shear (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    appendIdentityColumns (g.submatrix id fun i ↦ e (some i)) *
      pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none)) = appendIdentityColumns g := by
  classical
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [appendIdentityColumns, pivotEliminationMatrix, optionSumLeftEquiv, mul_apply, one_apply]
  · simp [appendIdentityColumns, pivotEliminationMatrix, optionSumLeftEquiv, mul_apply, one_apply]

omit [Fintype κ] in
theorem row_support_eq_head_add_tail (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    matrixRowSupportCount g k = (if g k (e none) = 0 then 0 else 1) + matrixRowSupportCount (g.submatrix id fun i ↦ e (some i)) k := by
  unfold matrixRowSupportCount
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

open RankedSubspaceSystem Fintype in
/-- Transfers a certificate through a rank-preserving appended-identity matrix under entry bounds, accounting for row support and the logarithmic defect. -/
theorem exists_source_cert_of_append_identity {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      subspaceRank (integerMatrixSubspaceImage (appendIdentityColumns g) S) = subspaceRank S →
      A.EliminationDerivation κ (integerMatrixSubspaceImage (appendIdentityColumns g) S) b (fun k ↦ c k + matrixRowSupportCount g k) X y →
      ∃ X', X + A.matrixDefectLogSumENNReal (appendIdentityColumns g) S ≤ X' ∧ A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := card_eq_zero_iff.mp hι
    have ht : appendIdentityColumns g = reindexingPermutationMatrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [appendIdentityColumns, reindexingPermutationMatrix, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := elim_derivation_reindex_perm (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [matrixRowSupportCount]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := exists_index_outside hι
    have hImageSetIdentity : integerMatrixSubspaceImage (appendIdentityColumns (g.submatrix id fun i ↦ e (some i)))
        (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S) = integerMatrixSubspaceImage (appendIdentityColumns g) S := by
      rw [int_image_comp_eq_mul, append_identity_mul_left_shear]
    have hImageComparison := subspace_rank_matrix_map_le (castIntMatrix ℚ (appendIdentityColumns (g.submatrix id fun i ↦ e (some i))))
      (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S)
    have hAuxiliaryImageLe := subspace_rank_matrix_map_le (castIntMatrix ℚ (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none)))) S
    have hShearRankEq : subspaceRank (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S) = subspaceRank S := by
      change subspaceRank (integerMatrixSubspaceImage _ _) ≤ _ at hImageComparison
      rw [hImageSetIdentity, hlg] at hImageComparison
      exact le_antisymm hAuxiliaryImageLe hImageComparison
    have hTransferredCertificate : A.EliminationDerivation κ (integerMatrixSubspaceImage (appendIdentityColumns (g.submatrix id fun i ↦ e (some i)))
        (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S)) b
        (fun k ↦ (c k + if g k (e none) = 0 then 0 else 1) + matrixRowSupportCount (g.submatrix id fun i ↦ e (some i)) k) X y := by
      rw [hImageSetIdentity]
      convert h using 1
      funext k
      rw [row_support_eq_head_add_tail e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (card_fin n) (g.submatrix id fun i ↦ e (some i))
      (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S) (fun i ↦ a (e (some i)))
      (fun k ↦ c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki ↦ hab k _ hki) (by rw [hImageSetIdentity, hlg, hShearRankEq]) hTransferredCertificate
    have hCoefficientCondition : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k ↦ -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k ↦ -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (optionSumLeftEquiv e κ none) - Sum.elim a b (optionSumLeftEquiv e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [optionSumLeftEquiv, abs_neg] using hab k (e none) hk
    have hsub : A.EliminationDerivation (Fin n ⊕ κ) (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S)
        (fun j ↦ Sum.elim a b (optionSumLeftEquiv e κ (some j)))
        (fun j ↦ Sum.elim (0 : ι → ℕ) c (optionSumLeftEquiv e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k ↦ -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [optionSumLeftEquiv]
      · funext j
        rcases j with i | k <;> simp [optionSumLeftEquiv]
    have hs := EliminationDerivation.step (optionSumLeftEquiv e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y hCoefficientCondition hsub
    refine ⟨A.matrixDefectLogSumENNReal (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.matrixDefectLogSumENNReal (appendIdentityColumns g) S
          = X + A.matrixDefectLogSumENNReal (appendIdentityColumns (g.submatrix id fun i ↦ e (some i)) *
              pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S := by rw [append_identity_mul_left_shear]
        _ ≤ X + (A.matrixDefectLogSumENNReal (appendIdentityColumns (g.submatrix id fun i ↦ e (some i)))
              (integerMatrixSubspaceImage (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S) +
            A.matrixDefectLogSumENNReal (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S) := by
          gcongr
          exact matrixDefectLogSum_mul_le_add _ _ _
        _ ≤ X₁ + A.matrixDefectLogSumENNReal (pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [hShearRankEq]
      simp [optionSumLeftEquiv]

open Classical in
/-- Inserts a zero middle block while keeping the outer coordinate blocks. -/
def middleZeroInclusionMatrix (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (rightBlockInclusionMatrix κ μ)

omit [Fintype κ] in
theorem action_middle_zero_inclusion (x : ι ⊕ μ → A.M.W) : generated_subspace_action A.M.W (castIntMatrix ℚ (middleZeroInclusionMatrix ι κ μ)) x =
    Sum.elim (fun i ↦ x (.inl i)) (Sum.elim (fun _ ↦ 0) fun m ↦ x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [generated_subspace_action_apply, middleZeroInclusionMatrix, castIntMatrix, rightBlockInclusionMatrix, Fintype.sum_sum_type, Matrix.one_apply]

theorem middle_inclusion_transpose_mul_self [DecidableEq ι] [DecidableEq μ] : (middleZeroInclusionMatrix ι κ μ).transpose * middleZeroInclusionMatrix ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, middleZeroInclusionMatrix, rightBlockInclusionMatrix, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

open Matrix in
theorem append_identity_mul_middle_inclusion [DecidableEq μ] (g : Matrix κ ι ℤ) :
    appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ)) * middleZeroInclusionMatrix ι κ μ = fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [appendIdentityColumns, middleZeroInclusionMatrix, rightBlockInclusionMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem middle_inclusion_image_direct_sum (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    integerMatrixSubspaceImage (middleZeroInclusionMatrix ι κ μ) (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S') := by
  apply subspace_ext_mem
  intro x
  simp only [mem_subspace_map, mem_subspace_direct_sum, mem_subspace_bot_iff, action_middle_zero_inclusion]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i ↦ x (.inl i)) (fun m ↦ x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem generated_action_fromBlocks_apply [DecidableEq μ] (g : Matrix κ ι ℤ) z :
    generated_subspace_action A.M.W (castIntMatrix ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (generated_subspace_action A.M.W (castIntMatrix ℚ g) fun i ↦ z (.inl i)) fun m ↦ z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [generated_subspace_action_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem image_block_diagonal_direct_sum [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    integerMatrixSubspaceImage (Matrix.fromBlocks g 0 0 1) (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S' := by
  apply subspace_ext_mem
  intro x
  simp only [mem_subspace_map, mem_subspace_direct_sum, generated_action_fromBlocks_apply]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m ↦ x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem action_reindexingPermutationMatrix {ι κ} [Fintype ι] (e : ι ≃ κ) x :
    generated_subspace_action A.M.W (reindexingPermutationMatrix ℚ e) x = fun k ↦ x (e.symm k) := by
  funext k
  rw [generated_subspace_action_apply, Finset.sum_eq_single (e.symm k)]
  · simp [reindexingPermutationMatrix]
  · intro i _ hi
    have hk : e i ≠ k := fun h ↦ hi (by rw [← h]; simp)
    simp [reindexingPermutationMatrix, hk]
  · simp

theorem reindex_direct_sum_assoc (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    reindexShuktaSubspace (Equiv.sumAssoc ι κ μ).symm (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T S')) = shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) S' := by
  apply subspace_ext_mem
  intro x
  simp only [mem_subspace_map, mem_subspace_direct_sum, action_reindexingPermutationMatrix]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j ↦ x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem log_row_support_append_zero_rows (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + matrixRowSupportCount (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = matrixLogRowSupport g := by
  simp [matrixLogRowSupport, matrixRowSupportCount, Fintype.sum_sum_type, Finset.card_filter]
  congr!

open Matrix Function in
/-- Uses a graph matrix to compare a source subspace with its injective matrix image. -/
theorem graphComparison {g : Matrix κ ι ℤ} (hg : Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a'} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.EliminationDerivation (κ ⊕ μ) (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrixDefectLogSumENNReal g S ≤ X' ∧ y - matrixLogRowSupport g ≤ y' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (middleZeroInclusionMatrix ι κ μ).transpose * middleZeroInclusionMatrix ι κ μ = 1 := middle_inclusion_transpose_mul_self
  have hMiddleInclusionInjective : Injective (middleZeroInclusionMatrix ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (middleZeroInclusionMatrix ι κ μ).transpose.mulVec hx
    simpa [mulVec_mulVec, hsplit] using this
  have hinj : Injective (fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i ↦ x (.inl i)) = g.mulVec (fun i ↦ x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [fromBlocks_mulVec, comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [fromBlocks_mulVec, comp_def] using this
  have hA : integerMatrixSubspaceImage (appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ))) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')) =
      integerMatrixSubspaceImage (fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (shuktaSubspaceDirectSum S S') := by
    rw [← middle_inclusion_image_direct_sum, int_image_comp_eq_mul, append_identity_mul_middle_inclusion]
  have hlg : RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ))) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S'))) =
      RankedSubspaceSystem.subspaceRank (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')) := by
    rw [hA, rank_int_image_of_mulVec_injective hinj, ← middle_inclusion_image_direct_sum, rank_int_image_of_mulVec_injective hMiddleInclusionInjective]
  have hfb : A.matrixDefectLogSumENNReal (fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (shuktaSubspaceDirectSum S S') = A.matrixDefectLogSumENNReal g S := by
    unfold matrixDefectLogSumENNReal
    congr 1
    funext ℓ
    rw [localMatrixDefect_fromBlocks_diag, localMatrixDefect_eq_zero_of_left_inv ℓ (s := 1) (one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have hDefectEstimate : A.matrixDefectLogSumENNReal g S ≤
      A.matrixDefectLogSumENNReal (appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ))) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← append_identity_mul_middle_inclusion, ← middle_inclusion_image_direct_sum]
    exact (matrixDefectLogSum_mul_le_add _ _ _).trans_eq (by rw [matrixDefectLogSum_eq_zero_of_left_inv hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.proj_plane_norm_sq_ineq (matrixRowSupportCount (fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', hTransferredCertificate⟩ := exists_source_cert_of_append_identity (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (fromRows g (0 : Matrix μ ι ℤ)) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, image_block_diagonal_direct_sum]; exact h₁)
  have hp := hTransferredCertificate.reindexShuktaSubspace (Equiv.sumAssoc ι κ μ).symm
  rw [reindex_direct_sum_assoc] at hp
  refine ⟨X', y₁, (add_le_add le_rfl hDefectEstimate).trans hX', ?_, ?_⟩
  · rw [← log_row_support_append_zero_rows g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end MatrixDefectCalculus
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem EliminationDerivation.of_flat_and_left_projection {S} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.EliminationDerivation κ (flat S) a' c' X' y') (h : A.EliminationDerivation ι (leftProjectionSubspace S) a c X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  MatrixDefectCalculus.of_flat_and_left_projection h' S rfl h
theorem EliminationDerivation.constant_weight_rank_certificate (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.EliminationDerivation ι S (fun _ ↦ α) 0 X (α * RankedSubspaceSystem.subspaceRank S) :=
  MatrixDefectCalculus.constant_weight_rank_certificate α _ ι rfl S
theorem EliminationDerivation.graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    {S'} {a : ι → ℝ} {b : κ → ℝ} {a'}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.EliminationDerivation (κ ⊕ μ) (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrixDefectLogSumENNReal g S ≤ X' ∧ y - matrixLogRowSupport g ≤ y' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  MatrixDefectCalculus.graphComparison hg hab h
end ArithmeticShukta
end Shukta
end
end
end
