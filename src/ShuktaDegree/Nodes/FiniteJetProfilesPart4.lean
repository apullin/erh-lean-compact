module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import ShuktaDegree.Nodes.FiniteJetProfilesPart2
import ShuktaDegree.AdelicConstruction

/-! Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints. -/

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub PolynomialFiltrations ArithmeticShukta
variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k)

/-- Embeds integer coefficient vectors into the next jet order by multiplication by the polynomial variable. -/
abbrev intMulXEmbedding e : Matrix (Fin (e + 1)) (Fin e) ℤ := linearPolynomialMulMatrix 1 0 e

theorem cast_int_mul_X_embedding (e : ℕ) : castIntMatrix ℚ (intMulXEmbedding e) = linearPolynomialMulMatrix 1 0 e := by
  ext
  simp [castIntMatrix, intMulXEmbedding, linearPolynomialMulMatrix, apply_ite]

theorem succ_selector_mul_X_embedding (e : ℕ) : coordinateSelectorMatrix ℤ (Fin.succ : Fin e → Fin (e + 1)) * intMulXEmbedding e = 1 := by
  ext
  simp [selector_matrix_mul_eq_submatrix, intMulXEmbedding, linearPolynomialMulMatrix, Matrix.one_apply, Fin.ext_iff]

theorem origin_eval_kernel_eq_mul_X_image (h₀ : E.IsOffDivisor (0, 1)) (e : ℕ) :
    integerMatrixKernelPart (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1)) = integerMatrixSubspaceImage (intMulXEmbedding e) (E.divisorConstrainedLevel e) := by
  have hoff : E.IsOffDivisor (0, -1) := ⟨by simp, fun v ↦ by simpa [DivisorFiltrationData.windowLogLinearForm] using h₀.2 v⟩
  have hbot := pullback_bot_homogeneous_evaluation (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [integerMatrixKernelPart, integerMatrixSubspaceImage, cast_int_affine_eval_matrix, Int.cast_zero, hbot, cast_int_mul_X_embedding]
  rw [← DivisorFiltrationData.divisor_level_comap_off_divisor (D := E.toDivisorFiltrationData) hoff e, map_pullback_eq_range_inf, inf_comm]

theorem deg_mul_X_image_le {e} {S} (hS : A.IsGeneratedSubspace S) :
    d.deg (integerMatrixSubspaceImage (intMulXEmbedding e) S) ≤ d.deg S + 2 * mulLogTwiceNat (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := coordinateSelectorMatrix ℤ Fin.succ
  have hT : A.IsGeneratedSubspace (integerMatrixSubspaceImage (intMulXEmbedding e) S) := isGeneratedSubspace_map _ hS
  have hChangeOfBasisEq : integerMatrixSubspaceImage p (integerMatrixSubspaceImage (intMulXEmbedding e) S) = S := by
    rw [integerMatrixSubspaceImage, integerMatrixSubspaceImage, subspace_map_map_eq_mul, cast_int_left_inverse ℚ (succ_selector_mul_X_embedding e), subspace_map_one]
  have hnorm : HasBoundedRatMatrixEntries (castIntMatrix ℚ p) 1 := fun i j ↦ by
    simp [castIntMatrix, p, coordinateSelectorMatrix]
    split_ifs <;> simp
  have statusFlagWeight := d.rat_degree_defect_le_of_entry_bound hT one_pos hnorm
  rw [d.rat_degree_defect_int_cast hT] at statusFlagWeight
  simp [ShuktaDegree.integerMatrixDegreeDefect, hChangeOfBasisEq, show e + 1 + e = 2 * e + 1 by ring] at statusFlagWeight
  have hDefectEstimate : 0 ≤ A.matrixDefectLogSum p (integerMatrixSubspaceImage (intMulXEmbedding e) S) := by simp [eq_of_dual_action_on_basis (d.summable _ _ hT)]
  linarith [d.nonpos _ (isGeneratedSubspace_int_kernel_part p hT)]

theorem origin_eval_degree_defect_le {e} {S} (hS : A.IsGeneratedSubspace S) : d.integerMatrixDegreeDefect S (ev 0 e) ≤ 2 * mulLogTwiceNat (e + 1) := by
  have hnorm : HasBoundedRatMatrixEntries (castIntMatrix ℚ (ev 0 e)) 1 := fun k i ↦ by
    simp [castIntMatrix, eval_eq_linear_combination, abs_pow, pow_le_one₀]
  simpa [d.rat_degree_defect_int_cast hS] using d.rat_degree_defect_le_of_entry_bound hS one_pos hnorm

/-- The adelic origin evaluation defect is bounded by the decrease in section degree at the next order plus a dimension error. -/
theorem origin_eval_defect_le_deg_difference (h₀ : E.IsOffDivisor (0, 1)) (e : ℕ) : A.matrixDefectLogSum (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1)) ≤
    d.deg (E.divisorConstrainedLevel e) - d.deg (E.divisorConstrainedLevel (e + 1)) + 4 * mulLogTwiceNat (2 * e + 2) := by
  have hW := node_subspace_is_generated E.toDivisorFiltrationData E.fin
  have hKernelCondition := origin_eval_kernel_eq_mul_X_image E h₀ e ▸ deg_mul_X_image_le d (hW e)
  have statusFlagWeight := origin_eval_degree_defect_le d (hW (e + 1))
  unfold ShuktaDegree.integerMatrixDegreeDefect at statusFlagWeight
  linarith [d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ (ev 0 (e + 1))) (hW (e + 1))),
    monotone_log_size_bound (show e + 1 + 1 ≤ 2 * e + 2 by omega), monotone_log_size_bound (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem one_le_height_of_positive_radius (hR : 1 ≤ E.totalWindowRadius) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [DivisorFiltrationData.totalWindowRadius, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.integralNodeMatrices v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

open Real in
theorem dimension_error_le_log_bound {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * mulLogTwiceNat (4 * R)) ≤ 96 * R ^ 2 * log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hSizeComparedToOne : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hPositiveScaleFactor : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le hSizeComparedToOne hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) hSizeComparedToOne,
      mul_le_mul h h zero_le_one (by positivity)]
  have log_node_abs_le_sq := log_le_log (by positivity) hPositiveScaleFactor
  simp only [mulLogTwiceNat, log_pow] at log_node_abs_le_sq ⊢
  push_cast at log_node_abs_le_sq ⊢
  nlinarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

/-- Sums the local matrix defects of origin evaluation over the finite range of jet orders. -/
def originEvaluationDefectSum ℓ := ∑ e ∈ Finset.range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1))

theorem origin_eval_defect_sum_nonneg ℓ : 0 ≤ originEvaluationDefectSum E ℓ :=
  Finset.sum_nonneg fun _ _ ↦ by simp [localMatrixDefectReal_eq_toReal]

open Finset Real in
/-- The weighted sum of origin evaluation defects is bounded by the negative terminal section degree plus a grid-size correction. -/
theorem sum_origin_defects_le_terminal_deg (h₀ : E.IsOffDivisor (0, 1)) s :
    ∑ ℓ ∈ s, originEvaluationDefectSum E ℓ * log ℓ ≤ -d.deg (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) + 2 * E.totalWindowRadius * (4 * mulLogTwiceNat (4 * E.totalWindowRadius)) := by
  have hW := node_subspace_is_generated E.toDivisorFiltrationData E.fin
  simp only [originEvaluationDefectSum, mul_comm _ (log _), mul_sum]
  rw [sum_comm]
  refine (sum_le_sum
    (g := fun e ↦ d.deg (E.divisorConstrainedLevel e) - d.deg (E.divisorConstrainedLevel (e + 1)) + 4 * mulLogTwiceNat (4 * E.totalWindowRadius)) fun e he ↦ ?_).trans ?_
  · have h := origin_eval_defect_le_deg_difference d E h₀ e
    unfold matrixDefectLogSum at h
    linarith [(summable_log_mul_localMatrixDefect (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ ↦
      mul_nonneg (log_natCast_nonneg _) (by simp [localMatrixDefectReal_eq_toReal]),
      monotone_log_size_bound (show 2 * e + 2 ≤ 4 * E.totalWindowRadius by simp at he; omega)]
  · rw [sum_add_distrib, sum_range_sub' (fun e ↦ d.deg (E.divisorConstrainedLevel e)), sum_const,
      card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

open Real in
/-- The weighted origin defects are bounded by the node filtration degrees and the enlarged logarithmic budget. -/
theorem sum_origin_defects_le_node_budget {C₀ C : ℝ} (hC₀ : d.HasNodeDegreeAndReductionBounds C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.IsOffDivisor (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, originEvaluationDefectSum E ℓ * log ℓ ≤ ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * log (2 * E.H * E.totalWindowRadius) := by
  rcases Nat.eq_zero_or_pos E.totalWindowRadius with hR | hR
  · simp [originEvaluationDefectSum, hR, Finset.sum_nonneg fun v _ ↦ d.filtration_degree_nonneg (E.fin v)]
  have hH := one_le_height_of_positive_radius E hR
  have hL : 0 ≤ log (2 * E.H * E.totalWindowRadius) := log_nonneg (by norm_cast; nlinarith)
  have hUniformPointwiseBound := (hC₀ E (2 * E.totalWindowRadius) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at hUniformPointwiseBound
  nlinarith [sum_origin_defects_le_terminal_deg d E h₀ s, dimension_error_le_log_bound hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.totalWindowRadius : ℝ)) hL)]

end Shukta.FiniteJetPairings
