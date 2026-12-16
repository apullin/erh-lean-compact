module

public import TensorValuation.Graph.IntegralRestrictions
public import ShuktaDegree.Nodes.RationalMatrixBounds
import RankedSubspace.GradedSubquotients
import RankedSubspace.ConstraintRealization

/-! Controls adjusted degree under multiplication by a vanishing form and bounds binary evaluation defects using height and power-row corrections. -/

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub
local notation "coordinateProduct" => _root_.Shukta.PolynomialFiltrations.coordinateProduct
variable {A} (d : ShuktaDegree A) {p : ℤ × ℤ}

theorem one_le_max_natAbs_of_coprime (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra!
  exact not_isCoprime_zero_zero (by convert h <;> omega)

theorem projective_height_eq_log_snd (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

/-- Multiplication by the primitive vanishing form lowers adjusted degree by rank times projective height up to a dimension error. -/
theorem linear_mul_adjusted_degree_le ν (h : IsCoprime p.1 p.2) {e} {S} (hS : A.IsGeneratedSubspace S) :
    d.localPointAdjustedDegree ν (integerMatrixSubspaceImage (linearPolynomialMulMatrix p.2 (-p.1) e) S) ≤ d.localPointAdjustedDegree ν S - RankedSubspaceSystem.subspaceRank S * ht p + 2 * mulLogTwiceNat (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inv_linear_mul_of_coprime h.symm.neg_right e
  have split := d.defect_eq_comap_add_map_split ν hs hS
  have low := d.degree_defect_ge_projective_height hS h
  rw [← Int.cast_neg, ← cast_int_linear_mul_matrix, d.rat_degree_defect_int_cast hS] at low
  linarith

/-- The integer evaluation defect is bounded by degree times height times image rank, with a dimension error. -/
theorem binary_eval_degree_defect_le (h : IsCoprime p.1 p.2) {j} {S} (hS : A.IsGeneratedSubspace S) :
    d.integerMatrixDegreeDefect S (homogeneousEvaluationMatrix p (j + 1)) ≤ j * ht p * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) + 2 * mulLogTwiceNat (j + 2) := by
  let N : ℝ := (max p.1.natAbs p.2.natAbs : ℕ)
  have bound := d.rat_degree_defect_le_of_entry_bound hS (t := homogeneousEvaluationMatrix (intPairToRatPair p) (j + 1))
    (N := N ^ j) (pow_pos (Nat.cast_pos.2 (one_le_max_natAbs_of_coprime h)) j) (by
      intro _ i
      simp [homogeneousEvaluationMatrix, intPairToRatPair, abs_mul, abs_pow]
      calc
        _ ≤ N ^ (i : ℕ) * N ^ (j - i) := by
          gcongr <;> simp [N, ← Int.cast_abs, ← Nat.cast_natAbs]
        _ = _ := by rw [← pow_add]; congr 1; omega)
  rw [← cast_int_binary_eval_matrix, d.rat_degree_defect_int_cast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at bound
  unfold ht
  linarith

open Int Real in
/-- A dominant second coordinate bounds the evaluation defect by a height term, a restricted power-row correction, and a dimension error. -/
theorem eval_degree_defect_le_row_correction (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.IsFinitelyGeneratedFiltration z)
    (hz : IsBoundedIntegralFiltration z R) {j : ℕ} {S} (hS : A.IsGeneratedSubspace S)
    (le : S ≤ coordinateProduct fun i : Fin (j + 1) ↦ z.step (R - i)) :
    d.integerMatrixDegreeDefect S (homogeneousEvaluationMatrix p (j + 1)) ≤
      (j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)|) * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) +
      d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix (p.2 / p.1) R) (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) + 3 * mulLogTwiceNat (2 * R + 1 + (j + 1)) := by
  let a : ℚ := p.1
  let b : ℚ := p.2
  let s := a / b
  have hp2 : p.2 ≠ 0 := by omega
  have b0 : b ≠ 0 := cast_ne_zero.2 hp2
  have s0 : s ≠ 0 := div_ne_zero (cast_ne_zero.2 h₀) b0
  -- Column k uses the row for level R - k, clamped at the top step -R.
  let idx (k : Fin (j + 1)) : Fin (2 * R + 1) := ⟨2 * R - k, by omega⟩
  let g := Matrix.of fun i k ↦ if i = idx k then s ^ ((k : ℕ) - 2 * R) else 0
  let T := castIntMatrix ℚ (homogeneousEvaluationMatrix p (j + 1))
  let q := b ^ j * s ^ R
  have factor : T = q • (rationalPowerRowMatrix (b / a) R * g) := by
    simp only [T, cast_int_binary_eval_matrix]
    ext _ k
    simp [q, homogeneousEvaluationMatrix, intPairToRatPair, Matrix.mul_apply, rationalPowerRowMatrix, g, mul_ite]
    trans b ^ j * s ^ (k : ℕ)
    · rw [pow_sub₀ b b0 (by omega : (k : ℕ) ≤ j)]
      simp only [s, a, div_pow]
      field_simp
    · rw [show b / a = s⁻¹ from (inv_div a b).symm, inv_zpow', mul_assoc]
      simp_rw [← zpow_natCast, ← zpow_add₀ s0]
      congr 2
      simp [idx]
      omega
  have bound := d.row_defect_le_restricted_of_factor
    (t := rationalPowerRowMatrix (b / a) R) (t' := T) (q := q) (g := g)
    (integer_step_direct_sum_generated fin R) hS (by simp [q, b0, s0])
    (by
      have small : |(s : ℝ)| ≤ 1 := by
        simp only [s, Rat.cast_div, abs_div]
        refine div_le_one_of_le₀ ?_ (abs_nonneg _)
        simpa [a, b, ← Int.cast_abs, ← Nat.cast_natAbs] using h.le
      intro i k
      simp only [g, Matrix.of_apply]
      split <;> simp [abs_pow, pow_le_one₀ (abs_nonneg _) small])
    ((subspace_map_mono g le).trans (by
      rintro _ ⟨x, hx, rfl⟩
      refine (mem_coordinate_product_iff _ _).2 fun i ↦ sum_smul_columns_mem fun k ↦ ?_
      simp only [g, Matrix.of_apply]
      split
      · subst i
        refine Submodule.smul_mem _ _ ?_
        obtain hk | hk := le_or_gt (k : ℕ) (2 * R)
        · rw [show ((idx k : ℕ) : ℝ) - R = R - (k : ℕ) by simp [idx, Nat.cast_sub hk]; ring]
          exact (mem_coordinate_product_iff _ _).1 hx k
        · simp [idx, Nat.sub_eq_zero_of_le hk.le, hz.2.1]
      · simp))
    (by simp [factor])
  have hlog : log |(q : ℝ)| =
      j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)| := by
    push_cast [q, s, a, b]
    simp [projective_height_eq_log_snd h, log_pow, log_mul, log_div, h₀, hp2]
    ring
  simp only [T, d.rat_degree_defect_int_cast hS, Fintype.card_fin, hlog] at bound
  linarith

theorem generated_space_le_jet_coeff_product {k} (E : IntegralNodeFamily A k) {v} (h : E.integralNodeMatrices v = 1) e :
    E.divisorConstrainedLevel e ≤ coordinateProduct fun j : Fin e ↦ (E.z v).step (E.R v - j) := by
  exact (iInf_le _ v).trans_eq (by rw [E.cast v, h, HasRoutingSizeBound.int_matrix_cast_one,
    homogeneous_substitution_matrix_one, subspace_map_one])

open Real in
theorem dimension_error_le_log_bound R : (2 * R : ℕ) * (5 * mulLogTwiceNat (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [mulLogTwiceNat]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl := log_le_log (y := (2 * (R : ℝ)) ^ 4)
    (show 0 < 2 * (4 * (R : ℝ) + 1) by positivity)
    (by nlinarith [le_self_pow₀ hR' (by decide : 4 ≠ 0)])
  simp [log_pow] at hl
  push_cast [mulLogTwiceNat]
  calc
    _ ≤ (2 * R : ℝ) * (5 * ((5 * R) * (4 * log (2 * R)))) := by
      have := log_nonneg (show (1 : ℝ) ≤ 2 * (4 * R + 1) by linarith)
      gcongr; linarith
    _ = _ := by ring

end NodeDegreeTelescoping
end Shukta
