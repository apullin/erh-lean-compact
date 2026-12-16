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
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem projective_height_eq_log_snd (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem binary_eval_entries_le_height_pow p j :
    HasBoundedRatMatrixEntries (homogeneousEvaluationMatrix (intPairToRatPair p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx ↦ by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [homogeneousEvaluationMatrix, intPairToRatPair, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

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
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast one_le_max_natAbs_of_coprime h) _
  have up := d.rat_degree_defect_le_of_entry_bound hS pos (binary_eval_entries_le_height_pow p j)
  rw [← cast_int_binary_eval_matrix, d.rat_degree_defect_int_cast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toEquivariantLimitData (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j ↦ if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem bounded_power_row_factor_entries {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : HasBoundedRatMatrixEntries (toEquivariantLimitData s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toEquivariantLimitData]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem power_row_factor_maps_into_step_sum {z : A.M.F} {R} (hz : IsBoundedIntegralFiltration z R) s e :
    (coordinateProduct fun j : Fin e ↦ z.step (R - j)).map (toEquivariantLimitData s R e) ≤ integerStepDirectSum z R := by
  refine subspace_le_iff_mem_imp.2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  rw [mem_coordinate_product_iff] at hx
  refine (mem_coordinate_product_iff _ _).2 fun i ↦ sum_smul_columns_mem fun j ↦ ?_
  simp only [toEquivariantLimitData]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_subspace_top _
  · rw [zero_smul]
    exact Submodule.zero_mem _

/-- The binary evaluation matrix factors as a scalar times a rational power row composed with a coefficient matrix. -/
theorem binary_eval_eq_power_row_factor {a b} (ha : a ≠ 0) (hb : b ≠ 0) R j : homogeneousEvaluationMatrix (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (rationalPowerRowMatrix (b / a) R * toEquivariantLimitData (a / b) R (j + 1)) := by
  have hx := div_ne_zero ha hb
  ext _ k
  have hk := Nat.lt_succ_iff.1 k.2
  simp only [homogeneousEvaluationMatrix, Matrix.smul_apply, Matrix.mul_apply, rationalPowerRowMatrix, toEquivariantLimitData, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi ↦ by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

open Int Real in
/-- A dominant second coordinate bounds the evaluation defect by a height term, a restricted power-row correction, and a dimension error. -/
theorem eval_degree_defect_le_row_correction (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.IsFinitelyGeneratedFiltration z)
    (hz : IsBoundedIntegralFiltration z R) {j : ℕ} {S} (hS : A.IsGeneratedSubspace S)
    (le : S ≤ coordinateProduct fun i : Fin (j + 1) ↦ z.step (R - i)) :
    d.integerMatrixDegreeDefect S (homogeneousEvaluationMatrix p (j + 1)) ≤
      (j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)|) * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) +
      d.rationalRowRestrictedDefect (integerStepDirectSum z R) (rationalPowerRowMatrix (p.2 / p.1) R) (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p (j + 1)) S) + 3 * mulLogTwiceNat (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e ↦ by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := cast_ne_zero.2 h₀
  have boundWitness : (p.2 : ℚ) ≠ 0 := cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 boundWitness), ← cast_abs, ← cast_abs, cast_le, abs_eq_natAbs,
      abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ boundWitness) (pow_ne_zero _ (div_ne_zero a0 boundWitness))
  have up := d.row_defect_le_restricted_of_factor (t := rationalPowerRowMatrix ((p.2 : ℚ) / p.1) R) (t' := homogeneousEvaluationMatrix (intPairToRatPair p) (j + 1)) (integer_step_direct_sum_generated fin R)
    hS q0 (bounded_power_row_factor_entries small R (j + 1)) ((subspace_map_mono _ le).trans (power_row_factor_maps_into_step_sum hz _ _))
    (by rw [show intPairToRatPair p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, binary_eval_eq_power_row_factor a0 boundWitness, sub_self, subspace_pullback_zero]; exact le_top)
  rw [← cast_int_binary_eval_matrix, d.rat_degree_defect_int_cast hS, Fintype.card_fin, Fintype.card_fin] at up
  have log_node_abs_le_sq : log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (cast_ne_zero.2 h₀)
    have val_table_size_le_pow : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (cast_ne_zero.2 h₂)
    rw [projective_height_eq_log_snd h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, log_mul (pow_ne_zero _ val_table_size_le_pow) (pow_ne_zero _ (div_ne_zero a1 val_table_size_le_pow)),
      log_pow, log_pow, log_div a1 val_table_size_le_pow, log_div val_table_size_le_pow a1]
    ring
  rw [log_node_abs_le_sq] at up
  linarith

theorem generated_space_le_jet_coeff_product {k} (E : IntegralNodeFamily A k) {v} (h : E.integralNodeMatrices v = 1) e :
    E.divisorConstrainedLevel e ≤ coordinateProduct fun j : Fin e ↦ (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, castIntMatrix, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, homogeneous_substitution_matrix_one, subspace_map_one]

open Real in
theorem dimension_error_le_log_bound R : (2 * R : ℕ) * (5 * mulLogTwiceNat (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [mulLogTwiceNat]
  have hRadiusBoundOrEq : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hFirstCoordinateCase : 0 ≤ log (2 * R) := log_nonneg (by linarith)
  have hExponentNonneg : 0 ≤ log (2 * ((4 * R + 1 : ℕ) : ℝ)) := log_nonneg (by push_cast; linarith)
  have hLogDegreeErrorLe : log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * log (2 * R) := by
    rw [show (4 : ℝ) * log (2 * R) = log ((2 * R) ^ 4) by rw [log_pow]; norm_num]
    refine log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul hRadiusBoundOrEq hRadiusBoundOrEq zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [mulLogTwiceNat]
  push_cast at hExponentNonneg hLogDegreeErrorLe ⊢
  nlinarith [mul_le_mul_of_nonneg_left hLogDegreeErrorLe (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) hFirstCoordinateCase]

end NodeDegreeTelescoping
end Shukta
