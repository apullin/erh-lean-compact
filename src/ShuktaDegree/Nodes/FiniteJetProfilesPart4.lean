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

/-- Sums the local matrix defects of origin evaluation over the finite range of jet orders. -/
def originEvaluationDefectSum ℓ := ∑ e ∈ Finset.range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1))

theorem origin_eval_defect_sum_nonneg ℓ : 0 ≤ originEvaluationDefectSum E ℓ :=
  Finset.sum_nonneg fun _ _ ↦ by simp [localMatrixDefectReal_eq_toReal]

open Real in
/-- The weighted origin defects are bounded by the node filtration degrees and the enlarged logarithmic budget. -/
theorem sum_origin_defects_le_node_budget {C₀ C : ℝ} (hC₀ : d.HasNodeDegreeAndReductionBounds C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.IsOffDivisor (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, originEvaluationDefectSum E ℓ * log ℓ ≤ ∑ v, d.D (E.z v) + C * E.totalWindowRadius ^ 2 * log (2 * E.H * E.totalWindowRadius) := by
  have hW := node_subspace_is_generated _ E.fin
  simp [originEvaluationDefectSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun e ↦ d.deg (E.divisorConstrainedLevel e) - d.deg (E.divisorConstrainedLevel (e + 1)) + 4 * mulLogTwiceNat (4 * E.totalWindowRadius)) fun e he ↦ ?_).trans ?_
  · have h2 := d.adjusted_degree_split_with_local_defect (.triv A) (ev 0 (e + 1)) (hW _) s disjoint_bot_right
    have h4 := HasRoutingSizeBound.degree_defect_le_of_entry_bound d (hW _) one_ne_zero (t := ev 0 (e + 1)) (by simp [eval_eq_linear_combination, pow_le_one₀])
    simp [mul_comm, d.adjusted_subspace_degree_trivial, integerMatrixKernelPart, cast_int_affine_eval_matrix, pullback_bot_homogeneous_evaluation h₀.1] at he h2 h4 ⊢
    rw [inf_comm, ← map_pullback_eq_range_inf, E.divisor_level_comap_off_divisor] at h2
    have h3 := d.degree_defect_ge_projective_height (hW e) (p := (0, 1)) isCoprime_one_right
    simp [ht, (by ext; simp [linearPolynomialMulMatrix] : linearPolynomialMulMatrix 1 0 e = castIntMatrix ℚ (linearPolynomialMulMatrix 1 0 e)), d.rat_degree_defect_int_cast, hW, HasRoutingSizeBound.defect_eq_comap_add_map_split d (by simpa using linear_mul_alpha_left_inverse_mul (1 : ℤ) 0 e)] at h2 h3
    linarith [d.nonpos _ (isGeneratedSubspace_map (castIntMatrix ℚ (ev 0 (e + 1))) (hW _)), monotone_log_size_bound (show e + 1 + 1 ≤ 4 * E.totalWindowRadius by omega),
      monotone_log_size_bound (show 2 * e + 1 ≤ 4 * E.totalWindowRadius by omega)]
    simpa [DivisorFiltrationData.IsOffDivisor, DivisorFiltrationData.windowLogLinearForm] using h₀
  rcases E.totalWindowRadius.eq_zero_or_pos with hR | hR
  · simp [hR, Finset.sum_nonneg fun v _ ↦ d.filtration_degree_nonneg (E.fin v)]
  have hH := IntegralNodeDegreeEstimates.one_le_height_of_positive_radius E hR
  rify at hH
  have hL := log_le_log (by positivity) (show (2 : ℝ) * (4 * E.totalWindowRadius) ≤ (2 * E.H * E.totalWindowRadius) ^ 3 by
    nlinarith [le_self_pow₀ (one_le_mul_of_one_le_of_one_le hH (Nat.one_le_cast.2 hR)) three_ne_zero])
  have h1 := (hC₀ E _ le_self_add hR).1
  have := log_natCast_nonneg (2 * E.H * E.totalWindowRadius)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub']
  simp [mulLogTwiceNat] at h1 hL this ⊢
  nlinarith [d.nonpos _ (hW 0), mul_nonneg (sub_nonneg.2 hC) this]

end Shukta.FiniteJetPairings
