module

public import TensorValuation.Graph.IntegralRestrictions
import ShuktaDegree.LatticeDegrees

/-! Bounds prime-local node evaluation values and centered filtration pairings by local matrix defects. -/

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace NodeDegreeTelescoping
open ArithmeticShukta PolynomialFiltrations SubspaceSystem.Sub ClosedSubspaceSystem
variable {A : ArithmeticShukta} (ℓ : Nat.Primes)

open ValuedFiltration in
theorem shifted_local_step_le_tensor_point {z} (hz : A.IsFinitelyGeneratedFiltration z) (q : ℕ) R j :
    (A.pl ℓ).T.approx_tensor_pow (j * q) (A.localSubspaceOrderHom ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.approx_tensor_pow (R * q) ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • z)).pt.1 := by
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.local_order_hom_eq_realization]
  have hC := fun S ↦ (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, zero_filtration_step], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, zero_smul_cone_point, zero_filtration_step]
      split_ifs <;> simp
    · have hs := smul_filtration_step (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ ↦ ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (shift_le_shift_iff_closed (R * q) (P.T.shift_mem_closed _ _ (hC _)) (P.T.lattice_le_closed Unit (P.filtrationLift y).pt.2)).2
    (((shift_le_shift_iff_closed _ (hC _) (hC _)).2 (P.localSubspaceOrderHom.monotone hle)).trans ((P.finite_range_lift_spec y hfin).1 ⟨_, rfl⟩))
  rw [← ClosedSubspaceSystem.shift_add_closed _ _ (hC _)] at h2
  convert h2 using 2
  ring

section
local notation "coordinateProduct" => PolynomialFiltrations.coordinateProduct

/-- The localized evaluation image of jet coefficients lies below the tensor shift of the point of the valuation-scaled filtration. -/
theorem local_eval_image_le_tensor_point {z} (hz : A.IsFinitelyGeneratedFiltration z) {u} (hu : u ≠ 0) (u' : ℤ) R e :
    (A.localSubspaceOrderHom ℓ (coordinateProduct fun j : Fin e ↦ z.step (R - j))).map (homogeneousEvaluationMatrix (u, u') e) ≤
      (A.pl ℓ).T.approx_tensor_pow (R * padicValInt ℓ u) ((A.pl ℓ).filtrationLift ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have hPowerOrMembershipBound : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n ↦ by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [loc_box_subspace_eq_inf_comap]
  rintro _ ⟨x, hx, rfl⟩
  refine sum_smul_columns_mem (i := ()) fun j ↦ mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) ?_ _
  have hm := smul_mem_scalar_matrix_image (N := A.localSubspaceOrderHom ℓ (z.step (R - j))) (x := fun _ ↦ x j) (by
    simpa [generated_subspace_action, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      mem_subspace_pullback.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.local_scalar_map_eq_valuation_shift ℓ _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ (pow_ne_zero _ hu), hPowerOrMembershipBound] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (shifted_local_step_le_tensor_point ℓ hz (padicValInt ℓ u) R j) hm

end

variable {k : ℕ} (E : IntegralNodeFamily A k) {p : ℤ × ℤ}

theorem local_section_eval_le_node_point (hp : E.IsOffDivisor (intPairToRatPair p)) v e :
    (A.localSubspaceOrderHom ℓ (E.divisorConstrainedLevel e)).map (homogeneousEvaluationMatrix p e) ≤ (A.pl ℓ).T.approx_tensor_pow (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).filtrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.divisorConstrainedLevel e ≤
      integerMatrixSubspaceImage (homogeneousSubstitutionMatrix (E.integralNodeMatrices v) e) (PolynomialFiltrations.coordinateProduct fun j : Fin e ↦ (E.z v).step (E.R v - j)) := by
    rw [integerMatrixSubspaceImage, cast_int_binary_basis_matrix, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (subspace_map_mono _ ((A.localSubspaceOrderHom ℓ).monotone hG)) ?_
  rw [loc_int_image_of_left_inv ℓ (binary_basis_adjugate_mul_eq_one (E.one v) e), subspace_map_map_eq_mul, evaluation_matrix_mul_substitution]
  exact local_eval_image_le_tensor_point ℓ (E.fin v) (node_int_eval_ne_zero_of_off_nodes E hp v) _ _ e

/-- A local matrix defect bounds the rank-weighted contribution after subtracting the corresponding local point value. -/
theorem local_pairing_le_matrix_defect (d : ShuktaDegree A) {ι : Type} [Fintype ι] {t} {S : A.M.Sub ι} (hS : A.IsGeneratedSubspace S)
    {n} {ϑ : ℝ} (h : (A.localSubspaceOrderHom ℓ S).map t ≤ (A.pl ℓ).T.approx_tensor_pow ϑ n.pt.1) :
    ϑ * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) - A.localSubspacePointValue ℓ (integerMatrixSubspaceImage t S) n ≤ A.localMatrixDefectReal ℓ t S := by
  have hP := (A.local_image_pure_and_rank_eq ℓ (integerMatrixSubspaceImage t S)).1
  have hX := A.local_matrix_image_le ℓ t S
  have hn := shift_mem_lattice ϑ n.pt.2
  have key := signed_rel_le_lattice_degree hP hn (φ := 0) (by rwa [subspace_pow_unit_eq])
    (by rwa [neg_zero, shift_zero_closed hP.1]) (localMatrixDefect_ne_top_of_logSum ℓ (d.summable t S hS))
  rw [signedRelRank, (A.pl ℓ).T.rel_eq_zero_of_le hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, lattice_degree_shift_lattice_add hP n.pt.2, (A.local_image_pure_and_rank_eq ℓ _).2] at key
  delta localSubspacePointValue; rw [localMatrixDefectReal]; linarith

/-- The local defect bounds the node evaluation rank weighted by the centered radius and valuation, after subtracting the local point value. -/
theorem node_point_value_le_local_defect (d : ShuktaDegree A) (hp : E.IsOffDivisor (intPairToRatPair p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).slopeMoment) * padicValInt ℓ (E.u v p) * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e)) -
      A.localSubspacePointValue ℓ (integerMatrixSubspaceImage (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localMatrixDefectReal ℓ (homogeneousEvaluationMatrix p e) (E.divisorConstrainedLevel e) := by
  refine local_pairing_le_matrix_defect ℓ d (node_subspace_is_generated E.toDivisorFiltrationData E.fin e) ?_
  rw [(A.pl ℓ).centered_lift_eq_shift_by_mean, ← ClosedSubspaceSystem.shift_add_closed _ _ ((A.pl ℓ).T.lattice_le_closed Unit ((A.pl ℓ).filtrationLift _).pt.2), ValuedFiltration.slope_moment_smul]
  convert local_section_eval_le_node_point ℓ E hp v e using 2
  push_cast
  ring

open Real in
/-- The absolute prime-weighted pairing is bounded by the valuation, log prime, and product of centered filtration norms. -/
theorem abs_prime_pairing_le_norm_mul u y z :
    |A.primeValuationFiltrationPairing ℓ u y z| ≤ padicValInt ℓ u * log ℓ * (radialNorm z.centerBySlopeMoment * radialNorm y.centerBySlopeMoment) := by
  have hl : 0 ≤ log ℓ := log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).abs_busemann_le_norm_mul_dist y ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_centered_lift_origin, ValuedFiltration.centered_filtration_smul, radial_norm_smul] at h1
  rw [primeValuationFiltrationPairing, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end NodeDegreeTelescoping
end Shukta
