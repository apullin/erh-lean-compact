module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import ShuktaDegree.Nodes.FiniteJetProfilesPart2
import ShuktaDegree.LatticeDegrees
import Filtration.Valued.ConvolutionMetric
import Filtration.Valued.OppositePairings

/-! Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Shukta.FiniteJetPairings
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem PolynomialFiltrations ArithmeticShukta MetricCone ValuedFiltration ShiftedRankCalculus RelativeRankSubspaceSystem

section FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏}

theorem shift_local_step_le_tensor_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) R i :
    v.T.approx_tensor_pow (i * q) (v.localSubspaceOrderHom (z.step (R - i))) ≤ v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1 := by
  have hC := fun S ↦ (v.pure S).1
  refine ((shift_le_shift_iff_closed _ (hC _) (hC _)).2 (v.localSubspaceOrderHom.monotone (by rcases eq_or_ne q 0 with rfl | hq <;> simp [zero_filtration_step, smul_filtration_step, *] : z.step (R - i) ≤ (q • z).step (q * (R - i))))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, ClosedSubspaceSystem.shift_add_closed _ _ (hC _)]
  exact (shift_le_shift_iff_closed _ (v.T.shift_mem_closed _ _ (hC _)) (v.T.lattice_le_closed _ (v.filtrationLift _).pt.2)).2
    ((v.finite_range_lift_spec _ (finite_range_step_smul hz q)).1 ⟨_, rfl⟩)

/-- A saturated subspace's centered point value bounds the shift-weighted rank after its shifted relative-rank loss is deducted. -/
theorem rank_shift_sub_rel_le_centered_value {S : v.T.Sub Unit} (hS : v.T.IsSaturatedSubspace S) z (q : ℝ≥0) R :
    (R - z.slopeMoment) * q * v.T.endomorphismRank S - (v.T.rel S (v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1)).toReal ≤
      v.T.latticeDegree S (v.centeredFiltrationLift (q • z)).pt.1 := by
  set 𝔫 := v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := shift_mem_lattice _ (v.filtrationLift _).pt.2
  have h := signed_rel_le_lattice_degree (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by simp [subspace_pow_unit_eq]) (by simp [shift_zero_closed hS.1])
    (by rw [rel_eq_rel_inf_right]; exact relative_rank_ne_top hS.1 hL)
  rw [signed_rel_rank_eq_neg_of_le inf_le_left, rel_eq_rel_inf_right] at h
  rw [FiltrationLift.centered_lift_eq_shift_by_mean, slope_moment_smul, show (q * z.slopeMoment : ℝ) = -((R - z.slopeMoment) * q) + R * q by ring,
    ClosedSubspaceSystem.shift_add_closed _ _ (v.T.lattice_le_closed _ (v.filtrationLift _).pt.2), lattice_degree_shift_lattice_add hS hL]
  linarith
end FiltrationLift

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

open Finset in
theorem sum_signed_jet_orders_eq_range (f : ℕ → ℝ) : ∑ i ∈ Ioc (-E.totalWindowRadius : ℤ) E.totalWindowRadius, f (E.signedRelRank i) =
    ∑ e ∈ range (2 * E.totalWindowRadius), f (e + 1) := by
  refine sum_nbij' (fun i ↦ (E.totalWindowRadius - i).toNat) (fun e ↦ E.totalWindowRadius - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp [DivisorFiltrationData.signedRelRank] at hx ⊢ <;> try omega
  congr 1; omega

open ENNReal RankedSubspaceSystem SaturatedGradedFamily Int DivisorFiltrationData

open Finset in
include d in
/-- The local finite jet pairing is bounded below by a centered profile term minus the sum of origin evaluation defects. -/
theorem finite_jet_pairing_ge_profile_term (h₀ : E.IsOffDivisor (0, 1)) (hu : u ≠ 0) (hoff : E.IsOffDivisor (u, 1)) (fin : A.IsFinitelyGeneratedFiltration z) (hz : IsBoundedIntegralFiltration z R) :
    padicValInt ℓ u * ((E.h A.mass).finiteJetPairing 1 z R - z.slopeMoment * ∑ v, (E.z v).slopeMoment) -
      2 * R * ∑ e ∈ range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1)) ≤
      (A.pl ℓ).b (E.evaluationFiber (u, 1)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  rw [local_filtration_value_eq_integer_sum ℓ (E.generated_fiber_eq_of_avoids_nodes hoff ▸ E.convolution_fiber_has_integral_cutoff hoff.1) _ (((A.pl ℓ).centered_lift_metric_and_slope _ z).2.1)]
  simp only [E.divisor_evaluation_filtration_step hoff]
  rw [sum_signed_jet_orders_eq_range E fun e ↦ A.localSubspacePointValue ℓ ((E.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix ((u : ℚ), 1) e)) _]
  set c : ℕ → ℝ := fun e ↦ (E.saturatedDivisorFamily e).finiteJetPairing 1 z R
  refine (le_of_eq ?_).trans (sum_le_sum (f := fun e ↦ padicValInt ℓ u * (c (e + 1) - z.slopeMoment * E.asymptoticSlope (e + 1)) -
      2 * R * A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1))) fun e _ ↦ ?_)
  · have hl := E.rank_divisor_level_above_width 0
    rw [zero_add] at hl
    have hs : ∑ e ∈ range (2 * E.totalWindowRadius), E.asymptoticSlope (e + 1) = E.totalWindowRadius + ∑ v, (E.z v).slopeMoment :=
      (sum_range_sub (fun e ↦ subspaceRank (E.divisorConstrainedLevel e)) _).trans (by simpa [subspace_eq_of_isEmpty_index (E.divisorConstrainedLevel 0) ⊥, subspace_rank_bot, A.mass, sum_add_distrib, totalWindowRadius, add_comm] using hl)
    simp only [sum_sub_distrib, ← mul_sum, hs]
    rw [FiniteGradedFamilyFiltration.finiteJetPairing, integral_congr_ae (g := fun a ↦ c (E.signedRelRank a) - if a ≤ 0 then z.slopeMoment else 0) ?_, integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius)]
    · have hneg : filter (fun i : ℤ ↦ (i : ℝ) ≤ 0) (Ioc (-E.totalWindowRadius : ℤ) E.totalWindowRadius) =
          Ioc (-E.totalWindowRadius : ℤ) 0 := by
        ext i; simp; omega
      simp only [mul_one, one_mul, sum_sub_distrib, sum_ite, hneg, card_Ioc,
        sum_const_zero, add_zero, sum_const, nsmul_eq_mul, sum_signed_jet_orders_eq_range E c, zero_sub, neg_neg, toNat_natCast]
      ring
    · intro a
      simp [DivisorFiltrationData.signedRelRank, ceil_le]
    · intro a ha
      have hidx : 2 * E.totalWindowRadius < E.signedRelRank a := by
        have : ⌈a⌉ ≤ -(E.totalWindowRadius : ℤ) := ceil_le.2 (by push_cast; linarith)
        simp only [DivisorFiltrationData.signedRelRank]; omega
      have hb : E.saturatedDivisorFamily (E.signedRelRank a) = SaturatedGradedFamily.const ⊤ := by
        unfold saturatedDivisorFamily SaturatedGradedFamily.const
        congr 1
        funext e'
        rw [E.divisor_generated_eq_top_of_radius_lt hidx, coordinate_product_top]
      simp [c, (ha.trans (by simp) : a ≤ 0), hb, finiteJetPairing, jet_fiber_const, asymptotic_rank_const_family, coordinate_product_top,
        integralStepWindow, rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i ↦ subspaceRank (z.step (R - i))),
        ← hz.degree_realization_endpoint_identity, RankedSubspaceSystem.totalValuation]
    · intro a ha
      have : (E.totalWindowRadius : ℤ) < ⌈a⌉ := lt_ceil.2 (by push_cast; linarith)
      have h := (E.saturatedDivisorFamily 0).rank_jet_fiber (g := 1) (by simp) (2 * R)
      simp [c, show E.signedRelRank a = 0 by simp only [DivisorFiltrationData.signedRelRank]; omega, finiteJetPairing, divisor_generated_rank_eq_slope, asymptoticSlope, not_le.2 ((by simp : (0:ℝ) ≤ _).trans_lt ha)] at h ⊢
      exact le_antisymm ((subspace_rank_mono inf_le_left).trans h.le) (subspace_rank_nonneg _)
    · filter_upwards [Measure.ae_ne volume 0] with a ha
      simp [lt_iff_le_and_ne, ha]
      rfl
  generalize e + 1 = e
  simp only [c]
  have key := local_eval_rel_le_of_jet_truncation (Γ := E.divisorConstrainedLevel e) (H := (E.saturatedDivisorFamily e).jetFiber 1 (2 * R))
    ℓ hu
    (fun i j hij ↦ z.anti (sub_le_sub_left (Nat.cast_le.2 hij) (R : ℝ)))
    (by convert hz.2.1 using 2; push_cast; ring)
    (fun i ↦ by rw [local_order_hom_eq_realization]; exact_mod_cast shift_local_step_le_tensor_point (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (by simp [integerMatrixSubspaceImage, cast_int_affine_eval_matrix, E.divisor_eval_rank_eq_increment hoff, E.divisor_eval_rank_eq_increment h₀])
    (by simp [integerMatrixSubspaceImage, jetFiber, cast_int_truncation_matrix, homogeneous_substitution_matrix_one]; exact le_iSup_of_le e (matrix_map_le_iff_le_comap.2 ((E.divisor_level_le_generated_of_le le_rfl).trans (le_matrix_comap_map _ _))))
    (by unfold integerMatrixSubspaceImage; rw [cast_int_jet_shift]; exact jet_fiber_polynomial_map_le _ (by simp) _ _)
  simp only [integerMatrixSubspaceImage, cast_int_affine_eval_matrix] at key
  have hD := mul_ne_top (natCast_ne_top (2 * R)) (localMatrixDefect_ne_top_of_logSum ℓ (d.summable (ev 0 e) _ (node_subspace_is_generated _ E.fin e)))
  have hRealMeasureMass := toReal_mono (add_ne_top.2 ⟨hD, ofReal_ne_top⟩) key
  rw [toReal_add (ne_top_of_le_ne_top (add_ne_top.2 ⟨hD, ofReal_ne_top⟩) (le_self_add.trans key)) ofReal_ne_top,
    toReal_add hD ofReal_ne_top,
    toReal_mul, toReal_ofReal (by simp [mul_nonneg, subspace_rank_nonneg]),
    toReal_ofReal (by simp [mul_nonneg, subspace_rank_nonneg]),
    toReal_natCast, rank_jet_fiber _ (by simp), divisor_generated_rank_eq_slope] at hRealMeasureMass
  rw [localSubspacePointValue, local_order_hom_eq_realization]
  refine le_trans ?_ (rank_shift_sub_rel_le_centered_value (A.pl ℓ) ((A.pl ℓ).pure _) _ _ R)
  rw [(A.pl ℓ).local_subspace_rank_eq_val, lattice_val_eq_subspace_rank, E.divisor_eval_rank_eq_increment hoff, ← local_order_hom_eq_realization, finiteJetPairing, integralStepWindow, divisor_generated_rank_eq_slope, localMatrixDefectReal_eq_toReal]
  push_cast at *
  linarith

end Shukta.FiniteJetPairings
