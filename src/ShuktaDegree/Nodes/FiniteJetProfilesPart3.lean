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
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem PolynomialFiltrations ArithmeticShukta MetricCone

section FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {z : ValuedFiltration 𝔏}

theorem step_le_smul_step_mul (z : ValuedFiltration 𝔏) (q : ℝ≥0) a : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [ValuedFiltration.zero_filtration_step]
  · rw [ValuedFiltration.smul_filtration_step hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem shift_local_step_le_tensor_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) R i :
    v.T.approx_tensor_pow (i * q) (v.localSubspaceOrderHom (z.step (R - i))) ≤ v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1 := by
  have hC := fun S ↦ (v.pure S).1
  refine ((shift_le_shift_iff_closed _ (hC _) (hC _)).2 (v.localSubspaceOrderHom.monotone (step_le_smul_step_mul z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, ClosedSubspaceSystem.shift_add_closed _ _ (hC _)]
  exact (shift_le_shift_iff_closed _ (v.T.shift_mem_closed _ _ (hC _)) (v.T.lattice_le_closed Unit (v.filtrationLift (q • z)).pt.2)).2
    ((v.finite_range_lift_spec (q • z) (ValuedFiltration.finite_range_step_smul hz q)).1 ⟨q * (R - i), rfl⟩)

/-- A saturated subspace's centered point value bounds the shift-weighted rank after its shifted relative-rank loss is deducted. -/
theorem rank_shift_sub_rel_le_centered_value {S : v.T.Sub Unit} (hS : v.T.IsSaturatedSubspace S) z (q : ℝ≥0) R :
    (R - z.slopeMoment) * q * v.T.endomorphismRank S - (v.T.rel S (v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1)).toReal ≤
      v.T.latticeDegree S (v.centeredFiltrationLift (q • z)).pt.1 := by
  set 𝔫 := v.T.approx_tensor_pow (R * q) (v.filtrationLift (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := shift_mem_lattice _ (v.filtrationLift (q • z)).pt.2
  have h := signed_rel_le_lattice_degree (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [subspace_pow_unit_eq]; exact inf_le_right) (by rw [neg_zero, shift_zero_closed hS.1]; exact inf_le_left)
    (by rw [RelativeRankSubspaceSystem.rel_eq_rel_inf_right]; exact ShiftedRankCalculus.relative_rank_ne_top hS.1 hL)
  rw [ShiftedRankCalculus.signed_rel_rank_eq_neg_of_le inf_le_left, RelativeRankSubspaceSystem.rel_eq_rel_inf_right] at h
  rw [FiltrationLift.centered_lift_eq_shift_by_mean, ValuedFiltration.slope_moment_smul, show v.T.approx_tensor_pow _ _ = v.T.approx_tensor_pow (-((R - z.slopeMoment) * q)) 𝔫 by
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ (v.T.lattice_le_closed Unit (v.filtrationLift (q • z)).pt.2)]; ring_nf, lattice_degree_shift_lattice_add hS hL]
  linarith
end FiltrationLift

variable {A : ArithmeticShukta} (d : ShuktaDegree A) {k} (E : IntegralNodeFamily A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem trunc_section_le_jet_profile_step e n : integerMatrixSubspaceImage (trunc ℤ n e) (E.divisorConstrainedLevel e) ≤ (E.saturatedDivisorFamily e).jetFiber 1 n := by
  unfold integerMatrixSubspaceImage SaturatedGradedFamily.jetFiber
  rw [cast_int_truncation_matrix]
  refine le_trans ?_ (le_iSup _ e)
  rw [homogeneous_substitution_matrix_one, subspace_pullback_one]
  exact matrix_map_le_iff_le_comap.2 ((E.divisor_level_le_generated_of_le le_rfl).trans (le_matrix_comap_map _ _))

theorem divisor_eval_rank_eq_increment (h : E.IsOffDivisor (u, 1)) e : RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage (ev u e) (E.divisorConstrainedLevel e)) = E.asymptoticSlope e := by
  unfold integerMatrixSubspaceImage; rw [cast_int_affine_eval_matrix]; exact E.divisor_eval_rank_eq_increment h e

open ENNReal RankedSubspaceSystem Nat SaturatedGradedFamily in
include d in
/-- The weighted finite jet profile minus the origin evaluation error bounds the local evaluation point value from below. -/
theorem local_eval_value_ge_jet_profile (h₀ : E.IsOffDivisor (0, 1)) (hu : u ≠ 0) (hoff : E.IsOffDivisor (u, 1)) (fin : A.IsFinitelyGeneratedFiltration z) (hz : IsBoundedIntegralFiltration z R)
    (e : ℕ) : padicValInt ℓ u * ((E.saturatedDivisorFamily e).finiteJetPairing 1 z R - z.slopeMoment * E.asymptoticSlope e) -
      2 * R * A.localMatrixDefectReal ℓ (ev 0 e) (E.divisorConstrainedLevel e) ≤
      A.localSubspacePointValue ℓ (integerMatrixSubspaceImage (ev u e) (E.divisorConstrainedLevel e)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i ↦ z.step ((R : ℝ) - (i : ℝ))
  have key := local_eval_rel_le_of_jet_truncation (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.approx_tensor_pow (R * q) ((A.pl ℓ).filtrationLift (q • z)).pt.1) ℓ hu
    (fun i j hij ↦ z.anti (sub_le_sub_left (cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i ↦ by rw [local_order_hom_eq_realization, ← hqr]; exact shift_local_step_le_tensor_point (A.pl ℓ) fin.1 q R i)
    (by rw [divisor_eval_rank_eq_increment E hoff e, divisor_eval_rank_eq_increment E (u := 0) (by exact_mod_cast h₀) e])
    (trunc_section_le_jet_profile_step E e _) (by unfold integerMatrixSubspaceImage; rw [cast_int_jet_shift]; exact jet_fiber_polynomial_map_le _ (by simp) _ _)
  have hDefectEstimate : A.localMatrixDefectENNReal ℓ (ev 0 e) (E.divisorConstrainedLevel e) ≠ ∞ :=
    localMatrixDefect_ne_top_of_logSum ℓ (d.summable _ _ (node_subspace_is_generated E.toDivisorFiltrationData E.fin e))
  have hfin := add_ne_top.2 ⟨mul_ne_top (natCast_ne_top (2 * R)) hDefectEstimate,
    ofReal_ne_top (r := padicValInt ℓ u * subspaceRank ((E.saturatedDivisorFamily e).jetFiber 1 (2 * R)))⟩
  have hRealMeasureMass := toReal_mono hfin key
  rw [toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ofReal_ne_top,
    toReal_add (mul_ne_top (natCast_ne_top _) hDefectEstimate) ofReal_ne_top,
    toReal_mul, toReal_ofReal (mul_nonneg (cast_nonneg _) (subspace_rank_nonneg _)),
    toReal_ofReal (mul_nonneg (cast_nonneg _) (subspace_rank_nonneg _)),
    toReal_natCast, local_order_hom_eq_realization, rank_jet_fiber _ (by simp), DivisorFiltrationData.divisor_generated_rank_eq_slope,
    ← hqr] at hRealMeasureMass
  have hb := rank_shift_sub_rel_le_centered_value (A.pl ℓ) ((A.pl ℓ).pure (integerMatrixSubspaceImage (ev u e) (E.divisorConstrainedLevel e))) z q R
  rw [(A.pl ℓ).local_subspace_rank_eq_val, lattice_val_eq_subspace_rank, divisor_eval_rank_eq_increment E hoff] at hb
  have hcon : integralStepWindow z R = PolynomialFiltrations.coordinateProduct fun j : Fin (2 * R) ↦ U j := rfl
  change _ ≤ (A.pl ℓ).T.latticeDegree (A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage (ev u e) (E.divisorConstrainedLevel e))) ((A.pl ℓ).centeredFiltrationLift (q • z)).pt.1
  rw [local_order_hom_eq_realization, finiteJetPairing, hcon, DivisorFiltrationData.divisor_generated_rank_eq_slope, localMatrixDefectReal_eq_toReal, ← hqr]
  push_cast at hRealMeasureMass hb ⊢
  linarith

open Finset in
theorem sum_signed_jet_orders_eq_range (f : ℕ → ℝ) : ∑ i ∈ Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius, f (E.signedRelRank i) =
    ∑ e ∈ range (2 * E.totalWindowRadius), f (e + 1) := by
  refine sum_bij' (fun i _ ↦ (E.totalWindowRadius - i).toNat) (fun e _ ↦ (E.totalWindowRadius : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [mem_Ioc, mem_range] at hx ⊢
  all_goals first | omega | (simp only [DivisorFiltrationData.signedRelRank, Int.ceil_intCast]; congr 1; omega)

open RankedSubspaceSystem Finset in
theorem sum_jet_slopes_eq_radius_add_means : ∑ e ∈ range (2 * E.totalWindowRadius), E.asymptoticSlope (e + 1) = E.totalWindowRadius + ∑ v, (E.z v).slopeMoment := by
  have h0 : subspaceRank (E.divisorConstrainedLevel 0) = 0 :=
    le_antisymm ((subspace_rank_mono le_top).trans (by simp [rank_top_eq_card_mul_system_rank])) (subspace_rank_nonneg _)
  have hl := E.rank_divisor_level_above_width 0
  rw [zero_add] at hl
  refine (sum_range_sub (fun e ↦ subspaceRank (E.divisorConstrainedLevel e)) _).trans ?_
  simpa [h0, A.mass, sum_add_distrib, show E.totalWindowRadius = ∑ v, E.R v from rfl, add_comm] using hl

theorem zero_jet_profile_eq_zero z R : (E.saturatedDivisorFamily 0).finiteJetPairing 1 z R = 0 := by
  have hrk : (E.saturatedDivisorFamily 0).endomorphismRank = 0 := by simp [DivisorFiltrationData.divisor_generated_rank_eq_slope, DivisorFiltrationData.asymptoticSlope]
  have hCoordinateImageBound := (E.saturatedDivisorFamily 0).rank_jet_fiber (g := 1) (by simp) (2 * R)
  simp only [SaturatedGradedFamily.finiteJetPairing, hrk, mul_zero, sub_zero] at hCoordinateImageBound ⊢
  exact le_antisymm ((RankedSubspaceSystem.subspace_rank_mono inf_le_left).trans hCoordinateImageBound.le) (RankedSubspaceSystem.subspace_rank_nonneg _)

open SaturatedGradedFamily in
theorem jet_profile_eq_mean_above_cutoff (hz : IsBoundedIntegralFiltration z R) {e} (he : 2 * E.totalWindowRadius < e) : (E.saturatedDivisorFamily e).finiteJetPairing 1 z R = z.slopeMoment := by
  have hb : E.saturatedDivisorFamily e = const ⊤ := by
    unfold DivisorFiltrationData.saturatedDivisorFamily const
    congr 1
    funext e'
    rw [E.divisor_generated_eq_top_of_radius_lt he, coordinate_product_top]
  rw [hb, finiteJetPairing, jet_fiber_const _ (by simp), asymptotic_rank_const_family, coordinate_product_top, top_inf_eq,
    integralStepWindow, rank_coordinate_product_eq_sum, Fin.sum_univ_eq_sum_range (fun i ↦ RankedSubspaceSystem.subspaceRank (z.step ((R : ℝ) - i))),
    ← hz.degree_realization_endpoint_identity]
  simp [RankedSubspaceSystem.totalValuation]

open Finset Int in
/-- The full jet pairing is the sum of the positive-order profiles with a correction for the baseline mean. -/
theorem jet_pairing_eq_sum_profiles (hz : IsBoundedIntegralFiltration z R) : (E.h A.mass).finiteJetPairing 1 z R =
    ∑ e ∈ range (2 * E.totalWindowRadius), (E.saturatedDivisorFamily (e + 1)).finiteJetPairing 1 z R - E.totalWindowRadius * z.slopeMoment := by
  set c : ℕ → ℝ := fun e ↦ (E.saturatedDivisorFamily e).finiteJetPairing 1 z R with hc
  have hae : (fun a : ℝ ↦ c (E.signedRelRank a) - if a < 0 then z.slopeMoment else 0) =ᵐ[volume]
      fun a ↦ c (E.signedRelRank a) - if a ≤ 0 then z.slopeMoment else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).finiteJetPairing 1 z R = ∫ a, c (E.signedRelRank a) - if a ≤ 0 then z.slopeMoment else 0 from
    integral_congr_ae hae, integral_grid_step_eq_finset_sum one_pos (r := E.totalWindowRadius)]
  · have hneg : filter (fun i : ℤ ↦ (i : ℝ) ≤ 0) (Ioc (-(E.totalWindowRadius : ℤ)) E.totalWindowRadius) =
        Ioc (-(E.totalWindowRadius : ℤ)) 0 := by
      ext i; simp only [mem_filter, mem_Ioc, cast_nonpos]; omega
    simp only [mul_one, one_mul, sum_sub_distrib, sum_ite, hneg, card_Ioc,
      sum_const_zero, add_zero, sum_const, nsmul_eq_mul, sum_signed_jet_orders_eq_range E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, DivisorFiltrationData.signedRelRank, ceil_intCast, cast_nonpos, ceil_le,
      cast_zero]
  · intro a ha
    have hidx : 2 * E.totalWindowRadius < E.signedRelRank a := by
      have : ⌈a⌉ ≤ -(E.totalWindowRadius : ℤ) := ceil_le.2 (by push_cast; linarith)
      simp only [DivisorFiltrationData.signedRelRank]; omega
    simp [hc, jet_profile_eq_mean_above_cutoff E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.totalWindowRadius]]
  · intro a ha
    have hidx : E.signedRelRank a = 0 := by
      have : (E.totalWindowRadius : ℤ) < ⌈a⌉ := lt_ceil.2 (by push_cast; linarith)
      simp only [DivisorFiltrationData.signedRelRank]; omega
    simp [hc, hidx, zero_jet_profile_eq_zero, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.totalWindowRadius]]

open Finset in
include d in
/-- The local finite jet pairing is bounded below by a centered profile term minus the sum of origin evaluation defects. -/
theorem finite_jet_pairing_ge_profile_term (h₀ : E.IsOffDivisor (0, 1)) (hu : u ≠ 0) (hoff : E.IsOffDivisor (u, 1)) (fin : A.IsFinitelyGeneratedFiltration z) (hz : IsBoundedIntegralFiltration z R) :
    padicValInt ℓ u * ((E.h A.mass).finiteJetPairing 1 z R - z.slopeMoment * ∑ v, (E.z v).slopeMoment) -
      2 * R * ∑ e ∈ range (2 * E.totalWindowRadius), A.localMatrixDefectReal ℓ (ev 0 (e + 1)) (E.divisorConstrainedLevel (e + 1)) ≤
      (A.pl ℓ).b (E.evaluationFiber (u, 1)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI := E.generated_fiber_eq_of_avoids_nodes hoff ▸ E.convolution_fiber_has_integral_cutoff hoff.1
  rw [local_filtration_value_eq_integer_sum ℓ hI _ (((A.pl ℓ).centered_lift_metric_and_slope _ z).2.1)]
  have hPrimaryStepRepresentation : ∀ i : ℤ, (E.evaluationFiber (u, 1)).step i = integerMatrixSubspaceImage (ev u (E.signedRelRank i)) (E.divisorConstrainedLevel (E.signedRelRank i)) :=
    fun i ↦ by rw [E.divisor_evaluation_filtration_step hoff, integerMatrixSubspaceImage, cast_int_affine_eval_matrix]
  simp only [hPrimaryStepRepresentation]
  rw [sum_signed_jet_orders_eq_range E fun e ↦ A.localSubspacePointValue ℓ (integerMatrixSubspaceImage (ev u e) (E.divisorConstrainedLevel e)) ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (sum_le_sum fun e _ ↦ local_eval_value_ge_jet_profile d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    ← mul_sum, sum_jet_slopes_eq_radius_add_means, jet_pairing_eq_sum_profiles E hz]
  ring

end Shukta.FiniteJetPairings
