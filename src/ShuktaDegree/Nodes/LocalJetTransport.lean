module

public import ShuktaDegree.Nodes.FiniteJetProfilesPart5
public import ShuktaDegree.Nodes.AbcConfiguration
import ShuktaDegree.LatticeDegrees
import Filtration.Valued.ConvolutionMetric

/-! Tracks shifts and integral changes of basis through localized jet evaluations to bound valuation pairings by graph defects. -/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace Shukta.AbcNodePairings
open ArithmeticShukta SubspaceSystem.Sub Matrix ClosedSubspaceSystem

open ShiftedRankCalculus ENNReal in
/-- The local point value on a saturated subspace minus the point height is bounded by the relative rank against their join. -/
theorem point_value_sub_height_le_rel_sup {T : ClosedSubspaceSystem} {S n} (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) :
    T.latticeDegree S n - T.toShiftedLatticeSystem.integerMatrixDegreeDefect n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_signed_rel_to_lattice_degree hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ ↦ ?_)
  have hP := shift_saturated_inf_shift_base hS (neg_nonpos.2 hφ)
  rw [shift_zero_closed hS.1, shift_zero_closed base_pow_mem_closed] at hP
  obtain ⟨h1, e1⟩ := signed_rel_inf_eq_degree_defects hS hn φ
  obtain ⟨h2, e2⟩ := signed_rel_inf_eq_degree_defects hS origin_mem_unit_lattice φ
  rw [inf_comm, hP, signed_rel_rank_self, ShiftedLatticeSystem.defect_base_pow_eq_zero] at e2
  have h3 := T.rel_sup_sup_le T.o (n ⊔ S) (T.approx_tensor_pow (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (signedRelRank_eq_defect_sub h2 h1).symm.trans_le (sub_le_self _ toReal_nonneg)
  have hf := (T.fin n hn).2
  simp only [subspace_pow_unit_eq] at *
  have := toReal_mono (ne_top_of_le_ne_top hf (T.rel_le_rel_of_right_ge _ le_sup_left)) h3
  linarith

variable {A : ArithmeticShukta} {y z : A.M.F} {R₀ R₁ e : ℕ}
variable (d : ShuktaDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

open PolynomialFiltrations Real Finset NodeDegreeTelescoping in
/-- Summing the prime-local bounds controls the valuation pairing and its weighted jet corrections by the graph matrix defects. -/
theorem valuation_pairing_le_graph_defect (hΓ : A.IsGeneratedSubspace Γ) (hy : A.IsFinitelyGeneratedFiltration y) (hz : A.IsFinitelyGeneratedFiltration z) (hR : IsBoundedIntegralFiltration z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ chartTransformedFamily (castIntMatrix ℚ g) y R₀ e)
    (top : integerMatrixSubspaceImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * homogeneousSubstitutionMatrix g e) j i) :
    A.valuationFiltrationPairingSum u z y + log u * ∑ j, subspaceCodimension z R₁ j * (R₀ - j - y.slopeMoment) ≤ ∑ ℓ ∈ natPrimeFactorSet u, log ℓ *
      A.localMatrixDefectReal ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) := by
  rw [valuation_pairing_eq_prime_factor_sum hu, ← sum_log_mul_val_eq_log_nat hu, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun ℓ _ ↦ ?_
  rw [primeValuationFiltrationPairing, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _)
  let q := padicValInt ℓ u
  let P := A.pl ℓ
  let scaled : A.M.F := (q : ℝ≥0) • y
  -- Use the uncentered lift for the row bounds and the centered lift for the pairing.
  let point := (P.filtrationLift scaled).pt
  let shifted (t : ℝ) := P.T.approx_tensor_pow (q * t) point.1
  let centered := P.centeredFiltrationLift scaled
  change P.b z centered + (q : ℝ) * _ ≤ _
  have hs := P.T.sum_coordinate_rel_le_pow_rel P.T.o
    (fun j : Fin (2 * R₁) ↦ shifted (R₀ - j) ⊔ A.localSubspaceOrderHom ℓ (z.step (R₁ - j)))
    (X := (A.localSubspaceOrderHom ℓ (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁))).map (fromCols r 1))
    fun x hx j ↦ by
      classical
      rw [shuktaSubspaceDirectSum, A.localization_preserves_direct_sum, matrix_map_direct_sum_fromCols, subspace_map_one] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_subspace_sup_iff.1 hx
      have ha := subspace_map_mono r ((A.localSubspaceOrderHom ℓ).mono le) ha
      rw [chartTransformedFamily, ← cast_int_binary_basis_matrix,
        loc_int_image_of_left_inv ℓ (binary_basis_adjugate_mul_eq_one hg e) (jetCoefficientProduct y R₀ e),
        subspace_map_map_eq_mul] at ha
      obtain ⟨v, hv, rfl⟩ := mem_subspace_map.1 ha
      simp only [jetCoefficientProduct, integralStepWindow, loc_box_subspace_eq_inf_comap,
        mem_subspace_finset_inf_iff, mem_univ, true_implies] at hv hb
      refine mem_subspace_sup_iff.2 ⟨_, SubspaceSystem.Sub.sum_smul_columns_mem j
        (fun i ↦ (mem_selector_comap_iff (f := fun _ ↦ i)).1 (hv i))
        ?_, _, (mem_selector_comap_iff (f := fun _ ↦ j)).1 (hb j), rfl⟩
      intro i
      have hw := dvd j i
      generalize (r * homogeneousSubstitutionMatrix g e) j i = w at hw ⊢
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      have hval := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i.1 - j.1)) w).1
        ((pow_mul (ℓ : ℤ) q (i.1 - j.1) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd (u : ℤ)) _).trans hw)).resolve_left hw0
      have hclosed := (A.local_image_pure_and_rank_eq ℓ (y.step (R₀ - i.1))).1.1
      rw [A.local_scalar_map_eq_valuation_shift ℓ _ hclosed w hw0]
      refine (shift_anti_closed (s := q * (i.1 - (j.1 : ℝ))) ?_ hclosed).trans ?_
      · -- The real step gap is bounded by the truncated exponent in the divisibility hypothesis.
        have hij : (i.1 : ℝ) - j.1 ≤ ((i.1 - j.1 : ℕ) : ℝ) :=
          sub_le_iff_le_add.2 (by exact_mod_cast le_tsub_add)
        exact (mul_le_mul_of_nonneg_left hij (Nat.cast_nonneg q)).trans (by exact_mod_cast hval)
      · simpa only [shifted, point, P, scaled, sub_sub_sub_cancel_right, mul_comm] using
          shifted_local_step_le_tensor_point ℓ hy q ((R₀ : ℝ) - j.1) ((i.1 : ℝ) - j.1)
  rw [← local_subspace_map_top ℓ, ← top] at hs
  have hf := localMatrixDefect_ne_top_of_logSum ℓ (d.summable (fromCols r 1) (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁))
    (isGeneratedSubspace_direct_sum hΓ (is_generated_coordinate_product fun _ ↦ hz.2 _)))
  rw [local_filtration_value_eq_integer_sum ℓ hR centered ((P.centered_lift_metric_and_slope scaled z).2.1),
    sum_ioc_eq_reverse_range R₁ (fun a ↦ A.localSubspacePointValue ℓ (z.step a) centered), mul_sum, ← sum_add_distrib]
  refine (sum_le_sum fun j _ ↦ ?_).trans
    ((ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs))
  obtain ⟨hS, hrank⟩ := A.local_image_pure_and_rank_eq ℓ (z.step (R₁ - j))
  refine (le_of_eq ?_).trans
    (point_value_sub_height_le_rel_sup hS (shift_mem_lattice (q * ((R₀ : ℝ) - j)) point.2))
  have h := fun t ↦ lattice_degree_shift_lattice_add hS point.2 (-t)
  have hmean := P.degree_defect_lift_eq_mean scaled
  simp only [neg_neg, FiltrationLift.integerMatrixDegreeDefect] at h hmean
  dsimp only [centered]
  rw [localSubspacePointValue, P.centered_lift_eq_shift_by_mean,
    h, h, defect_shift_closed_eq _ point.2, hmean, hrank, subspaceCodimension]
  push_cast [scaled, ValuedFiltration.slope_moment_smul, Fintype.card_unit]
  ring
end Shukta.AbcNodePairings
