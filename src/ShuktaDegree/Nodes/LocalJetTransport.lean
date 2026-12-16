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
namespace Shukta
namespace AbcNodePairings
open ArithmeticShukta SubspaceSystem.Sub Matrix ClosedSubspaceSystem

open ShiftedRankCalculus ENNReal in
/-- The local point value on a saturated subspace minus the point height is bounded by the relative rank against their join. -/
theorem point_value_sub_height_le_rel_sup {T : ClosedSubspaceSystem} {S n} (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) :
    T.latticeDegree S n - T.toShiftedLatticeSystem.integerMatrixDegreeDefect n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_signed_rel_to_lattice_degree hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ ↦ ?_)
  have hP : T.approx_tensor_pow (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [shift_zero_closed hS.1, shift_zero_closed base_pow_mem_closed] using shift_saturated_inf_shift_base hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := signed_rel_inf_eq_degree_defects hS hn φ
  obtain ⟨h2, e2⟩ := signed_rel_inf_eq_degree_defects hS origin_mem_unit_lattice φ
  rw [inf_comm, hP, signed_rel_rank_self, ShiftedLatticeSystem.defect_base_pow_eq_zero] at e2
  have h3 := T.rel_sup_sup_le T.o (n ⊔ S) (T.approx_tensor_pow (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (ShiftedLatticeSystem.defect_sub_eq_rel_sub_rel ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ toReal_nonneg)
  simp only [subspace_pow_unit_eq] at *
  have := toReal_mono (rel_ne_top_trans (relative_rank_ne_top (T.lattice_le_closed _ origin_mem_unit_lattice) hn)
    ((T.rel_eq_zero_of_le le_sup_left).trans_ne zero_ne_top)) h3
  linarith
variable {A : ArithmeticShukta} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def localScalarExtension (q : ℕ) (y : A.M.F) (R₀ j : ℕ) :=
  (A.pl ℓ).T.approx_tensor_pow (q * (R₀ - j)) ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • y)).pt.1

theorem local_scalar_extension_mem_lattice (q j : ℕ) : localScalarExtension ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact shift_mem_lattice _ ((A.pl ℓ).filtrationLift _).pt.2
/-- The local value at a shifted point differs from the centered value by an explicit shift times the rank deficit. -/
theorem local_shift_value_sub_height_eq (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.latticeDegree (A.localSubspaceOrderHom ℓ S) (localScalarExtension ℓ q y R₀ j) - (A.pl ℓ).T.toShiftedLatticeSystem.integerMatrixDegreeDefect (localScalarExtension ℓ q y R₀ j) =
      A.localSubspacePointValue ℓ S ((A.pl ℓ).centeredFiltrationLift ((q : ℝ≥0) • y)) + q * ((1 - RankedSubspaceSystem.subspaceRank S) * (R₀ - j - y.slopeMoment)) := by
  have hN := ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • y)).pt.2
  have h := fun t ↦ lattice_degree_shift_lattice_add (A.local_image_pure_and_rank_eq ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).degree_defect_lift_eq_mean ((q : ℝ≥0) • y)
  simp only [neg_neg, FiltrationLift.integerMatrixDegreeDefect, ValuedFiltration.slope_moment_smul] at h h0
  rw [localScalarExtension, localSubspacePointValue, FiltrationLift.centered_lift_eq_shift_by_mean, h, h, defect_shift_closed_eq _ hN, h0, ValuedFiltration.slope_moment_smul, (A.local_image_pure_and_rank_eq ℓ S).2]
  push_cast [Fintype.card_unit]; ring
open Nat in
/-- Divisibility of a matrix coefficient by the required power puts its local step image below the corresponding shifted point. -/
theorem local_step_scalar_image_le_shift (hy : A.IsFinitelyGeneratedFiltration y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w}
    (hw : u ^ (i - j) ∣ w) :
    (A.localSubspaceOrderHom ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      localScalarExtension ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have statusFlagWeight := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.local_image_pure_and_rank_eq ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.lattice_le_closed _ ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).finite_range_lift_spec _ (hy.1.subset (Set.range_subset_iff.2 fun a ↦
    ⟨_, (ValuedFiltration.smul_filtration_step hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [ValuedFiltration.smul_filtration_step hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (cast_ne_zero.2 hq'),
    ← A.local_order_hom_eq_realization] at h1
  rw [A.local_scalar_map_eq_valuation_shift ℓ _ hB w hw0]
  refine (shift_anti_closed (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (cast_le (α := ℝ)).2 statusFlagWeight; push_cast at this
    nlinarith [(cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [ClosedSubspaceSystem.shift_add_closed _ _ hB, localScalarExtension]; exact (shift_le_shift_iff_closed _ ((A.pl ℓ).T.shift_mem_closed _ _ hB) hN).2 h1
theorem coord_mem_localized_step_product {ι} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.localSubspaceOrderHom ℓ (PolynomialFiltrations.coordinateProduct U)).1) j :
    (fun _ : Unit ↦ x j) ∈ (A.localSubspaceOrderHom ℓ (U j)).1 := by
  classical
  rw [loc_box_subspace_eq_inf_comap] at hx
  exact (mem_selector_comap_iff (f := fun _ ↦ j)).1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ j))
open PolynomialFiltrations in
/-- A unimodular integral change of basis commutes with localizing the adapted jet space. -/
theorem localization_adapted_jet_eq_map {g} (hg : g.det = 1) :
    A.localSubspaceOrderHom ℓ (chartTransformedFamily (castIntMatrix ℚ g) y R₀ e) = (A.localSubspaceOrderHom ℓ (jetCoefficientProduct y R₀ e)).map (homogeneousSubstitutionMatrix g e) := by
  have h : homogeneousSubstitutionMatrix (adjugate g) e * homogeneousSubstitutionMatrix g e = 1 := by
    rw [← homogeneous_substitution_matrix_mul, mul_adjugate, hg, one_smul, homogeneous_substitution_matrix_one]
  rw [chartTransformedFamily, show homogeneousSubstitutionMatrix (castIntMatrix ℚ g) e = castIntMatrix ℚ (homogeneousSubstitutionMatrix g e) from
    (homogeneous_substitution_matrix_map (Int.castRingHom ℚ) g e).symm]
  exact loc_int_image_of_left_inv ℓ h _
variable (d : ShuktaDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

open PolynomialFiltrations Finset ENNReal in
theorem local_pairing_le_matrix_defect (hΓ : A.IsGeneratedSubspace Γ) (hy : A.IsFinitelyGeneratedFiltration y) (hz : A.IsFinitelyGeneratedFiltration z) (hR : IsBoundedIntegralFiltration z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ chartTransformedFamily (castIntMatrix ℚ g) y R₀ e)
    (top : integerMatrixSubspaceImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * homogeneousSubstitutionMatrix g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).centeredFiltrationLift ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, subspaceCodimension z R₁ j * (R₀ - j - y.slopeMoment) ≤
      A.localMatrixDefectReal ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).centered_lift_metric_and_slope ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.localSubspaceOrderHom ℓ (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁))).map (fromCols r 1) ≤
      (A.localSubspaceOrderHom ℓ (jetCoefficientProduct y R₀ e)).map (r * homogeneousSubstitutionMatrix g e) ⊔ A.localSubspaceOrderHom ℓ (integralStepWindow z R₁) := by
    rw [shuktaSubspaceDirectSum, A.localization_preserves_direct_sum, matrix_map_direct_sum_fromCols, subspace_map_one, ← subspace_map_map_eq_mul, ← localization_adapted_jet_eq_map ℓ hg]
    exact sup_le_sup_right (subspace_map_mono _ ((A.localSubspaceOrderHom ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.sum_coordinate_rel_le_pow_rel (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) ↦ localScalarExtension ℓ q y R₀ j ⊔ A.localSubspaceOrderHom ℓ (z.step (R₁ - j))) fun x hx j ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_subspace_sup_iff.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := mem_subspace_map.1 ha
      exact mem_subspace_sup_iff.2 ⟨_, sum_smul_columns_mem j (coord_mem_localized_step_product ℓ hc) fun i ↦ local_step_scalar_image_le_shift ℓ hy hu hℓ (dvd j i), _,
        coord_mem_localized_step_product ℓ hb j, rfl⟩).trans_eq (by rw [← local_subspace_map_top ℓ, ← top])
  have hf := localMatrixDefect_ne_top_of_logSum ℓ (d.summable (fromCols r 1) (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁))
    (isGeneratedSubspace_direct_sum hΓ (is_generated_coordinate_product fun _ ↦ hz.2 _)))
  refine le_trans (le_of_eq ?_) ((sum_le_sum fun j _ ↦
    point_value_sub_height_le_rel_sup (A.local_image_pure_and_rank_eq ℓ _).1 (local_scalar_extension_mem_lattice ℓ _ _)).trans ((toReal_sum
    (sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (toReal_mono hf hs)))
  rw [FiltrationLift.busemann_eq_integral_on_degree_zero _ _ hz.1 _ h0, (grid_filtration_one_iff_integer_steps.2 hR).intervalIntegral_ite_neg_eq one_pos
    (fun S ↦ (A.pl ℓ).T.latticeDegree ((A.pl ℓ).localSubspaceOrderHom S) ((A.pl ℓ).centeredFiltrationLift ((q : ℝ≥0) • y)).pt.1)
    (by rw [FiltrationLift.local_subspace_map_bot, lattice_degree_bot ((A.pl ℓ).centeredFiltrationLift _).pt.2])
    (by rw [FiltrationLift.local_subspace_map_top, ← SubspaceSystem.Sub.subspace_pow_unit_eq (A.pl ℓ).T.o, lattice_degree_base_pow ((A.pl ℓ).centeredFiltrationLift _).pt.2]
        simpa [FiltrationLift.integerMatrixDegreeDefect] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [sum_ioc_eq_reverse_range R₁ fun a ↦
      (A.pl ℓ).T.latticeDegree ((A.pl ℓ).localSubspaceOrderHom (z.step a)) ((A.pl ℓ).centeredFiltrationLift ((q : ℝ≥0) • y)).pt.1,
    mul_sum, ← sum_add_distrib]
  simp only [local_shift_value_sub_height_eq]
  simp only [subspaceCodimension, localSubspacePointValue, A.local_order_hom_eq_realization]
open PolynomialFiltrations Real Finset in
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
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  rw [primeValuationFiltrationPairing, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (local_pairing_le_matrix_defect ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_prime_factor_set_iff_dvd hu).1 hℓ)))
    (log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end AbcNodePairings
end Shukta
