module

public import Shukta.TensorValuation.CoprimeTriplePairings
import Shukta.ShuktaDegree.PrimeFieldElimination
public import Mathlib
public import Shukta.Filtration.PartitionFiltrationGeometry
import Shukta.PolynomialFiltration.DivisorFiberConvolution

/-! Constructs finitary equivariant actions and projective vector and covector realizations, and proves incidence identities, local jet midpoint bounds, and quartic smoothing estimates. -/

section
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
end
end
@[expose] public section

open scoped BigOperators NNReal ENNReal
noncomputable section
namespace Shukta
namespace AbcNodePairings
open ArithmeticShukta SubspaceSystem.Sub Matrix
variable {A} (d : ShuktaDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]


open Fintype in
private theorem block_diagonal_defect_sum_aux : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsGeneratedSubspace (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMatrixDegreeDefect (indexedSubspaceProduct S) (blockDiagonal t) = ∑ j, d.rationalMatrixDegreeDefect (S j) (t j) := by
  intro I _
  refine induction_empty_option (P := fun I _ ↦ ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsGeneratedSubspace (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMatrixDegreeDefect (indexedSubspaceProduct S) (blockDiagonal t) = ∑ j, d.rationalMatrixDegreeDefect (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (S <| e ·) (hS <| e ·) (t <| e ·),
      ← d.rat_degree_defect_reindex ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (isGeneratedSubspace_pi_subspace (hS <| e ·))]
    congr 1
    · exact SubspaceAlgebra.subspace_ext_mem fun x ↦ by
        rw [SubspaceAlgebra.mem_reindexShuktaSubspace_iff, mem_indexed_subspace_product, mem_indexed_subspace_product]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      simp [blockDiagonal_apply]
  · intro _ S hS t
    simp [d.rat_degree_defect_zero_of_image_bot (isGeneratedSubspace_pi_subspace hS) (SubspaceAlgebra.subspace_eq_of_isEmpty_index _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p ↦ (p.1, some p.2),
        fun p ↦ p.2.elim (.inl p.1) fun j ↦ .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j := hS (some j)
    rw [sum_option, ← ih _ hS' (t <| some ·), ← d.rat_degree_defect_block_diagonal (hS none) (isGeneratedSubspace_pi_subspace hS'),
      ← d.rat_degree_defect_reindex (e ι) (e κ) (isGeneratedSubspace_direct_sum (hS none) (isGeneratedSubspace_pi_subspace hS'))]
    congr 1
    · exact SubspaceAlgebra.subspace_ext_mem fun x ↦ by rw [SubspaceAlgebra.mem_reindexShuktaSubspace_iff, mem_subspace_direct_sum, mem_indexed_subspace_product, mem_indexed_subspace_product, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]


variable {y z : A.M.F} {R₀ R₁ e : ℕ}

def graphComparison (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i ↦
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def scaleFiltration (c x : ℚ) (R₀ e j : ℕ) := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem normalized_jet_row_entries_le_one {x} (hx : 1 ≤ x) (j : ℕ) : HasBoundedRatMatrixEntries (graphComparison x R₀ e j) 1 := by
  intro k i
  simp only [graphComparison, of_apply]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    push_cast
    exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  · simp
theorem normalized_jet_row_maps_into_step_sum (hy : PolynomialFiltrations.IsBoundedIntegralFiltration y R₀) x (j : ℕ) :
    (jetCoefficientProduct y R₀ e).map (graphComparison x R₀ e j) ≤ integerStepDirectSum y R₀ := by
  refine matrix_map_const_product_le fun k i hk ↦ ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by_contra fun h ↦ hk (by simp [graphComparison, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine (congrArg _ ?_).le
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · simp [hk', Nat.sub_eq_zero_of_le h.le, hy.2.1]
/-- A row of the truncated triangular basis matrix factors as a scalar times a rational power row applied to normalized coefficients. -/
theorem triangular_row_eq_scaled_power_row {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q} (h : q ≤ e) j i :
    truncatedTriangularBasisMatrix a c q e j i =
      scaleFiltration c (c / a) R₀ e j * (rationalPowerRowMatrix (c / a) R₀ * graphComparison (c / a) R₀ e j) () i := by
  have hx := div_ne_zero hc ha
  rw [truncated_triangular_basis_apply h, mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk ↦ by
      simp only [graphComparison, of_apply]
      rw [if_neg fun h' ↦ hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [rationalPowerRowMatrix, graphComparison, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, scaleFiltration, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
open Real in
theorem log_jet_row_scalar_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) j : log (scaleFiltration c (c / a) R₀ e j) =
    e * log 2 + (e - 1 - j) * log c + (j - R₀) * log (c / a) := by
  push_cast [scaleFiltration]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_zpow, log_zpow]
  push_cast
  ring
variable {Γ : A.M.Sub (Fin e)}

open Real Finset PolynomialFiltrations RankedSubspaceSystem Filter in
/-- A positive scaling of the identity block gives the archimedean row defect bound with a restricted filtration correction. -/
theorem exists_scaled_abc_row_defect_le {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.IsGeneratedSubspace Γ)
    (hLeftFiltrationGenerated : A.IsFinitelyGeneratedFiltration y) (hy : IsBoundedIntegralFiltration y R₀) (hRightFiltrationGenerated : A.IsFinitelyGeneratedFiltration z) (le : Γ ≤ jetCoefficientProduct y R₀ e)
    (top : Γ.map (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) ⊔ integralStepWindow z R₁ = ⊤) {m : ℝ}
    (hPowerRowDegreeBound : d.rationalMatrixDegreeDefect (integerStepDirectSum y R₀) (rationalPowerRowMatrix (c / a) R₀) ≤ y.slopeMoment * log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)) (fromCols (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) (q • 1)) -
        subspaceRank (integralStepWindow z R₁) * log q ≤
      ∑ j, subspaceCodimension z R₁ j *
          (e * log 2 + (e - 1 - j) * log c - (R₀ - j - y.slopeMoment) * log (c / a)) -
        d.powerRowFiltrationDefect z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
        3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have hCardinalityPos j : 0 < scaleFiltration c (c / a) R₀ e j := by
    unfold scaleFiltration
    positivity
  obtain ⟨q, hq, hn⟩ := ((eventually_gt_atTop (0 : ℚ)).and (eventually_all.2 fun j : Fin (2 * R₁) ↦
    eventually_all.2 fun k ↦ eventually_all.2 fun i ↦
      eventually_ge_atTop (|rationalPowerRowMatrix (c / a) R₀ k i| * scaleFiltration c (c / a) R₀ e j))).exists
  refine ⟨q, hq, ?_⟩
  have hAuxiliaryCardBound := integer_step_direct_sum_generated hLeftFiltrationGenerated R₀
  have ht := power_row_image_integer_steps_eq_top hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) := hRightFiltrationGenerated.2 (R₁ - j)
  have hr := triangular_row_eq_scaled_power_row (R₀ := R₀) (a := a) (c := c) (by positivity) (by positivity) he
  have top' : (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)).map (fromCols (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) (q • 1)) = ⊤ := by
    rw [matrix_map_direct_sum_fromCols, matrix_map_unit_smul hq.ne'.isUnit, subspace_map_one]; exact top
  let T : Matrix (Fin (2 * R₁)) ((Fin (2 * R₀ + 1) ⊕ Unit) × Fin (2 * R₁)) ℚ := fun j ↦
    blockDiagonal (fun j ↦ fromCols (scaleFiltration c (c / a) R₀ e j • rationalPowerRowMatrix (c / a) R₀) (q • 1)) ((), j)
  let G : Matrix ((Fin (2 * R₀ + 1) ⊕ Unit) × Fin (2 * R₁)) (Fin e ⊕ Fin (2 * R₁)) ℚ := fun p x ↦
    Sum.elim (fun i ↦ fromCols (graphComparison (c / a) R₀ e p.2) 0 i x) (fun _ ↦ fromCols 0 1 p.2 x) p.1
  have hw j := isGeneratedSubspace_direct_sum hAuxiliaryCardBound (hU j)
  have hT : fromCols (truncatedTriangularBasisMatrix (a : ℚ) c (2 * R₁) e) (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [mul_apply] <;> simp [T, G, mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : HasBoundedRatMatrixEntries G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact normalized_jet_row_entries_le_one hx1 j i i'
    · rw [one_apply]; split_ifs <;> simp
  have h₁ : (shuktaSubspaceDirectSum Γ (integralStepWindow z R₁)).map G ≤ indexedSubspaceProduct fun j : Fin (2 * R₁) ↦ shuktaSubspaceDirectSum (integerStepDirectSum y R₀) (z.step (R₁ - j)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_indexed_subspace_product.2 fun j ↦ mem_subspace_direct_sum.2 ⟨?_, ?_⟩
    · convert (subspace_map_mono _ le).trans (normalized_jet_row_maps_into_step_sum hy (c / a) j) ⟨_, (mem_subspace_direct_sum.1 hx).1, rfl⟩ using 1
      funext i; rw [generated_subspace_action_apply, generated_subspace_action_apply]; simp [G, Fintype.sum_sum_type]
    · convert SubspaceAlgebra.mem_coordinate_product_iff.1 (mem_subspace_direct_sum.1 hx).2 j using 1
      funext u; rw [generated_subspace_action_apply]; simp [G, Fintype.sum_sum_type, one_apply]
  have hle := subspace_map_mono T h₁
  rw [subspace_map_map_eq_mul, ← hT, top'] at hle
  have replicateSubspace := d.coordinateMonomial (isGeneratedSubspace_pi_subspace hw) (isGeneratedSubspace_direct_sum hΓ (is_generated_coordinate_product hU)) one_pos hG h₁ (by simp [hT])
    (top'.trans (top_unique hle).symm)
  have sfw := block_diagonal_defect_sum_aux d _ _ hw fun j ↦ fromCols (scaleFiltration c (c / a) R₀ e j • rationalPowerRowMatrix (c / a) R₀) (q • 1)
  rw [← d.rat_degree_defect_reindex (Equiv.refl _) (Equiv.punitProd _) (isGeneratedSubspace_pi_subspace hw), SubspaceAlgebra.reindexShuktaSubspace_refl] at sfw
  erw [sfw] at replicateSubspace
  simp at replicateSubspace
  simp only [Fintype.card_fin, show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at replicateSubspace
  rw [ShuktaDegree.powerRowFiltrationDefect]
  set S₀ := integerStepDirectSum y R₀
  set t := rationalPowerRowMatrix (c / a) R₀
  have hRowDefectBound : ∀ j : Fin (2 * R₁),
      d.rationalMatrixDegreeDefect (shuktaSubspaceDirectSum S₀ (z.step (R₁ - j))) (fromCols (scaleFiltration c (c / a) R₀ e j • t) (q • 1)) ≤
      subspaceCodimension z R₁ j *
          (e * log 2 + (e - 1 - j) * log c - (R₀ - j - y.slopeMoment) * log (c / a)) -
        (d.rationalRowRestrictedDefect S₀ t (z.step (R₁ - j)) - subspaceRank (z.step (R₁ - j)) * (y.slopeMoment * log (c / a))) +
        subspaceRank (z.step (R₁ - j)) * log q + (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) := fun j ↦ by
    have hs := hCardinalityPos j
    have key := (abs_le.1 (d.row_restricted_defect_approx_from_cols hAuxiliaryCardBound ht (hU j) (div_pos hq hs) fun k i ↦ by exact_mod_cast (le_div_iff₀ hs).2 (hn j k i))).2
    rw [Rat.cast_div, log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hs.ne'), Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, log_jet_row_scalar_eq ha hc] at key
    rw [show fromCols (scaleFiltration c (c / a) R₀ e j • t) (q • 1) = scaleFiltration c (c / a) R₀ e j • fromCols t ((q / scaleFiltration c (c / a) R₀ e j) • (1 : Matrix Unit Unit ℚ)) by ext k (i | u) <;> simp [mul_div_cancel₀ q hs.ne'],
      d.rat_degree_defect_smul (isGeneratedSubspace_direct_sum hAuxiliaryCardBound (hU j)) _ hs.ne', matrix_map_direct_sum_fromCols, ht, top_sup_eq, rank_top_eq_card_mul_system_rank, A.mass,
      abs_of_pos (Rat.cast_pos.2 hs), Fintype.card_unit, Nat.cast_one, mul_one, one_mul, log_jet_row_scalar_eq ha hc, subspaceCodimension]
    linear_combination key + hPowerRowDegreeBound
  have key := sum_le_sum fun j (_ : j ∈ univ) ↦ hRowDefectBound j
  rw [sum_ioc_eq_reverse_range R₁ fun s : ℝ ↦
    d.rationalRowRestrictedDefect S₀ t (z.step s) - subspaceRank (z.step s) * (y.slopeMoment * log |((c / a : ℚ) : ℝ)|)]
  simp only [integralStepWindow, rank_coordinate_product_eq_sum, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end AbcNodePairings
namespace AbcNodePairings
open MetricCone ArithmeticShukta Matrix SubspaceSystem.Sub
variable {A : ArithmeticShukta}

def standardTriple : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem triple_matrix_det_ne_zero (v : Fin 3) : (standardTriple v).det = 1 := by
  fin_cases v <;> simp [standardTriple, det_fin_two]
theorem standard_triple_cast_det_ne_zero (v : Fin 3) : (castIntMatrix ℚ (standardTriple v)).det ≠ 0 := by
  rw [castIntMatrix, ← Int.cast_det, triple_matrix_det_ne_zero]
  simp
theorem standard_triple_max_abs_le_one (v : Fin 3) : intMatrixMaxAbs (standardTriple v) ≤ 1 := by
  fin_cases v <;> decide
namespace AbcNodeConfiguration
variable {a b c : ℕ} {E : PolynomialFiltrations.DivisorFiltrationData A.M 4} {R₀ R₁ : ℕ} {ν : PrimeLocalPointFamily A} (h : AbcNodeConfiguration a b c E R₀ R₁ ν)
include h

theorem standard_triple_rows_eq_node_rows (v : Fin 3) : castIntMatrix ℚ (standardTriple v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.replicateSubspace v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [standardTriple]
theorem pairwise_distinct_directions : Pairwise fun v w : Fin 3 ↦ castIntMatrix ℚ (standardTriple v) 0 0 * castIntMatrix ℚ (standardTriple w) 0 1 ≠
    castIntMatrix ℚ (standardTriple v) 0 1 * castIntMatrix ℚ (standardTriple w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [standardTriple] at hvw ⊢
def recoverAtThreePoints : IntegralNodeFamily A 3 :=
  ⟨⟨fun v ↦ castIntMatrix ℚ (standardTriple v), standard_triple_cast_det_ne_zero, h.pairwise_distinct_directions, fun v ↦ E.z v.castSucc, fun _ ↦ R₀, h.int⟩,
    standardTriple, fun _ ↦ rfl, triple_matrix_det_ne_zero, fun _ ↦ h.fin _, 1, standard_triple_max_abs_le_one⟩

theorem triple_total_radius_eq : h.recoverAtThreePoints.totalWindowRadius = 3 * R₀ := by
  simp [recoverAtThreePoints, PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
theorem sections_le_node_constraints e v :
    h.recoverAtThreePoints.divisorConstrainedLevel e ≤ chartTransformedFamily (castIntMatrix ℚ (standardTriple v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
/-- The four-node section space is the standard triple section space intersected with the pullback of the fourth node step space. -/
theorem abc_sections_eq_triple_inf_comap {e} (he : 2 * R₁ ≤ e) :
    E.divisorConstrainedLevel e =
      h.recoverAtThreePoints.divisorConstrainedLevel e ⊓ (PolynomialFiltrations.integralStepWindow (E.z 3) R₁).pullbackTensorValuation (castIntMatrix ℚ (truncatedTriangularBasisMatrix (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [sections_succ_eq_inf_last E h.recoverAtThreePoints.toDivisorFiltrationData h.standard_triple_rows_eq_node_rows (fun _ ↦ rfl)
      (fun v ↦ by fin_cases v <;> simp [recoverAtThreePoints, h.range]) e, cast_int_truncated_triangular_basis he, hR,
    node_jet_eq_triangular_comap (Nat.cast_ne_zero.2 h.abc_sum_ne_zero) (E.det _) (congrFun h.replicateSubspace (Fin.last 3))
      (hR ▸ h.fourth_node_has_integral_cutoff) he]
  rfl
theorem two_le_residue_prime : 2 * R₁ ≤ 2 * E.totalWindowRadius := by
  rw [h.totalWindowRadius]
  omega
theorem exists_output_row_eq_input :
    integerMatrixSubspaceImage (fromCols (truncatedTriangularBasisMatrix (a : ℤ) c (2 * R₁) (2 * E.totalWindowRadius))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (shuktaSubspaceDirectSum (h.recoverAtThreePoints.divisorConstrainedLevel (2 * E.totalWindowRadius)) (PolynomialFiltrations.integralStepWindow (E.z 3) R₁)) = ⊤ := by
  refine graph_row_image_top_of_rank_eq _ ?_
  rw [← h.abc_sections_eq_triple_inf_comap h.two_le_residue_prime, rank_sections_of_total_radius_le _ le_rfl, rank_sections_of_total_radius_le _ (by rw [h.triple_total_radius_eq, h.totalWindowRadius]; omega),
    rank_integral_jet_eq_mean_add_radius h.fourth_node_has_integral_cutoff, h.triple_total_radius_eq]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, recoverAtThreePoints, h.range, h.totalWindowRadius, A.mass]
  ring
variable (d : ShuktaDegree A)

open Nat PolynomialFiltrations Finset in
theorem filteredCoefficientSubmodule {m} (hPowerRowDegreeBound : d.rationalMatrixDegreeDefect (integerStepDirectSum (E.z 0) R₀) (rationalPowerRowMatrix (c / a) R₀) ≤
      (E.z 0).slopeMoment * Real.log (c / a) + m) :
    d.localPointAdjustedDegree ν (h.recoverAtThreePoints.divisorConstrainedLevel (2 * E.totalWindowRadius)) - d.localPointAdjustedFiltrationDegree ν (E.z 3) + A.valuationFiltrationPairingSum a (E.z 3) (E.z 0) +
        A.valuationFiltrationPairingSum b (E.z 3) (E.z 1) + A.valuationFiltrationPairingSum c (E.z 3) (E.z 2) + d.powerRowFiltrationDefect (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.totalWindowRadius + ∑ v, (E.z v).slopeMoment) * (R₁ - (E.z 3).slopeMoment) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.totalWindowRadius + R₀)) + mulLogTwiceNat (2 * E.totalWindowRadius + 2 * R₁) +
          2 * R₁ * (m + 3 * mulLogTwiceNat (4 * R₀ + 3)) +
          3 * mulLogTwiceNat ((2 * R₀ + 2) * (2 * R₁) + (2 * E.totalWindowRadius + 2 * R₁))) ≤
      d.localPointAdjustedDegree ν (E.divisorConstrainedLevel (2 * E.totalWindowRadius)) := by
  have hΓ := node_subspace_is_generated _ h.recoverAtThreePoints.fin (2 * E.totalWindowRadius)
  have hs := disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨h.prime_divisors_disjoint_local_support (by simp [mul_assoc]) h.abc_left_ne_zero,
      h.prime_divisors_disjoint_local_support (by simp [mul_assoc, mul_left_comm a b]) h.abc_right_ne_zero⟩,
      h.prime_divisors_disjoint_local_support (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.abc_sum_ne_zero⟩
  have top := h.exists_output_row_eq_input
  rw [integerMatrixSubspaceImage, cast_int_fromCols_append_identity, matrix_map_direct_sum_fromCols, subspace_map_one, cast_int_truncated_triangular_basis h.two_le_residue_prime] at top
  obtain ⟨q, hq, statusFlagWeight⟩ := exists_scaled_abc_row_defect_le d h.a_pos (h.add ▸ Nat.le_add_right a b) h.two_le_residue_prime hΓ (h.fin 0) (h.int 0)
    (h.fin 3) (by simpa [standardTriple, adapted_jet_one_eq_coefficient_product] using h.sections_le_node_constraints (2 * E.totalWindowRadius) 0) top hPowerRowDegreeBound
  have hGraphAdjustedDegreeBound := adjusted_degree_inf_comap_ge d _ ν hΓ (S := integralStepWindow (E.z 3) R₁) (is_generated_coordinate_product fun j ↦ (h.fin 3).2 _) h.exists_output_row_eq_input _ hs hq
  rw [← h.abc_sections_eq_triple_inf_comap h.two_le_residue_prime, cast_int_truncated_triangular_basis h.two_le_residue_prime] at hGraphAdjustedDegreeBound
  have hFourthStepSumDegreeEq : d.localPointAdjustedDegree ν (integralStepWindow (E.z 3) R₁) = -d.localPointAdjustedFiltrationDegree ν (E.z 3) := by
    rw [integralStepWindow, d.adjusted_degree_unit_direct_sum ν fun j ↦ (h.fin 3).2 _, d.adjusted_filtration_degree_eq_neg_sum ν (h.fin 3) h.fourth_node_has_integral_cutoff, neg_neg,
      sum_ioc_eq_reverse_range R₁ fun x ↦ d.localPointAdjustedDegree ν ((E.z 3).step x)]
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (w : standardTriple v 0 0 * a + standardTriple v 0 1 * c = (u : ℤ)) := by
    have := valuation_pairing_le_graph_defect d hΓ (h.fin _) (h.fin 3) h.fourth_node_has_integral_cutoff (triple_matrix_det_ne_zero v)
      (h.sections_le_node_constraints _ v) h.exists_output_row_eq_input hu fun j i ↦ w ▸ node_linear_eval_pow_dvd_basis_entry h.two_le_residue_prime _ _ j i
    rwa [sum_deficit_mul_affine_eq h.fourth_node_has_integral_cutoff (R₀ - (E.z v.castSucc).slopeMoment) 1 fun j ↦ ?_, one_mul] at this
    ring
  have ka := key 0 a h.abc_left_ne_zero (by simp [standardTriple])
  have kb := key 1 b h.abc_right_ne_zero (by simp [standardTriple]; have := h.add; omega)
  have kc := key 2 c h.abc_sum_ne_zero (by simp [standardTriple])
  simp only [Fin.reduceCastSucc] at ka kb kc
  rw [sum_union (disjoint_union_left.2 ⟨disjoint_prime_factors_of_coprime h.abc_left_ne_zero h.abc_sum_ne_zero h.abc_left_coprime_sum,
    disjoint_prime_factors_of_coprime h.abc_right_ne_zero h.abc_sum_ne_zero h.abc_right_coprime_sum⟩),
    sum_union (disjoint_prime_factors_of_coprime h.abc_left_ne_zero h.abc_right_ne_zero h.localMatrixComap)] at hGraphAdjustedDegreeBound
  have hWitnessSecondCondition : (0 : ℝ) < b := by exact_mod_cast pos_of_ne_zero h.abc_right_ne_zero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast pos_of_ne_zero h.abc_sum_ne_zero
  rw [Real.log_div hc0.ne' (cast_ne_zero.2 h.abc_left_ne_zero), sum_deficit_mul_affine_eq h.fourth_node_has_integral_cutoff ((2 * E.totalWindowRadius : ℕ) * Real.log 2 + ((2 * E.totalWindowRadius : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).slopeMoment) * (Real.log c - Real.log a)) (Real.log a) fun j ↦ ?_] at statusFlagWeight
  swap
  · ring
  have hLogSumLeLogTwoAddLogRight : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hWitnessSecondCondition.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have radiusWitness := cast_nonneg (α := ℝ) R₀
  have hRadiusBoundOrEq := cast_nonneg (α := ℝ) R₁
  have K := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (abs_mean_le_of_integral_cutoff (h.int 1) : |(E.z 1).slopeMoment| ≤ R₀)
  have μ3 := abs_le.1 (abs_mean_le_of_integral_cutoff h.fourth_node_has_integral_cutoff)
  have F := sub_nonneg.2 μ3.2
  push_cast [h.totalWindowRadius, Fintype.card_fin, Fin.sum_univ_four] at statusFlagWeight hGraphAdjustedDegreeBound ⊢
  linarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 hLogSumLeLogTwoAddLogRight) (mul_nonneg (sub_nonneg.2 μ1.2) F),
    mul_le_mul_of_nonneg_right (Real.log_le_log hWitnessSecondCondition (cast_le.2 (h.add ▸ Nat.le_add_left b a))) (jet_deficit_moment_nonneg (z := E.z 3) (R := R₁)),
    mul_le_mul_of_nonneg_left (jet_deficit_moment_le_two_mul_sq (z := E.z 3) (R := R₁)) K,
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).slopeMoment) ^ 2 ≤ 4 * R₁ ^ 2) K, mul_nonneg K F,
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : (R₁ : ℝ) - (E.z 3).slopeMoment ≤ 2 * R₁)
      (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).slopeMoment ≤ 8 * R₀ + 2 * R₁) (by linarith) (by positivity)) L2]
end AbcNodeConfiguration
end AbcNodePairings
open MeasureTheory Filter Topology MetricCone CompleteCAT0Space
namespace BlockwiseDegreeEstimates

section
variable {L : Type} [NormalizedCompleteValuedLattice L] {δ : ℝ}

/-- Scales, translates by `j * δ / 2`, and discretizes a filtration so that its steps read the grid indices of parity `j` of the original. -/
def gridHalf (hδ : 0 < δ) (j : ℤ) (w : ValuedFiltration L) :=
  (((1 / 2 : ℝ≥0) • w).translateLevels (j * δ / 2)).discretizeLevels δ 0 hδ

theorem grid_half_step (hδ : 0 < δ) j (w : ValuedFiltration L) a :
    (gridHalf hδ j w).step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ) := by
  simp [gridHalf, ValuedFiltration.smul_filtration_step]
  ring_nf
open Int in
/-- A grid half of parity `j ∈ {0, 1}` of a double-radius grid filtration is bounded on the grid of half that radius. -/
theorem bounded_grid_half (hδ : 0 < δ) {r : ℕ} {w : ValuedFiltration L} (hw : IsBoundedGridFiltration w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) : IsBoundedGridFiltration (gridHalf hδ j w) δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · simp [grid_half_step, hδ.ne']
  · rw [grid_half_step, neg_div, mul_div_cancel_right₀ _ hδ.ne', ceil_neg, floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [grid_half_step]
    have hc := lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    exact hw.2.2 _ (by push_cast; nlinarith)
open Finset in
theorem sum_even_odd_eq_doubled_interval (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← sum_filter_add_sum_filter_not _ Even f]
  congr 1 <;> [refine sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_; refine sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_] <;>
    intro i hi <;> simp_all [Int.even_iff] <;> omega
theorem half_smul_convolution_eq_mid (y z : ValuedFiltration L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : totalValuation L = 1)
include hm

theorem centered_norm_le_grid_radius {y : ValuedFiltration L} {R} (hR : 0 ≤ R) (hy : IsBoundedGridFiltration y δ R) : radialNorm y.centerBySlopeMoment ≤ R :=
  (ValuedFiltration.centered_norm_le_norm hm y).trans <| (sq_le_sq₀ (radial_norm_nonneg y) hR).1 <| by
    simpa [hm] using ValuedFiltration.radial_norm_sq_le_of_bounded_steps hy.2.1 hy.2.2
/-- CAT(0) midpoint convexity bounds the squared centered norm of a mesh approximation by the midpoint estimate plus a grid error. -/
theorem centered_norm_sq_le_midpoint_bound {y z : ValuedFiltration L} {R} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : IsBoundedGridFiltration y δ R) (hz : IsBoundedGridFiltration z δ R) j :
    radialNorm (gridHalf hδ j (y ⊞₂ z)).centerBySlopeMoment ^ 2 ≤ (radialNorm y.centerBySlopeMoment ^ 2 + radialNorm z.centerBySlopeMoment ^ 2) / 2 - dist y.centerBySlopeMoment z.centerBySlopeMoment ^ 2 / 4 + 3 * R * δ := by
  have hu : radialNorm (gridHalf hδ j (y ⊞₂ z)).centerBySlopeMoment ≤ radialNorm (mid y z).centerBySlopeMoment + δ := by
    rw [gridHalf, half_smul_convolution_eq_mid, ← ValuedFiltration.centered_shift_eq hm (mid y z) (j * δ / 2)]
    set x := (mid y z).translateLevels (j * δ / 2)
    have h₂ := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val hδ x (θ := 0)
    rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
    simp only [radialNorm]
    linarith [ValuedFiltration.centered_dist_le_dist hm (x.discretizeLevels δ 0 hδ) x, dist_triangle (x.discretizeLevels δ 0 hδ).centerBySlopeMoment x.centerBySlopeMoment 0]
  have hc := ValuedFiltration.centered_midpoint_variance_le hm y z
  have ny := centered_norm_le_grid_radius hm (hδ.le.trans hR) hy
  have nz := centered_norm_le_grid_radius hm (hδ.le.trans hR) hz
  have hCenteredMidpointNormLe := (sq_le_sq₀ (radial_norm_nonneg _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.centerBySlopeMoment z.centerBySlopeMoment), radial_norm_nonneg y.centerBySlopeMoment, radial_norm_nonneg z.centerBySlopeMoment])
  nlinarith [mul_le_mul hu hu (radial_norm_nonneg _) ((radial_norm_nonneg _).trans hu), mul_le_mul_of_nonneg_right hCenteredMidpointNormLe hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
end

variable {A} (d : ShuktaDegree A) (ν : A.PrimeLocalPointFamily)

def IsScaledIntegral (A : ArithmeticShukta) δ R := {y | A.IsFinitelyGeneratedFiltration y ∧ IsBoundedGridFiltration y δ R}

def windowBump (Λ : ℝ) (y : A.M.F) := -d.localPointAdjustedFiltrationDegree ν y - Λ / 2 * radialNorm y.centerBySlopeMoment ^ 2

theorem grid_half_is_fg {δ : ℝ} (hδ : 0 < δ) {j} {w : A.M.F} (h : A.IsFinitelyGeneratedFiltration w) : A.IsFinitelyGeneratedFiltration (gridHalf hδ j w) :=
  ((h.smul _).translateLevels _).discretizeLevels 0 hδ
/-- Records an upper bound and a midpoint improvement inequality with a squared distance bonus and an additive error. -/
structure HasApproximateMidpointGain {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

/-- A near-maximizer belongs to the feasible set and satisfies both the objective gap bound and a quadratic penalty for distance. -/
structure IsQuantitativeNearMaximizer {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  leftProjectionSubspace : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

/-- A bounded objective with the approximate midpoint gain has a near-maximizer satisfying the quantitative distance penalty. -/
theorem HasApproximateMidpointGain.exists_quantitative_near_maximizer {F X} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε Ψ} (h : HasApproximateMidpointGain 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, IsQuantitativeNearMaximizer 𝓕 π Λ ε Ψ y := by
  have top := fun z hz ↦ le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, has_nontrivial_field_element⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self _ hε)
  refine ⟨y, hy, fun z hz ↦ by linarith [top z hz], fun z hz ↦ ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

open Finset in
/-- For a finite family of coordinate sets, squared distance to the fixed points of their intersection is bounded by the sum of squared distances. -/
theorem dist_sq_proj_inf_le_sum_sq {X : Type} [MetricSpace X] [CompleteCAT0Space X] [MulAction (finiteRenamingGroup RichIndex) X]
    [IsIsometricSMul (finiteRenamingGroup RichIndex) X] (fix : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) {β : Type} (J : β → Finset RichIndex) p {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (partitionFixedPoints X (coordPartition (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (partitionFixedPoints X (coordPartition (J i))) p) ^ 2 := by
  induction hs using Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [inf'_cons hs, sum_cons, inf_eq_inter]
    exact (dist_sq_proj_inter_le_add fix _ _ p).trans (add_le_add le_rfl ih)
variable {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : finiteRenamingGroup RichIndex) : A.PrimeLocalPointFamily :=
  ⟨ν.supp, fun ℓ ↦ g • ν.n ℓ, fun ℓ ↦ (A.local_action_preserves_height_origin ℓ g _).1.trans (ν.integerMatrixDegreeDefect ℓ)⟩
def selectedGradedLayers (s : Finset (Fin B)) : A.PrimeLocalPointFamily := ⟨ν.supp.filter fun ℓ ↦ c ℓ ∈ s, ν.n, ν.integerMatrixDegreeDefect⟩
def size i := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ShiftedLatticeFiltration.o * Real.log ℓ

theorem prime_block_size_nonneg i : 0 ≤ size ν c i := by
  unfold size; positivity

theorem prime_block_size_move_eq g (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg (· * _) ?_
  conv_lhs => rw [← (A.local_action_preserves_height_origin ℓ g (ν.n ℓ)).2]
  exact _root_.dist_smul ..

theorem selected_local_points_univ : selectedGradedLayers ν c .univ = ν := by
  cases ν
  simp [selectedGradedLayers]

theorem adjusted_degree_move_act_eq g (hy : A.IsFinitelyGeneratedFiltration y) : d.localPointAdjustedFiltrationDegree (move ν g) (A.toFilteredSubspaceSystem.actOnFiltration g y) = d.localPointAdjustedFiltrationDegree ν y := by
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, move, d.filtration_degree_action_eq g hy, (A.local_projection_and_pairing_action _ g y y _).2]

theorem adjusted_degree_eq_of_points_fixed {g} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.IsFinitelyGeneratedFiltration y) :
    d.localPointAdjustedFiltrationDegree ν (A.toFilteredSubspaceSystem.actOnFiltration g y) = d.localPointAdjustedFiltrationDegree ν y := by
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, d.filtration_degree_action_eq g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [← (A.local_projection_and_pairing_action ℓ g y y _).2, h ℓ hℓ])

theorem bounded_grid_of_renaming_action g {δ R : ℝ} (h : IsBoundedGridFiltration y δ R) : IsBoundedGridFiltration (A.toFilteredSubspaceSystem.actOnFiltration g y) δ R := by
  exact ⟨fun a ↦ by rw [A.filtration_action_step, A.filtration_action_step, h.1 a], by simp [A.filtration_action_step, h.2.1], fun a ha ↦ by simp [A.filtration_action_step, h.2.2 a ha]⟩

theorem center_renaming_filtration g y : (A.actOnFiltration g y).centerBySlopeMoment = A.actOnFiltration g y.centerBySlopeMoment := by
  rw [ValuedFiltration.centerBySlopeMoment, ValuedFiltration.centerBySlopeMoment, A.filtration_action_preserves_mean, ← A.filtration_action_shift]

theorem centered_norm_renaming_eq g y : radialNorm (A.toFilteredSubspaceSystem.actOnFiltration g y).centerBySlopeMoment = radialNorm y.centerBySlopeMoment := by
  rw [center_renaming_filtration]
  simpa [radialNorm, A.filtration_action_zero] using (A.filtration_action_isometry g).dist_eq y.centerBySlopeMoment 0

open Finset Real ShiftedLatticeFiltration in
/-- The negative adjusted degree for selected blocks is bounded by their available block count times the uniform size and centered norm. -/
theorem neg_adjusted_degree_le_block_size (ha : ∀ i, size ν c i ≤ a) s (hy : A.IsFinitelyGeneratedFiltration y) :
    -d.localPointAdjustedFiltrationDegree (selectedGradedLayers ν c s) y ≤ B * a * radialNorm y.centerBySlopeMoment := by
  have hPointwiseSpecializationBound : ∀ ℓ ∈ (selectedGradedLayers ν c s).supp, log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      radialNorm y.centerBySlopeMoment * (dist (ν.n ℓ) o * log ℓ) := fun ℓ _ ↦ by
    nlinarith [le_of_abs_le ((A.pl ℓ).abs_busemann_le_norm_mul_dist y (ν.n ℓ)), Real.log_natCast_nonneg ℓ]
  have sub : ∑ ℓ ∈ (selectedGradedLayers ν c s).supp, dist (ν.n ℓ) o * log ℓ ≤ B * a :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ℓ _ _ ↦ by positivity).trans
      (by rw [← sum_fiberwise ν.supp c]; exact (sum_le_sum fun i _ ↦ ha i).trans (by simp))
  have := sum_le_sum hPointwiseSpecializationBound
  rw [← mul_sum] at this
  simp only [ShuktaDegree.localPointAdjustedFiltrationDegree, selectedGradedLayers] at *
  nlinarith [d.filtration_degree_nonneg hy, radial_norm_nonneg y.centerBySlopeMoment]

open Finset in
theorem window_bump_sub_erase_eq_block_sum (Λ : ℝ) i y :
    windowBump d (selectedGradedLayers ν c .univ) Λ y - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [windowBump, ShuktaDegree.localPointAdjustedFiltrationDegree, selectedGradedLayers, mem_univ, filter_true_of_mem fun _ _ ↦ trivial,
    mem_erase, and_true]
  rw [← sum_filter_add_sum_filter_not ν.supp (fun ℓ ↦ c ℓ = i)]
  ring

open ValuedFiltration Finset in
theorem profileQuantile_bounded_on_Ioc [NeZero B] {I : Fin B → Finset RichIndex} (hI : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ partitionStabilizer (coordPartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.HasGridBoxDefectLowerBound C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ IsScaledIntegral A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.localPointAdjustedFiltrationDegree ν z ≤ Λ / 2 * radialNorm z.centerBySlopeMoment ^ 2 + ε + B * a * t := by
  have ha0 := (prime_block_size_nonneg ν c 0).trans (ha 0)
  have hm : totalValuation (A.M.Sub Unit) = 1 := A.mass
  have up s y (hy : y ∈ IsScaledIntegral A δ (r * δ)) : windowBump d (selectedGradedLayers ν c s) Λ y ≤ B * a * radialNorm y.centerBySlopeMoment := by
    have := neg_adjusted_degree_le_block_size d ν c ha s hy.1
    simp only [windowBump]
    nlinarith [radial_norm_nonneg y.centerBySlopeMoment]
  have fix : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) A.M.F).Nonempty := ⟨0, fun g ↦ (A.smul_eq_act_on_filtration g 0).trans (A.filtration_action_zero g)⟩
  have H s : HasApproximateMidpointGain (IsScaledIntegral A δ (r * δ)) centerBySlopeMoment Λ ε (windowBump d (selectedGradedLayers ν c s) Λ) :=
    ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left (centered_norm_le_grid_radius hm (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy z hz ↦ by
        generalize selectedGradedLayers ν c s = μ
        obtain ⟨hy, my⟩ := hy
        obtain ⟨hz, mz⟩ := hz
        have hf := hy.box hz
        have hw := my.box hδ mz
        have : d.localPointAdjustedFiltrationDegree μ (gridHalf hδ 0 (y ⊞₂ z)) + d.localPointAdjustedFiltrationDegree μ (gridHalf hδ 1 (y ⊞₂ z)) = d.localPointAdjustedFiltrationDegree μ (y ⊞₂ z) := by
          simp only [d.adjusted_filtration_degree_eq_integral μ (grid_half_is_fg hδ hf), d.adjusted_filtration_degree_eq_integral μ hf]
          rw [← neg_add, neg_inj, (bounded_grid_half hδ hw le_rfl zero_le_one).intervalIntegral_ite_neg_eq hδ _ (d.adjusted_subspace_degree_bot μ) (d.adjusted_subspace_degree_top μ) le_rfl,
            (bounded_grid_half hδ hw zero_le_one le_rfl).intervalIntegral_ite_neg_eq hδ _ (d.adjusted_subspace_degree_bot μ) (d.adjusted_subspace_degree_top μ) le_rfl,
            hw.intervalIntegral_ite_neg_eq hδ _ (d.adjusted_subspace_degree_bot μ) (d.adjusted_subspace_degree_top μ) (r := 2 * r) (le_of_eq (by push_cast; ring)), ← sum_even_odd_eq_doubled_interval, mul_add]
          simp [grid_half_step, hδ.ne']
        have := d.adjusted_filtration_degree_box_le μ hC hδ hr hy hz my mz
        have k j := mul_le_mul_of_nonneg_left (centered_norm_sq_le_midpoint_bound hm hδ hr my mz j) hΛ.le
        have := k 0
        have := k 1
        rcases le_total (windowBump d μ Λ (gridHalf hδ 1 (y ⊞₂ z))) (windowBump d μ Λ (gridHalf hδ 0 (y ⊞₂ z))) with h | h <;>
          simp only [windowBump] at h ⊢
        · exact ⟨_, ⟨grid_half_is_fg hδ hf, bounded_grid_half hδ hw le_rfl zero_le_one⟩, by linarith⟩
        · exact ⟨_, ⟨grid_half_is_fg hδ hf, bounded_grid_half hδ hw zero_le_one le_rfl⟩, by linarith⟩⟩
  obtain ⟨y, hy⟩ := (H .univ).exists_quantitative_near_maximizer ⟨z, hz⟩ hε
  have T i : dist y.centerBySlopeMoment (proj (partitionFixedPoints A.M.F (coordPartition ((univ.erase i).biUnion I))) y.centerBySlopeMoment) ≤ 2 * a / Λ + 8 * √(ε / Λ) := by
    obtain ⟨y', hy'⟩ := (H (univ.erase i)).exists_quantitative_near_maximizer ⟨z, hz⟩ hε
    have := dist_proj_fixedPoints_le_sup_disp fix (coordPartition ((univ.erase i).biUnion I)) y'.centerBySlopeMoment (4 * √(ε / Λ)) fun g hg ↦ by
      rw [A.smul_eq_act_on_filtration, ← center_renaming_filtration, dist_comm]
      have e := hy'.leftProjectionSubspace _ ⟨hy'.mem.1.actOnFiltration g, bounded_grid_of_renaming_action g hy'.mem.2⟩
      simp only [windowBump, adjusted_degree_eq_of_points_fixed d (selectedGradedLayers ν c _) (fun ℓ hℓ ↦ fixed ℓ (mem_filter.1 hℓ).1 g
        fun ω ↦ funext fun n ↦ congrFun (hg ω) ⟨n.1, subset_biUnion_of_mem I (mem_filter.1 hℓ).2 n.2⟩) hy'.mem.1, centered_norm_renaming_eq] at e
      have sq : (dist y'.centerBySlopeMoment (A.actOnFiltration g y').centerBySlopeMoment / 4) ^ 2 ≤ ε / Λ := by
        rw [le_div_iff₀ hΛ]
        nlinarith
      linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]
    have D : dist y.centerBySlopeMoment y'.centerBySlopeMoment ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
      have N : (windowBump d (selectedGradedLayers ν c .univ) Λ y - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ y) - (windowBump d (selectedGradedLayers ν c .univ) Λ y' - windowBump d (selectedGradedLayers ν c (univ.erase i)) Λ y') ≤ a * dist y.centerBySlopeMoment y'.centerBySlopeMoment := by
        rw [window_bump_sub_erase_eq_block_sum, window_bump_sub_erase_eq_block_sum, ← sum_sub_distrib, mul_comm]
        refine (sum_le_sum fun ℓ _ ↦ ?_).trans ((mul_sum ..).symm.trans_le (mul_le_mul_of_nonneg_left (ha i) dist_nonneg))
        have h := ((A.pl ℓ).centered_lift_metric_and_slope y y').2.2.2.2 (ν.n ℓ) _ (ν.integerMatrixDegreeDefect ℓ) (A.pl ℓ).defect_base_pow_eq_zero
        simp only [(A.pl ℓ).filtration_busemann_slope_at_origin, sub_self, sub_zero] at h
        nlinarith [le_of_abs_le h, Real.log_natCast_nonneg ℓ]
      have s1 := hy.leftProjectionSubspace y' hy'.mem
      have s2 := hy'.leftProjectionSubspace y hy.mem
      rw [dist_comm y'.centerBySlopeMoment] at s2
      have hr := Real.sq_sqrt (div_nonneg hε.le hΛ.le)
      have hB := Real.sqrt_nonneg (ε / Λ)
      generalize dist y.centerBySlopeMoment y'.centerBySlopeMoment = x at *
      generalize √(ε / Λ) = t at *
      have key : Λ * x ^ 2 ≤ 2 * a * x + 16 * (Λ * t ^ 2) := by
        rw [hr, mul_div_cancel₀ _ hΛ.ne']
        linarith
      rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
      nlinarith [mul_nonneg hΛ.le hB]
    linarith [(dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints fix _) y.centerBySlopeMoment (proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints fix (coordPartition ((univ.erase i).biUnion I))) y'.centerBySlopeMoment)).trans (dist_triangle _ y'.centerBySlopeMoment _)]
  obtain ⟨q, hq, hdist⟩ : ∃ q ∈ MulAction.fixedPoints (finiteRenamingGroup RichIndex) A.M.F, dist y.centerBySlopeMoment q ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
    refine ⟨proj (partitionFixedPoints A.M.F (coordPartition ∅)) y.centerBySlopeMoment, ?_, ?_⟩
    · rw [← partitionFixedPoints_empty_eq_all]
      exact proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints fix _) _
    have e : univ.inf' univ_nonempty (fun i ↦ (univ.erase i).biUnion I) = ∅ := by
      refine eq_empty_of_forall_notMem fun n hn ↦ ?_
      have all := fun i ↦ by simpa using mem_of_subset (inf'_le _ (mem_univ i)) hn
      obtain ⟨j, -, hj⟩ := all 0
      obtain ⟨k, hkj, hk⟩ := all j
      exact disjoint_left.1 (hI hkj) hk hj
    simpa [e] using (dist_sq_proj_inf_le_sum_sq fix (fun i ↦ (univ.erase i).biUnion I) y.centerBySlopeMoment univ_nonempty).trans
      (sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (T i) 2)
  have q0 := A.centered_filtration_eq_zero_of_fixed q fun g ↦ (A.smul_eq_act_on_filtration g q).symm.trans (hq g)
  have hq : radialNorm y.centerBySlopeMoment ≤ dist y.centerBySlopeMoment q := by
    simpa [centered_idem hm, q0, radialNorm] using centered_dist_le_dist hm y.centerBySlopeMoment q
  refine ⟨radialNorm y.centerBySlopeMoment, (pow_le_pow_left₀ (radial_norm_nonneg _) hq 2).trans hdist, ?_⟩
  have h1 := hy.le z hz
  have h2 := up .univ y hy.mem
  simp only [windowBump, selected_local_points_univ] at h1 h2
  nlinarith [radial_norm_nonneg y.centerBySlopeMoment]

end BlockwiseDegreeEstimates
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

/-- Mapping an integer matrix cast to the source field through the algebra map agrees with casting directly to the extension field. -/
private theorem int_matrix_cast_algebra_map {ι κ} (t : Matrix κ ι ℤ) : (castIntMatrix K t).map (algebraMap K K') = castIntMatrix K' t := by
  ext
  simp

namespace RankedSubspaceSystem.BaseChange
variable {M : RankedSubspaceSystem K} {N : RankedSubspaceSystem K'} (B : RankedSubspaceSystem.BaseChange M N) {ι : Type} [Fintype ι]

/-- Regards the subspace map of a scalar extension as an order homomorphism. -/
private def scalarExtensionOrderHom ι [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

/-- Scalar extension preserves the relative rank of two subspaces. -/
private theorem scalar_extension_preserves_rel_rank S S' : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, ← InfHomClass.map_inf, B.rank_app_eq]
end RankedSubspaceSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

/-- An equivariant algebraic scalar extension of the ranked system supplies the data needed to extend its filtration realization. -/
private theorem FilteredSubspaceSystem.filtered_extension_of_scalar_extension (A : FilteredSubspaceSystem K) {N : RankedSubspaceSystem K'} (B : RankedSubspaceSystem.BaseChange A.M N)
    {b : RankedSubspaceSystem.SubspaceSystemAction _ N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.FilteredReductionHom N (B.scalarExtensionOrderHom Unit) b where
  subspaceRank := B.rank_app_eq Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.rank_app_eq Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i ↦ (A.F (c.pow (x i))).step (a i))
      (fun i ↦ (A.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))
      (fun t j ↦ A.power c t (x ∘ j) (a ∘ j) fun i ↦ hx (j i)) v id



open ScalarRestrictionCalculus RankedSubspaceSystem IntermediateField Module in
/-- An admissible prime-field reduction extends to the algebraic closure with invariance of special-fiber matrix-image ranks under Frobenius. -/
theorem ShuktaReductionData.exists_frobenius_invariant_reduction (P : Nat.Primes) [Fact P.1.Prime] {A : FilteredSubspaceSystem ℚ} {T} {b : SaturatedSubspaceEmbedding A.M T}
    (r : ShuktaReductionData A b (ZMod P.1)) : ∃ r' : ShuktaReductionData A b (primeFieldAlgClosure P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ _) (S : A.M.Sub κ),
      subspaceRank ((r'.red S).map (t.map (· ^ P.1))) = subspaceRank ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_baseChange (K' := primeFieldAlgClosure P)
  obtain ⟨a, ha⟩ := B.exists_equivariant_group_action ⟨r.res.act, r.res.subspace_action_preserves_rank⟩
  refine ⟨{ res := (r.res.filtered_extension_of_scalar_extension B (ha · Unit)).shukta_witness_of_extremal_flat
            red := (B.scalarExtensionOrderHom _).comp r.red
            reduction_preserves_rank S := (B.rank_app_eq _ _).trans (r.reduction_preserves_rank S)
            reduction_realization_step x c hx := congrArg (B.app Unit) (r.reduction_realization_step x c hx)
            reduction_equivariant g ι _ S := (congrArg (B.app ι) (r.reduction_equivariant g ι S)).trans (ha g ι _).symm
            reduction_preserves_direct_sum S S' := (congrArg (B.app _) (r.reduction_preserves_direct_sum S S')).trans (B.subspace_hom_app_direct_sum _ _)
            reduction_map_le_and_defect_le t S := ?_ }, fun t S ↦ ?_⟩
  · obtain ⟨le, rel⟩ := r.reduction_map_le_and_defect_le t S
    have e := B.app_map_eq (castIntMatrix (ZMod P.1) t) (r.red S)
    rw [int_matrix_cast_algebra_map] at e
    exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
      (congrArg (N.rel _) e.symm).trans_le ((B.scalar_extension_preserves_rel_rank _ _).trans_le rel)⟩
  let F := adjoin (ZMod P.1) (Set.range (Function.uncurry t))
  have : FiniteDimensional (ZMod P.1) F := finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let β := finBasis (ZMod P.1) F
  let v : Matrix _ _ F := fun k i ↦ ⟨t k i, subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F := { frobenius F P.1 with commutes' c := (map_pow _ c _).symm.trans (congrArg _ (ZMod.pow_card c)) }
  have pos : (Fintype.card (Fin (finrank (ZMod P.1) F)) : ℝ) ≠ 0 := by simp [finrank_pos.ne']
  exact mul_left_cancel₀ pos ((B.reg F β (v.map σ) _).trans ((mul_left_cancel₀ pos (rank_restrict_matrix_of_algHom σ β β v _)).trans (B.reg F β v _).symm))

open Nat RankedSubspaceSystem in
/-- Constructs an arithmetic Shukta whose localizations preserve generating-step joins and whose reduced matrix-image ranks are Frobenius invariant. -/
theorem ShuktaConstructionData.exists_exact_frobenius_shukta (Z : ShuktaConstructionData) : ∃ A : ArithmeticShukta,
    (∀ ℓ : Primes, ∀ U ∈ A.generatingFiltrationSteps, ∀ U' ∈ A.generatingFiltrationSteps, A.localSubspaceOrderHom ℓ (U ⊔ U') = A.localSubspaceOrderHom ℓ U ⊔ A.localSubspaceOrderHom ℓ U') ∧
    ∀ (P : Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (primeFieldAlgClosure P)) (S : A.M.Sub κ),
      subspaceRank ((A.red P S).map (t.map (· ^ (P : ℕ)))) = subspaceRank ((A.red P S).map t) := by
  have D (ℓ : Primes) : Z.PrimeLocalData ℓ := (Z.exists_prime_local_data ℓ.2).some
  choose r hr using fun P : Primes ↦ haveI : Fact P.1.Prime := ⟨P.2⟩; (D P).nonempty_zmod_reduction_data.some.exists_frobenius_invariant_reduction P
  refine ⟨{
    toFilteredSubspaceSystem := Z.toFilteredSubspaceSystem2
    prod := Z.prod
    dense ι _ _ := (Z.gen ι).ge trivial
    pl ℓ := (D ℓ).localizationMorphism.toPlaceEmbedding Z.rep.mass
    local_realization_base_eq_univ _ := rfl
    local_scalar_map_eq_valuation_shift ℓ := (D ℓ).has_prime_shift_action ℓ.2
    localSubspaceOrderHom ℓ := (D ℓ).localizationMorphism.localSubspaceOrderHom
    local_order_hom_eq_realization _ _ := rfl
    local_image_pure_and_rank_eq ℓ := (D ℓ).localizationMorphism.pure
    localization_preserves_direct_sum ℓ := (D ℓ).localizationMorphism.degree_direct_sum_of_generated
    localization_inf_comap ℓ := (D ℓ).localizationMorphism.comap
    local_matrix_image_le ℓ := (D ℓ).localizationMorphism.map
    localSubspaceAction ℓ := (D ℓ).act
    localization_equivariant ℓ g _ _ := (D ℓ).exists_equivariant_local_action ℓ.2 g
    exists_weighted_local_defect_bound := Z.exists_adelic_chain_entropy_bound D
    res P := (r P).res
    red P := (r P).red
    reduction_preserves_rank P := (r P).reduction_preserves_rank
    reduction_realization_step P := (r P).reduction_realization_step
    reduction_equivariant P := (r P).reduction_equivariant
    reduction_preserves_direct_sum P := (r P).reduction_preserves_direct_sum
    reduction_map_le_and_defect_le P := (r P).reduction_map_le_and_defect_le }, ?_, hr⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact (D ℓ).loc_step_sup_exact ℓ.2 hx hx' a a'

namespace PolynomialFiltrations.IsBoundedIntegralFiltration
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z : M.F} {r : ℕ}

theorem has_bounded_filtration_support (h : IsBoundedIntegralFiltration z r) : z.HasPrimeSupportInClosedInterval r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem intervalIntegral_ite_neg_eq (h : IsBoundedIntegralFiltration z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using integral_grid_step_eq_finset_sum (f := χ ∘ z.step) one_pos (r := r)
    (fun a ↦ by simp [← h.1 a]) (fun a ha ↦ by simp [h.has_bounded_filtration_support.low a (by simpa using ha), h₁])
    fun a ha ↦ by simp [h.has_bounded_filtration_support.high a (by simpa using ha), h₀]
end PolynomialFiltrations.IsBoundedIntegralFiltration


/-- An ultrafilter tending to infinity on the naturals carries a real scale diverging along it. -/
structure UltralimitScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendsto_scale_at_top : Tendsto u 𝒰 atTop

namespace ScaledUltralimits
def IsScaleBoundedFiltrationSequence (σ : UltralimitScale) (m : ℕ → ℕ) :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J


structure CoordinateSubspace (A : ArithmeticShukta) (σ : UltralimitScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.IsGeneratedSubspace (S J)
  dist_le_max_sub : IsScaleBoundedFiltrationSequence σ fun J ↦ Fintype.card (ι J)
attribute [instance] CoordinateSubspace.fin
end ScaledUltralimits
namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {A B n : T.Sub Unit}

theorem rel_ne_top_of_lattice_mem (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨A, hA⟩ ⟨B, hB⟩


theorem le_of_rel_le_forall_pos (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B :=
  T.strict (((ENNReal.toReal_eq_zero_iff _).1 ((le_of_forall_gt_imp_ge_of_dense h).antisymm ENNReal.toReal_nonneg)).resolve_right hfin)

theorem le_of_le_all_negative_tensor_shifts (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.approx_tensor_pow (-ε) n) : A ≤ n := by
  have fin ε : T.rel (T.approx_tensor_pow (-ε) n) n ≠ ∞ := rel_ne_top_of_lattice_mem (shift_mem_lattice _ hn) hn
  have key ε (hε : ε > 0) : T.rel A n ≤ T.rel (T.approx_tensor_pow (-ε) n) n := (T.rel_triangle_bound A _ n).trans_eq (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  refine le_of_rel_le_forall_pos (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε ↦ (ENNReal.toReal_mono (fin ε) (key ε hε)).trans_eq ?_
  have hC := T.lattice_le_closed _ hn
  rw [relative_rank_eq_degree_defect_sub (shift_mem_lattice _ hn) hn ((shift_zero_closed hC).ge.trans (shift_anti_closed (by linarith : -ε ≤ 0) hC)), defect_shift_closed_eq _ hn]
  simp


end ClosedSubspaceSystem

namespace FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏) {y : ValuedFiltration 𝔏} {R : ℝ}
theorem lift_filtration_bound_of_rank_control n : v.b 0 n = 0 := by
  simpa using v.busemann_scale_translate 0 0 0 n

theorem dist_place_map_le y y' : dist (v.centeredFiltrationLift y) (v.centeredFiltrationLift y') ≤ dist y y' :=
  (v.centered_lift_metric_and_slope y y').1.trans (ValuedFiltration.centered_dist_le_dist v.total_valuation_eq_one y y')



open ClosedSubspaceSystem in
/-- If every shifted filtration step lies below a closed lattice point, the filtration realization at the place also lies below it. -/
theorem place_filtration_le_of_step_bounds (hy : y.HasPrimeSupportInClosedInterval R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.approx_tensor_pow (-β) (v.localSubspaceOrderHom (y.step β)) ≤ n) : (v.filtrationLift y).pt.1 ≤ n := by
  refine le_of_rel_le_forall_pos (rel_ne_top_of_lattice_mem (v.filtrationLift y).pt.2 hn) fun δ hδ ↦ ?_
  set z := y.discretizeLevels δ 0 hδ
  refine (ENNReal.toReal_mono (rel_ne_top_of_lattice_mem (v.filtrationLift y).pt.2 (v.filtrationLift z).pt.2) ((v.T.rel_triangle_bound _ _ n).trans_eq (by rw [v.T.rel_eq_zero_of_le ((v.finite_range_lift_spec z (hy.finite_range_discretize_of_bounded hδ)).2 <|
    Set.forall_mem_range.2 fun β ↦
      ((shift_le_shift_iff_closed _ (v.pure _).1 (v.pure _).1).2 (v.localSubspaceOrderHom.mono (ValuedFiltration.step_discretize_zero_le_step y hδ β))).trans
        (h β)), add_zero]))).trans
    <| (to_real_rel_le_point_dist _ _).trans <| (v.lipschitz_filtration_lift.dist_le_mul y z).trans ?_
  simpa [v.total_valuation_eq_one] using ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) hδ y

theorem abs_local_pairing_sub_le_filter_dist y y' {n} (h0 : v.integerMatrixDegreeDefect n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n ShiftedLatticeFiltration.o := by
  simpa [v.filtration_busemann_slope_at_origin] using ((v.centered_lift_metric_and_slope y y').2.2.2.2 n _ h0 v.defect_base_pow_eq_zero).trans (mul_le_mul_of_nonneg_right (ValuedFiltration.dist_center_by_moment_le_two_mul v.total_valuation_eq_one y y') dist_nonneg)

theorem abs_local_pairing_sub_le_point_dist y {n n'} (h0 : v.integerMatrixDegreeDefect n = 0) (hReindexedWeightCondition : v.integerMatrixDegreeDefect n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radialNorm y * dist n n' := by
  simpa [lift_filtration_bound_of_rank_control, radialNorm] using ((v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' h0 hReindexedWeightCondition).trans (mul_le_mul_of_nonneg_right (ValuedFiltration.dist_center_by_moment_le_two_mul v.total_valuation_eq_one y 0) dist_nonneg)




end FiltrationLift
end Shukta
namespace Shukta.PrimeLocalFiltrationGeometry

/-- A metric cone with box addition and a symmetric pairing compatible with distance, scaling, and box addition. -/
class BoxPairingCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  conePairing : X → X → ℝ
  cone_pairing_comm : ∀ x y, conePairing x y = conePairing y x
  dist_sq_eq_slope_difference_moment : ∀ x y, dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  cone_pairing_smul_smul : ∀ (t : ℝ≥0) x y, conePairing (t • x) y = t * conePairing x y
  pairing_add_le_pairing_box : ∀ z x y, conePairing z x + conePairing z y ≤ conePairing z (box x y)
  cone_box_comm : ∀ x y, box x y = box y x
  box_zero_right : ∀ x, box x 0 = x
  smul_box_distrib : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  box_smul_same : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  pairing_box_self : ∀ x y, conePairing (box x y) (box x y) = conePairing x x + conePairing y y + 2 * conePairing x y
  dist_box_right_nonexpansive : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export BoxPairingCone (conePairing)
infixl:65 " ⊞ " => BoxPairingCone.box






namespace CenteredFiltrationEstimates
variable {L} [NormalizedCompleteValuedLattice L] {K : Type} [Field K] {ρ : ℕ}
/-- In a normalized lattice, the distance from a filtration to its centering equals the absolute value of its mean. -/
theorem dist_centered_eq_abs_mean (hm : totalValuation L = 1) (x : ValuedFiltration L) : dist x x.centerBySlopeMoment = |x.slopeMoment| := by
  rw [dist_comm, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.dist_translate_self_of_total_val_one hm, abs_neg]
open FilteredSubspaceSystem in
theorem scale_bounded_filtration_discrete_sum {A : FilteredSubspaceSystem K} {y : A.M.F} (h : PolynomialFiltrations.IsBoundedIntegralFiltration y ρ) g :
    PolynomialFiltrations.IsBoundedIntegralFiltration (A.actOnFiltration g y) ρ :=
  ⟨fun a ↦ by rw [filtration_action_step, filtration_action_step, h.1 a], by simp [filtration_action_step, h.2.1], by simp [filtration_action_step, h.2.2]⟩
end CenteredFiltrationEstimates
end Shukta.PrimeLocalFiltrationGeometry
end
end
section
@[expose] public section

namespace ShuktaAnalysis




open Real MeasureTheory Filter



end ShuktaAnalysis
namespace ShuktaAnalysis.LaplaceTails

open Real MeasureTheory Filter Topology










end ShuktaAnalysis.LaplaceTails
namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology LaplaceTails







open Real MeasureTheory Filter Topology





open Real MeasureTheory Filter

section WeightedPrimeEstimates

variable {Γ} [Fintype Γ]





end WeightedPrimeEstimates

section Frobenius





end Frobenius

section Weighted




end Weighted

open Filter Ideal Topology Asymptotics










end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal UniqueFactorizationMonoid


















end ShuktaAnalysis
namespace ShuktaAnalysis

open Filter Ideal












open Real MeasureTheory Filter Topology Set


















end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging

def finPredSaturating (γ : ℝ) (om : ℕ → ℝ) i := if i = 0 then om 0 + max γ 0 else om (i - 1)

/-- Takes a clipped average with the preceding profile value, using the boundary increment at index zero. -/
def backwardAverageProfile (γ e : ℝ) (om : ℕ → ℝ) i := max ((finPredSaturating γ om i + om i) / 2 - e) 0

/-- Takes the positive part of the mean of each profile value and its successor after subtracting the error. -/
def forwardAverageProfile (e : ℝ) (om : ℕ → ℝ) i := max ((om i + om (i + 1)) / 2 - e) 0

def thetaSeries (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i ↦ (backwardAverageProfile γ e om i + forwardAverageProfile e om i) / 2

def geometricIteration (γ e : ℝ) N := (thetaSeries γ e)^[N] 0

end ShuktaAnalysis.AdjacentProfileAveraging
namespace ShuktaAnalysis






namespace TripleWindowEstimates







open Real


end TripleWindowEstimates
end ShuktaAnalysis
namespace ShuktaAnalysis.ShiftedProfileRecurrence

variable (e al longScaleRatio : ℝ) (ω : ℕ → ℝ) (n : ℕ)

/-- Shifts one half by the prescribed error. -/
def halfPlusError := 1 / 2 + e

def restrictedIdentityWeight := 2 * al - 1 - 2 * longScaleRatio

/-- Caps one minus the capped ratio plus the positive scale ratio at one half. -/
def initialShiftCap := min (1 / 2) (1 - al + longScaleRatio)

def T : ℕ → ℝ
  | 0 => min (initialShiftCap al longScaleRatio) (ω 0 + 1 - halfPlusError e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - halfPlusError e)) (T i + ω i + ω (i + 1) - 2 * e))

def localScaleFactor i := if al - longScaleRatio < T e al longScaleRatio ω i then T e al longScaleRatio ω i else min (T e al longScaleRatio ω i) longScaleRatio

def matrixDefectLogSum i := T e al longScaleRatio ω i - localScaleFactor e al longScaleRatio ω i

def q i := localScaleFactor e al longScaleRatio ω i + ∑ l ∈ Finset.Ioo i n, (T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l)

def p i := q e al longScaleRatio ω n i + matrixDefectLogSum e al longScaleRatio ω i

def a' i := ω i + 1 + q e al longScaleRatio ω n i

def c' i := ω i + p e al longScaleRatio ω n i

def slopeMoment i := (a' e al longScaleRatio ω n (i + 1) + c' e al longScaleRatio ω n i) / 2

/-- Keeps the initial upper profile value and clips subsequent values at the preceding interlacing midpoint. -/
def upperInterlacedProfile : ℕ → ℝ
  | 0 => a' e al longScaleRatio ω n 0
  | i + 1 => min (a' e al longScaleRatio ω n (i + 1)) (slopeMoment e al longScaleRatio ω n i)

/-- Takes the maximum of the lower profile and its interlacing midpoint at each index. -/
def lowerInterlacedProfile i := max (c' e al longScaleRatio ω n i) (slopeMoment e al longScaleRatio ω n i)

/-- Evaluates the backward clipped average with the increment from the two scale ratios. -/
def backwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.backwardAverageProfile (restrictedIdentityWeight al longScaleRatio) e ω i

/-- Evaluates the forward clipped average at the given index. -/
def forwardShiftAverage (i : ℕ) := AdjacentProfileAveraging.forwardAverageProfile e ω i

/-- Adds the upper shift, backward clipped average, and selected local scale factor. -/
def upperShiftEnvelope (i : ℕ) := p e al longScaleRatio ω n i + backwardShiftAverage e al longScaleRatio ω i + localScaleFactor e al longScaleRatio ω i

/-- Adds the lower shift and forward clipped average and subtracts the selected local scale factor. -/
def lowerShiftEnvelope (i : ℕ) := q e al longScaleRatio ω n i + forwardShiftAverage e ω i - localScaleFactor e al longScaleRatio ω i

def d i := upperShiftEnvelope e al longScaleRatio ω n i - lowerShiftEnvelope e al longScaleRatio ω n i

structure IsAdmissible (i₀ : ℕ) : Prop where
  entropy_drop_pos : 0 < e
  error_le_scale_bound : e ≤ 1 / 4
  capped_ratio_nonneg : 0 ≤ al
  capped_ratio_le_one : al ≤ 1
  scale_ratio_pos : 0 < longScaleRatio
  weight_profile_nonneg : ∀ i, 0 ≤ ω i
  weight_profile_antitone : Antitone ω
  weight_profile_zero_tail : ∀ i, i₀ ≤ i → ω i = 0
  profile_le_succ_add_increment : ∀ i, ω i ≤ ω (i + 1) + max (restrictedIdentityWeight al longScaleRatio) 0
  depth_ge_cutoff_add_error_margin : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n

variable {e al longScaleRatio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ}

section
open AdjacentProfileAveraging

theorem sq_max_zero_eq_mul (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  grind

theorem cutoff_add_three_le_depth (h : IsAdmissible e al longScaleRatio ω n i₀) : i₀ + 3 ≤ n := by
  exact_mod_cast (by linarith [h.depth_ge_cutoff_add_error_margin, one_div_pos.2 (mul_pos two_pos h.entropy_drop_pos)] : (i₀ : ℝ) + 3 ≤ n)


theorem shift_budget_nonneg (h : IsAdmissible e al longScaleRatio ω n i₀) i : 0 ≤ T e al longScaleRatio ω i := by
  cases i with
  | zero => exact le_min (le_min one_half_pos.le (by linarith [h.capped_ratio_le_one, h.scale_ratio_pos])) (by unfold halfPlusError
                                                                                                               linarith [h.weight_profile_nonneg 0, h.error_le_scale_bound])
  | succ i => exact le_max_left _ _

theorem shift_budget_succ_le (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω (i + 1) ≤ T e al longScaleRatio ω i :=
  max_le (shift_budget_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem shift_budget_le_initial_cap (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ initialShiftCap al longScaleRatio :=
  (antitone_nat_of_succ_le (shift_budget_succ_le h) i.zero_le).trans (min_le_left _ _)

/-- The shift budget is decreasing and vanishes at and beyond one less than the depth. -/
theorem shift_budget_antitone_and_zero_tail (h : IsAdmissible e al longScaleRatio ω n i₀) :
    Antitone (T e al longScaleRatio ω) ∧ ∀ i, n - 1 ≤ i → T e al longScaleRatio ω i = 0 := by
  refine ⟨antitone_nat_of_succ_le (shift_budget_succ_le h), fun i hi ↦ ?_⟩
  have he := h.entropy_drop_pos
  have hT : ∀ k, T e al longScaleRatio ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
    intro k
    induction k with
    | zero => exact (shift_budget_le_initial_cap h _).trans ((min_le_left _ _).trans (by simp))
    | succ k ih =>
      have := h.weight_profile_zero_tail (i₀ + k) (by omega)
      have := h.weight_profile_zero_tail (i₀ + k + 1) (by omega)
      grind [T]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i₀ ≤ i by have := cutoff_add_three_le_depth h
                                                             omega)
  have : (n : ℝ) ≤ i₀ + k + 1 := by norm_cast
                                    omega
  have := (div_le_iff₀ (mul_pos two_pos he)).1 (by linarith [h.depth_ge_cutoff_add_error_margin] : 1 / (2 * e) ≤ k)
  exact le_antisymm ((hT k).trans (max_le le_rfl (by linarith))) (shift_budget_nonneg h _)

theorem local_scale_factor_nonneg (h : IsAdmissible e al longScaleRatio ω n i₀) i : 0 ≤ localScaleFactor e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem local_scale_factor_le_shift_budget i : localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor
  aesop

theorem lower_shift_eq_factor_add_succ (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    q e al longScaleRatio ω n i = localScaleFactor e al longScaleRatio ω i + T e al longScaleRatio ω (i + 1) + q e al longScaleRatio ω n (i + 1) := by
  simp [q, ← Finset.Ico_add_one_left_eq_Ioo]
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    ring
  · have := (shift_budget_antitone_and_zero_tail h).2 (i + 1) (by omega)
    have := local_scale_factor_nonneg h (i + 1)
    have := @local_scale_factor_le_shift_budget e al longScaleRatio ω (i + 1)
    rw [Finset.Ico_eq_empty_of_le hi, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    linarith

/-- The boundary-adjusted predecessor is above the following weight and differs from the current weight by at most the positive increment. -/
theorem predecessor_weight_bounds (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    ω (i + 1) ≤ finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i ∧
      finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 := by
  unfold finPredSaturating
  split_ifs with hi
  · subst hi
    constructor <;> linarith [h.weight_profile_antitone (0 + 1).zero_le, le_max_right (restrictedIdentityWeight al longScaleRatio) 0]
  · have := h.profile_le_succ_add_increment (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact ⟨h.weight_profile_antitone (by omega), by linarith⟩

theorem matrix_defect_le_complement (h : IsAdmissible e al longScaleRatio ω n i₀) i : matrixDefectLogSum e al longScaleRatio ω i ≤ 1 - al := by
  have := (shift_budget_le_initial_cap h i).trans (min_le_right _ _)
  have := h.capped_ratio_le_one
  unfold matrixDefectLogSum localScaleFactor
  grind

theorem forward_shift_average_interlaces (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    forwardShiftAverage e ω i ≤ backwardShiftAverage e al longScaleRatio ω i ∧ backwardShiftAverage e al longScaleRatio ω (i + 1) ≤ forwardShiftAverage e ω i :=
  ⟨max_le_max (by linarith [(predecessor_weight_bounds h i).1]) le_rfl, le_rfl⟩

theorem shift_average_gap_le_increment (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i ≤ max (restrictedIdentityWeight al longScaleRatio) 0 ∧ max (restrictedIdentityWeight al longScaleRatio) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold restrictedIdentityWeight
                         linarith [h.capped_ratio_le_one, h.scale_ratio_pos]) zero_le_one⟩
  have := (predecessor_weight_bounds h i).2
  have := h.profile_le_succ_add_increment i
  exact (max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) (by simp))

/-- The lower and upper shifts are ordered between zero and the depth and interlace at successive indices. -/
theorem shift_bounds_interlace (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    0 ≤ q e al longScaleRatio ω n i ∧ q e al longScaleRatio ω n i ≤ p e al longScaleRatio ω n i ∧ p e al longScaleRatio ω n i ≤ n ∧
      p e al longScaleRatio ω n (i + 1) ≤ q e al longScaleRatio ω n i := by
  have hL := local_scale_factor_nonneg h
  have hLT := @local_scale_factor_le_shift_budget e al longScaleRatio ω
  have hT l := (shift_budget_le_initial_cap h l).trans (min_le_left _ _)
  refine ⟨add_nonneg (hL i) (Finset.sum_nonneg fun m _ ↦ add_nonneg (shift_budget_nonneg h m) (hL m)), by unfold p matrixDefectLogSum
                                                                                                          simp_all, ?_, by rw [lower_shift_eq_factor_add_succ h i]
                                                                                                                           unfold p matrixDefectLogSum
                                                                                                                           grind⟩
  have := (Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l ↦ T e al longScaleRatio ω l + localScaleFactor e al longScaleRatio ω l) 1 fun l _ ↦ by grind).trans_eq (nsmul_one _)
  have : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by have := cutoff_add_three_le_depth h
                                                   norm_cast
                                                   rw [Nat.card_Ioo]
                                                   omega
  unfold p q matrixDefectLogSum
  grind

/-- The sum pairing the clipped averages with the original weights and boundary terms equals the sum of their squares. -/
theorem sum_shift_average_pairings_eq_squares (h : IsAdmissible e al longScaleRatio ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * halfPlusError e) * forwardShiftAverage e ω i +
        (ω i + al - longScaleRatio - halfPlusError e) * (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i)) =
      ∑ i ∈ Finset.range n, (backwardShiftAverage e al longScaleRatio ω i ^ 2 + forwardShiftAverage e ω i ^ 2) := by
  have he := h.entropy_drop_pos
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = backwardShiftAverage e al longScaleRatio ω i * ((finPredSaturating (restrictedIdentityWeight al longScaleRatio) ω i - ω i - restrictedIdentityWeight al longScaleRatio) / 2) := by aesop
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans g n - g 0
  · rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hg, backwardShiftAverage, forwardShiftAverage, backwardAverageProfile, forwardAverageProfile, sq_max_zero_eq_mul, finPredSaturating, halfPlusError, restrictedIdentityWeight]
    ring
  have hn := cutoff_add_three_le_depth h
  have : backwardShiftAverage e al longScaleRatio ω n = 0 := max_eq_right (by simp [finPredSaturating, show n ≠ 0 by omega, h.weight_profile_zero_tail n (by omega), h.weight_profile_zero_tail (n - 1) (by omega)]
                                                                              linarith)
  rw [hg, hg, this, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero]
  rcases le_or_gt 0 (restrictedIdentityWeight al longScaleRatio) with hr | hr
  · simp [finPredSaturating, max_eq_left hr]
  have := (monotone_nat_of_le_succ (fun j ↦ by linarith [h.profile_le_succ_add_increment j, max_eq_right hr.le]) i₀.zero_le).trans_eq (h.weight_profile_zero_tail i₀ le_rfl)
  exact .inl (max_eq_right (by simp [finPredSaturating, max_eq_right hr.le]
                               linarith))

end
namespace InterlacingIdentities

theorem scale_le_size_bound (h : IsAdmissible e al longScaleRatio ω n i₀) i : T e al longScaleRatio ω i ≤ (1 - max (restrictedIdentityWeight al longScaleRatio) 0) / 2 :=
  ((shift_budget_antitone_and_zero_tail h).1 i.zero_le).trans <| (min_le_left _ _).trans <| by
    simp [initialShiftCap, restrictedIdentityWeight, max_def]
    bound

theorem shift_budget_succ (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    T e al longScaleRatio ω (i + 1) = max 0 (min (T e al longScaleRatio ω i) (T e al longScaleRatio ω i + ω i + ω (i + 1) - 2 * e)) := by
  have := scale_le_size_bound h i
  have := h.profile_le_succ_add_increment i
  simp only [T, halfPlusError]
  grind

theorem local_scale_factor_mem_Icc (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    0 ≤ localScaleFactor e al longScaleRatio ω i ∧ localScaleFactor e al longScaleRatio ω i ≤ T e al longScaleRatio ω i := by
  unfold localScaleFactor
  split_ifs <;> simp [shift_budget_nonneg h i, h.scale_ratio_pos.le]

theorem lower_shift_zero_of_budget_zero (h : IsAdmissible e al longScaleRatio ω n i₀) {j} (hj : T e al longScaleRatio ω j = 0) : q e al longScaleRatio ω n j = 0 := by
  have hz := fun l (hl : j ≤ l) ↦ ((shift_budget_antitone_and_zero_tail h).1 hl).trans hj.le
  refine le_antisymm (add_nonpos ((local_scale_factor_le_shift_budget j).trans hj.le) (Finset.sum_nonpos fun l hl ↦ ?_)) (shift_bounds_interlace h j).1
  have := hz l (Finset.mem_Ioo.1 hl).1.le
  exact add_nonpos this ((local_scale_factor_le_shift_budget l).trans this)

theorem degree_realization_endpoint_identity (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    slopeMoment e al longScaleRatio ω n i = q e al longScaleRatio ω n (i + 1) + T e al longScaleRatio ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al longScaleRatio ω i - T e al longScaleRatio ω (i + 1)) / 2 := by
  unfold slopeMoment a' c' p matrixDefectLogSum
  rw [lower_shift_eq_factor_add_succ h i]
  ring

theorem lower_interlaced_eq_midpoint (h : IsAdmissible e al longScaleRatio ω n i₀) i : lowerInterlacedProfile e al longScaleRatio ω n i = slopeMoment e al longScaleRatio ω n i ∧ upperInterlacedProfile e al longScaleRatio ω n (i + 1) = slopeMoment e al longScaleRatio ω n i := by
  have := scale_le_size_bound h i
  have := scale_le_size_bound h (i + 1)
  have := h.profile_le_succ_add_increment i
  have := lower_shift_eq_factor_add_succ h i
  simp [lowerInterlacedProfile, upperInterlacedProfile, slopeMoment, a', c', p, matrixDefectLogSum]
  grind

theorem midpoint_sub_half_error_eq_lower (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) :
    max (slopeMoment e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  have := shift_budget_succ h i
  have := shift_budget_nonneg h i
  have := (shift_bounds_interlace h (i + 1)).1
  rw [degree_realization_endpoint_identity h i]
  unfold lowerShiftEnvelope forwardShiftAverage AdjacentProfileAveraging.forwardAverageProfile halfPlusError
  rw [lower_shift_eq_factor_add_succ h i]
  rcases (shift_budget_nonneg h (i + 1)).eq_or_lt with h0 | h0
  on_goal 1 => rw [lower_shift_zero_of_budget_zero h h0.symm]
  all_goals simp only [max_def, min_def] at *
            split_ifs at * <;> linarith

/-- The clipped profile gap equals the sum of the defect and average increment, with the selected scale determined whenever the defect is positive. -/
theorem profile_gap_clipping_identity (h : IsAdmissible e al longScaleRatio ω n i₀) i :
    max (2 * min (d e al longScaleRatio ω n i) al - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
        matrixDefectLogSum e al longScaleRatio ω i + (backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i) ∧
      (0 < matrixDefectLogSum e al longScaleRatio ω i → localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al) := by
  have := scale_le_size_bound h i
  have := (shift_average_gap_le_increment h i).1
  have := h.capped_ratio_le_one
  rcases (sub_nonneg.mpr (forward_shift_average_interlaces h i).1).eq_or_lt with h0 | h0
  on_goal 2 =>
    have : T e al longScaleRatio ω i = 1 - al + longScaleRatio := by
      have hw : restrictedIdentityWeight al longScaleRatio = 2 * al - 1 - 2 * longScaleRatio := rfl
      have hP := (lt_max_iff.1 ((le_max_right _ _).trans_lt (sub_pos.1 h0))).resolve_right (lt_irrefl 0)
      have hg : 0 < restrictedIdentityWeight al longScaleRatio := by
        grind
      have key : ∀ l ≤ i, T e al longScaleRatio ω l = 1 - al + longScaleRatio := by
        intro l hl
        induction l with
        | zero =>
          have : initialShiftCap al longScaleRatio = 1 - al + longScaleRatio := min_eq_right (by linarith)
          simp only [T, this, halfPlusError]
          refine min_eq_left ?_
          rcases i with _ | j
          · simp [AdjacentProfileAveraging.finPredSaturating, max_eq_left hg.le] at hP
            linarith
          · simp [AdjacentProfileAveraging.finPredSaturating] at hP
            linarith [h.weight_profile_antitone j.zero_le, h.weight_profile_antitone (j + 1).zero_le]
        | succ l ih =>
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp [AdjacentProfileAveraging.finPredSaturating] at hP
          rw [shift_budget_succ h l, ih (by omega), min_eq_left (by linarith [h.weight_profile_antitone (show l ≤ j by omega), h.weight_profile_antitone (show l + 1 ≤ j + 1 by omega)]), max_eq_right (by linarith [h.scale_ratio_pos])]
      simp_all
  all_goals simp only [d, upperShiftEnvelope, lowerShiftEnvelope, p, matrixDefectLogSum, localScaleFactor, restrictedIdentityWeight, min_def, max_def] at *
            split_ifs at * <;> exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

end InterlacingIdentities

open InterlacingIdentities

/-- Above one half, the lower interlaced profile lies between the current and following upper profile values. -/
theorem interlaced_profiles_order (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) :
    1 / 2 ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧ 1 / 2 ≤ lowerInterlacedProfile e al longScaleRatio ω n i ∧ lowerInterlacedProfile e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i ∧
      upperInterlacedProfile e al longScaleRatio ω n (i + 1) ≤ lowerInterlacedProfile e al longScaleRatio ω n i := by
  obtain ⟨hL, hU⟩ := lower_interlaced_eq_midpoint h i
  have hm : 1 / 2 ≤ slopeMoment e al longScaleRatio ω n i := by
    rw [degree_realization_endpoint_identity h i]
    linarith [(shift_bounds_interlace h (i + 1)).1, shift_budget_nonneg h (i + 1), shift_budget_succ_le h i, h.weight_profile_nonneg i, h.weight_profile_nonneg (i + 1)]
  have hXY : slopeMoment e al longScaleRatio ω n i ≤ upperInterlacedProfile e al longScaleRatio ω n i := by
    rcases i with _ | j
    · show _ ≤ ω 0 + 1 + q e al longScaleRatio ω n 0
      rw [degree_realization_endpoint_identity h 0, lower_shift_eq_factor_add_succ h 0]
      linarith [(local_scale_factor_mem_Icc h 0).1, shift_budget_nonneg h (0 + 1), scale_le_size_bound h 0, le_max_right (restrictedIdentityWeight al longScaleRatio) 0, h.weight_profile_antitone (Nat.zero_le (0 + 1))]
    · rw [(lower_interlaced_eq_midpoint h j).2, degree_realization_endpoint_identity h j, degree_realization_endpoint_identity h (j + 1), lower_shift_eq_factor_add_succ h (j + 1)]
      linarith [(local_scale_factor_mem_Icc h (j + 1)).1, shift_budget_nonneg h j, shift_budget_nonneg h (j + 1 + 1), h.weight_profile_antitone (show j ≤ j + 1 + 1 by omega)]
  grind

theorem upper_interlaced_at_depth (h : IsAdmissible e al longScaleRatio ω n i₀) : upperInterlacedProfile e al longScaleRatio ω n n = 1 / 2 := by
  have := cutoff_add_three_le_depth h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz := (shift_budget_antitone_and_zero_tail h).2
  have hT := hz (m + 1) (by omega)
  rw [(lower_interlaced_eq_midpoint h m).2, degree_realization_endpoint_identity h m, hz m (by omega), hT, lower_shift_zero_of_budget_zero h hT, h.weight_profile_zero_tail m (by omega),
    h.weight_profile_zero_tail (m + 1) (by omega)]
  norm_num

/-- Subtracting the shifted half and taking the positive part recovers the upper and lower shift envelopes. -/
theorem interlaced_sub_error_eq_envelopes (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) :
    max (upperInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = upperShiftEnvelope e al longScaleRatio ω n i ∧ max (lowerInterlacedProfile e al longScaleRatio ω n i - halfPlusError e) 0 = lowerShiftEnvelope e al longScaleRatio ω n i := by
  refine ⟨?_, by rw [(lower_interlaced_eq_midpoint h i).1]
                 exact midpoint_sub_half_error_eq_lower h i⟩
  rcases i with _ | j
  · have := (shift_bounds_interlace h 0).1
    have := h.weight_profile_nonneg 0
    have := h.error_le_scale_bound
    simp only [upperInterlacedProfile, upperShiftEnvelope, p, matrixDefectLogSum, backwardShiftAverage, AdjacentProfileAveraging.backwardAverageProfile, AdjacentProfileAveraging.finPredSaturating, a', halfPlusError, T, initialShiftCap, restrictedIdentityWeight, min_def]
    grind
  · rw [(lower_interlaced_eq_midpoint h j).2, midpoint_sub_half_error_eq_lower h j]
    unfold upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum backwardShiftAverage forwardShiftAverage AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.forwardAverageProfile AdjacentProfileAveraging.finPredSaturating
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel, lower_shift_eq_factor_add_succ h j]
    ring

theorem shift_envelope_gap_mem_unit_interval (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al longScaleRatio ω n i ∧ d e al longScaleRatio ω n i ≤ 1 := by
  obtain ⟨h0, h1⟩ := local_scale_factor_mem_Icc h i
  unfold d upperShiftEnvelope lowerShiftEnvelope p matrixDefectLogSum
  constructor <;> linarith [scale_le_size_bound h i, (forward_shift_average_interlaces h i).1, (shift_average_gap_le_increment h i).1]

/-- Replacing the capped ratio by its nonnegative source leaves the clipped gap formula unchanged. -/
theorem clipped_gap_eq_of_capped_ratio (h : IsAdmissible e al longScaleRatio ω n i₀) i (hi : i < n) {r} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al longScaleRatio ω n i) r - d e al longScaleRatio ω n i - 2 * longScaleRatio) 0 =
      matrixDefectLogSum e al longScaleRatio ω i + backwardShiftAverage e al longScaleRatio ω i - forwardShiftAverage e ω i := by
  have := (shift_envelope_gap_mem_unit_interval h i hi).2
  have := (profile_gap_clipping_identity h i).1
  grind

theorem local_factor_eq_ratio_of_defect_pos (h : IsAdmissible e al longScaleRatio ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < matrixDefectLogSum e al longScaleRatio ω i) :
    localScaleFactor e al longScaleRatio ω i = longScaleRatio ∧ d e al longScaleRatio ω n i ≤ al :=
  (profile_gap_clipping_identity h i).2 ht

end ShuktaAnalysis.ShiftedProfileRecurrence
open scoped BigOperators
namespace ShuktaAnalysis.NodeProfiles


end ShuktaAnalysis.NodeProfiles
end
namespace ShuktaAnalysis









end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.AdjacentProfileAveraging
namespace SupportShiftBounds

theorem theta_iterate_zero (γ e : ℝ) : geometricIteration γ e 0 = 0 := rfl

theorem theta_iterate_succ (γ e : ℝ) N : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _



end SupportShiftBounds
open SupportShiftBounds

theorem theta_iterate_nonneg (γ e : ℝ) N i : 0 ≤ geometricIteration γ e N i := by
  cases N
  · aesop
  · rw [theta_iterate_succ]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    positivity

theorem theta_iterate_antitone {γ e : ℝ} (he : 0 ≤ e) N : Antitone (geometricIteration γ e N) := by
  induction N with
  | zero => exact antitone_const
  | succ N ih =>
    rw [theta_iterate_succ]
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hp : finPredSaturating γ (geometricIteration γ e N) (i + 1) ≤ finPredSaturating γ (geometricIteration γ e N) i := by
      cases i <;> simp [finPredSaturating, ih (Nat.le_succ _)]
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile]
    bound


theorem theta_iterate_eq_zero_of_shift_nonpos {γ e} (hγ : γ ≤ 0) (he : 0 ≤ e) N : geometricIteration γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [theta_iterate_succ, ih]
    funext i
    simp [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, max_eq_right hγ, he]

theorem measurable_theta_iterate {γ : ℝ → ℝ} (hγ : Measurable γ) e N i :
    Measurable fun μ ↦ geometricIteration (γ μ) e N i := by
  induction N generalizing i with
  | zero => exact measurable_const
  | succ N ih =>
    simp [theta_iterate_succ, thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating]
    split_ifs <;> fun_prop

namespace SupportShiftBounds


theorem abs_theta_series_sub_le {γ γ' e e' D : ℝ} {om otherProfile : ℕ → ℝ} (h : ∀ i, |om i - otherProfile i| ≤ D) i :
    |thetaSeries γ e om i - thetaSeries γ' e' otherProfile i| ≤ D + |max γ 0 - max γ' 0| / 4 + |e - e'| := by
  have := abs_le.1 (h 0)
  have := abs_le.1 (h (i - 1))
  have := abs_le.1 (h i)
  have := abs_le.1 (h (i + 1))
  have := abs_le.1 (le_refl |e - e'|)
  have := abs_le.1 (le_refl |max γ 0 - max γ' 0|)
  simp only [thetaSeries, backwardAverageProfile, forwardAverageProfile, finPredSaturating, abs_le,
    max_def (_ - _) (0 : ℝ)]
  constructor <;> split_ifs <;> linarith

theorem theta_iterate_zero_sub_total_error_le (γ γ' e e' : ℝ) (N i : ℕ) :
    |geometricIteration γ e N i - geometricIteration γ' e' N i| ≤ N / 4 * |max γ 0 - max γ' 0| + N * |e - e'| := by
  induction N generalizing i with
  | zero => simp [theta_iterate_zero]
  | succ N ih =>
    rw [theta_iterate_succ, theta_iterate_succ]
    refine (abs_theta_series_sub_le ih i).trans (le_of_eq ?_)
    grind

end SupportShiftBounds


theorem abs_theta_iterate_sub_le_shift {γ γ' e : ℝ} (he : 0 ≤ e) N i :
    |geometricIteration γ e N i - geometricIteration γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  simpa using theta_iterate_zero_sub_total_error_le γ γ' e e N i

theorem theta_iterate_le_count_div_four {γ e} (hγ : γ ≤ 1) (he : 0 ≤ e) N i : geometricIteration γ e N i ≤ N / 4 := by
  have h := abs_theta_iterate_sub_le_shift (γ := γ) (γ' := 0) he N i
  simp [theta_iterate_eq_zero_of_shift_nonpos le_rfl he, sub_zero, max_self, abs_of_nonneg (le_max_right γ 0)] at h
  exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right (by positivity) (max_le hγ zero_le_one)))

namespace SupportShiftBounds












end SupportShiftBounds


namespace QuadraticBarrier






end QuadraticBarrier


end ShuktaAnalysis.AdjacentProfileAveraging
open MeasureTheory
namespace ShuktaAnalysis.coordinateRenaming

















end ShuktaAnalysis.coordinateRenaming
end
noncomputable section
namespace ShuktaAnalysis.coordinateRenaming

end ShuktaAnalysis.coordinateRenaming
end
end
end
@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.LinearDigitRenamings

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def localSubspaceOrderHom (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

/-- Reduces the coefficients of the images of standard basis vectors to obtain an endomorphism over the target ring. -/
def reduceFinsuppEnd (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => localSubspaceOrderHom φ (f (single l 1))

theorem reduce_finsupp_add (a b : ℕ →₀ R) : localSubspaceOrderHom φ (a + b) = localSubspaceOrderHom φ a + localSubspaceOrderHom φ b := by ext; simp [localSubspaceOrderHom]

theorem reduce_finsupp_smul (c : R) (a : ℕ →₀ R) : localSubspaceOrderHom φ (c • a) = φ c • localSubspaceOrderHom φ a := by
  ext; simp [localSubspaceOrderHom]

theorem reduce_finsupp_single (l : ℕ) (c : R) : localSubspaceOrderHom φ (single l c) = single l (φ c) := by
  simp [localSubspaceOrderHom]

theorem reduce_end_apply_single_one (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    reduceFinsuppEnd φ f (single l 1) = localSubspaceOrderHom φ (f (single l 1)) := by
  simp [reduceFinsuppEnd]

theorem reduce_end_apply_reduce_vector (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    reduceFinsuppEnd φ f (localSubspaceOrderHom φ a) = localSubspaceOrderHom φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [localSubspaceOrderHom]
  | add x y hx hy => rw [reduce_finsupp_add, map_add, hx, hy, map_add, reduce_finsupp_add]
  | single l c =>
    rw [reduce_finsupp_single, ← smul_single_one, map_smul, reduce_end_apply_single_one, ← smul_single_one _ c, map_smul,
      reduce_finsupp_smul]

theorem reduce_finsupp_end_one : reduceFinsuppEnd φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, reduce_finsupp_single]

theorem reduce_finsupp_end_mul (f f' : Module.End R (ℕ →₀ R)) : reduceFinsuppEnd φ (f * f') = reduceFinsuppEnd φ f * reduceFinsuppEnd φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, reduce_end_apply_reduce_vector]

theorem reduce_finsupp_end_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    reduceFinsuppEnd φ f ∘ₗ reduceFinsuppEnd φ f' = LinearMap.id :=
  (reduce_finsupp_end_mul φ f f').symm.trans (by rw [show f * f' = 1 from h, reduce_finsupp_end_one]; rfl)

/-- Reduces the coefficients of a finitely supported linear automorphism and its inverse along a ring homomorphism. -/
def reduceFinsuppLinearEquiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (reduceFinsuppEnd φ g.toLinearMap) (reduceFinsuppEnd φ g.symm.toLinearMap)
    (reduce_finsupp_end_comp_eq_id φ g.comp_symm) (reduce_finsupp_end_comp_eq_id φ g.symm_comp)


/-- Packages a normalized section of a reduction homomorphism and a nilpotent element dividing every kernel element. -/
structure ReductionLiftData where
  sec : K → R
  section_maps_zero : sec 0 = 0
  section_maps_one : sec 1 = 1
  reduce_section_eq : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : ReductionLiftData φ)

def ReductionLiftData.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.section_maps_zero

theorem ReductionLiftData.reduce_lift_finsupp (a : ℕ →₀ K) : localSubspaceOrderHom φ (T.lift a) = a := by
  ext; simp [localSubspaceOrderHom, ReductionLiftData.lift, T.reduce_section_eq]

theorem ReductionLiftData.lift_finsupp_single_one (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [ReductionLiftData.lift, T.section_maps_one]

theorem ReductionLiftData.lift_finsupp_support_subset (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem ReductionLiftData.exists_smul_of_reduction_eq_zero {a : ℕ →₀ R} (h : localSubspaceOrderHom φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [localSubspaceOrderHom] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem ReductionLiftData.is_unit_of_reduction_eq_one {f : Module.End R (ℕ →₀ R)} (h : reduceFinsuppEnd φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.exists_smul_of_reduction_eq_zero (a := (f - 1) a) <| by
    have e := reduce_end_apply_reduce_vector φ f a; rw [h] at e; ext n; simpa [localSubspaceOrderHom, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  have hnil : IsNilpotent (f - 1) := by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)
  have hcancel : f - 1 + 1 = f := sub_add_cancel f 1
  exact hcancel ▸ IsNilpotent.isUnit_add_one (R := Module.End R (ℕ →₀ R)) hnil

include T in
/-- A reduced automorphism lifts to an automorphism with prescribed lifts of its basis images. -/
theorem ReductionLiftData.exists_linear_equiv_lift_with_basis (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (statusFlagWeight : ∀ l, localSubspaceOrderHom φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), reduceFinsuppLinearEquiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : reduceFinsuppEnd φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, F, statusFlagWeight]
  have hG : reduceFinsuppEnd φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [reduce_end_apply_single_one, G, T.reduce_lift_finsupp]
  have u1 := T.is_unit_of_reduction_eq_one (f := G * F) (by rw [reduce_finsupp_end_mul, hG, hF]; ext; simp)
  have hSecondComponentWitness := T.is_unit_of_reduction_eq_one (f := F * G) (by rw [reduce_finsupp_end_mul, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 hSecondComponentWitness
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) hSecondComponentWitness.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem sum_extend_basis_apply_inl {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

/-- A finite independent family can be realized as the image of selected basis vectors under an automorphism fixing all sufficiently large basis indices. -/
theorem exists_finitary_linear_equiv_of_indep {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  have equivOfIndependent {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (A B : σ → V) (hA : LinearIndependent K A) (hB : LinearIndependent K B) :
      ∃ f : V ≃ₗ[K] V, ∀ l, f (B l) = A l := by
    let ιA := Module.Basis.sumExtendIndex (K := K) (V := V) (v := A) hA
    let ιB := Module.Basis.sumExtendIndex (K := K) (V := V) (v := B) hB
    let firstExtendedBasis : Module.Basis (σ ⊕ ιA) K V :=
      Module.Basis.sumExtend (K := K) (V := V) (v := A) hA
    let secondExtendedBasis : Module.Basis (σ ⊕ ιB) K V :=
      Module.Basis.sumExtend (K := K) (V := V) (v := B) hB
    have : Finite (σ ⊕ ιA) := Module.Finite.finite_basis firstExtendedBasis
    have : Finite (σ ⊕ ιB) := Module.Finite.finite_basis secondExtendedBasis
    have : Finite ιA := Finite.sum_right σ
    have : Finite ιB := Finite.sum_right σ
    have hc : Nat.card ιB = Nat.card ιA := by
      simpa only [Nat.card_sum, Nat.add_left_cancel_iff] using
        Nat.card_congr (secondExtendedBasis.indexEquiv firstExtendedBasis)
    obtain ⟨τ⟩ := Finite.card_eq.1 hc
    let e := (Equiv.refl σ).sumCongr τ
    let f := secondExtendedBasis.equiv firstExtendedBasis e
    refine ⟨f, fun l => ?_⟩
    calc
      f (B l) = f (secondExtendedBasis (Sum.inl l)) :=
        congrArg (fun x : V => f x) (sum_extend_basis_apply_inl hB l).symm
      _ = firstExtendedBasis (Sum.inl l) :=
        Module.Basis.equiv_apply secondExtendedBasis (Sum.inl l) firstExtendedBasis e
      _ = A l := sum_extend_basis_apply_inl hA l
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  obtain ⟨f, hf⟩ := equivOfIndependent (V := W) A B hA hB
  let P := W.prodEquivOfIsCompl U hWU
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e : P.symm (single (i l) 1) = (B l, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    simp only [LinearEquiv.trans_apply] at e ⊢
    rw [e]
    change _ = (A l : ℕ →₀ K)
    simp only [LinearEquiv.prodCongr_apply, Prod.fst, Prod.snd, hf l, LinearEquiv.refl_apply,
      P, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]

end Shukta.DigitFiltrations.LinearDigitRenamings
end
end
section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K]
structure SubspaceSystemAction (G : Type) [Group G] (M : RankedSubspaceSystem.{0} K) extends SubspaceSystem.SubspaceSystemAction G M.toSubspaceSystem where
  subspaceRank : ∀ g ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) ((hom g).app ι S) = RankedSubspaceSystem.subspaceRank S
variable {G G' : Type} [Group G] [Group G'] {M N P : RankedSubspaceSystem.{0} K}
def SubspaceSystemAction.actOnFiltration2 (a : SubspaceSystemAction G M) (g : G) (x : M.F) : M.F := RankedSubspaceSystem.mapFiltration (a.hom g) (a.subspaceRank g Unit) x
def SubspaceSystemAction.comp (a : SubspaceSystemAction G M) (ρ : G' →* G) : SubspaceSystemAction G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  subspaceRank g := a.subspaceRank (ρ g)
@[simp] theorem SubspaceSystemAction.filtration_action_comp (a : SubspaceSystemAction G M) (ρ : G' →* G) (g x) :
    (a.comp ρ).actOnFiltration2 g x = a.actOnFiltration2 (ρ g) x := rfl
/-- A morphism of ranked subspace systems that intertwines the group actions on subspaces. -/
structure EquivariantRankMorphism (a : SubspaceSystemAction G M) (b : SubspaceSystemAction G N) extends RankedSubspaceSystem.RankPreservingSubspaceMorphism M N where
  commutes_with_action : ∀ g ι [Fintype ι] (S : M.Sub ι), gradedTarget ι ((a.hom g).app ι S) = (b.hom g).app ι (gradedTarget ι S)
/-- A rank-preserving homomorphism of subspace systems that intertwines the given group actions. -/
structure EquivariantRankEmbedding (a : SubspaceSystemAction G M) (b : SubspaceSystemAction G N) where
  hom : M.toSubspaceSystem.Hom N.toSubspaceSystem
  subspaceRank : ∀ ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (hom.app ι S) = RankedSubspaceSystem.subspaceRank S
  commutes_with_action : ∀ g ι [Fintype ι] (S : M.Sub ι),
    hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : SubspaceSystemAction G M} {b : SubspaceSystemAction G N} {c : SubspaceSystemAction G P}
def EquivariantRankMorphism.actOnFiltration2 (d : EquivariantRankMorphism a b) (x : M.F) : N.F := d.toRankPreservingSubspaceMorphism.actOnFiltration2 x
def EquivariantRankEmbedding.actOnFiltration2 (i : EquivariantRankEmbedding a b) (x : M.F) : N.F := RankedSubspaceSystem.mapFiltration i.hom (i.subspaceRank Unit) x
def EquivariantRankEmbedding.inducedRankedMorphism (i : EquivariantRankEmbedding a b) : EquivariantRankMorphism a b where
  gradedTarget ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  preserves_subspace_rank := i.subspaceRank
  image_top_eq_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.app_map_eq t A).ge
  le_comap t B := (i.hom.app_pullback_eq t B).le
  image_direct_sum_eq A B := i.hom.subspace_hom_app_direct_sum A B
  commutes_with_action := i.commutes_with_action
@[simp] theorem EquivariantRankEmbedding.induced_morphism_filtration_eq (i : EquivariantRankEmbedding a b) (x) : i.inducedRankedMorphism.actOnFiltration2 x = i.actOnFiltration2 x := rfl
def EquivariantRankMorphism.trans (d : EquivariantRankMorphism a b) (d' : EquivariantRankMorphism b c) : EquivariantRankMorphism a c where
  gradedTarget ι _ := (d'.gradedTarget ι).comp (d.gradedTarget ι)
  preserves_subspace_rank ι _ A := (d'.preserves_subspace_rank ι _).trans (d.preserves_subspace_rank ι A)
  image_top_eq_top ι _ := by simp [d.image_top_eq_top, d'.image_top_eq_top]
  map_le t A := (d'.map_le t _).trans ((d'.gradedTarget _).mono (d.map_le t A))
  le_comap t B := ((d'.gradedTarget _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  image_direct_sum_eq A B := by simp [d.image_direct_sum_eq, d'.image_direct_sum_eq]
  commutes_with_action g ι _ S := by simp [d.commutes_with_action, d'.commutes_with_action]
@[simp] theorem EquivariantRankMorphism.trans_filtration_map_apply (d : EquivariantRankMorphism a b) (d' : EquivariantRankMorphism b c) (x) :
    (d.trans d').actOnFiltration2 x = d'.actOnFiltration2 (d.actOnFiltration2 x) := rfl
def EquivariantRankEmbedding.trans (i : EquivariantRankEmbedding a b) (i' : EquivariantRankEmbedding b c) : EquivariantRankEmbedding a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           app_map_eq t A := by simp [i.hom.app_map_eq, i'.hom.app_map_eq]
           app_pullback_eq t A := by simp [i.hom.app_pullback_eq, i'.hom.app_pullback_eq] }
  subspaceRank ι _ S := (i'.subspaceRank ι _).trans (i.subspaceRank ι S)
  commutes_with_action g ι _ S := by simp [i.commutes_with_action, i'.commutes_with_action]
@[simp] theorem EquivariantRankEmbedding.trans_filtration_map_apply (i : EquivariantRankEmbedding a b) (i' : EquivariantRankEmbedding b c) (x) :
    (i.trans i').actOnFiltration2 x = i'.actOnFiltration2 (i.actOnFiltration2 x) := rfl
def EquivariantRankEmbedding.reductionChain_refl (a : SubspaceSystemAction G M) : EquivariantRankEmbedding a a where
  hom := { app ι _ := BoundedLatticeHom.id _, app_map_eq _ _ := rfl, app_pullback_eq _ _ := rfl }
  subspaceRank _ _ _ := rfl
  commutes_with_action _ _ _ _ := rfl
@[simp] theorem EquivariantRankEmbedding.refl_embedding_filtration_map (x) : (EquivariantRankEmbedding.reductionChain_refl a).actOnFiltration2 x = x := rfl
def EquivariantRankMorphism.transportData (d : EquivariantRankMorphism a b) (ρ : G' →* G) : EquivariantRankMorphism (a.comp ρ) (b.comp ρ) :=
  { d.toRankPreservingSubspaceMorphism with commutes_with_action := fun g => d.commutes_with_action (ρ g) }
def EquivariantRankEmbedding.transportData (i : EquivariantRankEmbedding a b) (ρ : G' →* G) : EquivariantRankEmbedding (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, subspaceRank := i.subspaceRank, commutes_with_action := fun g => i.commutes_with_action (ρ g) }
@[simp] theorem EquivariantRankMorphism.restrict_action_filtration_map_eq (d : EquivariantRankMorphism a b) (ρ : G' →* G) (x) : (d.transportData ρ).actOnFiltration2 x = d.actOnFiltration2 x := rfl
@[simp] theorem EquivariantRankEmbedding.restrict_action_filtration_map_eq (i : EquivariantRankEmbedding a b) (ρ : G' →* G) (x) : (i.transportData ρ).actOnFiltration2 x = i.actOnFiltration2 x := rfl

theorem SubspaceSystemAction.filtration_action_one2 (x : M.F) : a.actOnFiltration2 1 x = x := ValuedFiltration.ext <| funext fun s => a.one Unit (x.step s)
theorem SubspaceSystemAction.filtration_action_mul2 (g h) (x : M.F) : a.actOnFiltration2 (g * h) x = a.actOnFiltration2 g (a.actOnFiltration2 h x) :=
  ValuedFiltration.ext <| funext fun s => a.mul g h Unit (x.step s)
theorem EquivariantRankMorphism.filtration_map_commutes_with_action (d : EquivariantRankMorphism a b) (g x) : d.actOnFiltration2 (a.actOnFiltration2 g x) = b.actOnFiltration2 g (d.actOnFiltration2 x) :=
  ValuedFiltration.ext <| funext fun s => d.commutes_with_action g Unit (x.step s)
theorem EquivariantRankEmbedding.filtration_map_commutes_with_action (i : EquivariantRankEmbedding a b) (g x) : i.actOnFiltration2 (a.actOnFiltration2 g x) = b.actOnFiltration2 g (i.actOnFiltration2 x) :=
  ValuedFiltration.ext <| funext fun s => i.commutes_with_action g Unit (x.step s)
theorem ambient_rank_eq_of_rank_morphism (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) : N.totalValuation = M.totalValuation := d.totalValuation
section FiltrationTransport
variable (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) (h : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
theorem isometry_rank_hom_filtration_map : Isometry (RankedSubspaceSystem.mapFiltration φ h) := RankedSubspaceSystem.isometry_map_filtration φ h
theorem isometric_hom_map_innerProd_eq (x y) : conePairing (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) = conePairing x y := RankedSubspaceSystem.map_filtration_pairing φ h x y
theorem rank_hom_filtration_norm (x) : radialNorm (RankedSubspaceSystem.mapFiltration φ h x) = radialNorm x := by
  simpa [radialNorm, RankedSubspaceSystem.map_filtration_zero] using (isometry_rank_hom_filtration_map φ h).dist_eq x 0
theorem map_filtration_convolution (x y) : RankedSubspaceSystem.mapFiltration φ h (x ⊞₂ y) = RankedSubspaceSystem.mapFiltration φ h x ⊞₂ RankedSubspaceSystem.mapFiltration φ h y :=
  RankedSubspaceSystem.map_filtration_convolution φ h x y
theorem map_filtration_smul (t : ℝ≥0) (x) : RankedSubspaceSystem.mapFiltration φ h (t • x) = t • RankedSubspaceSystem.mapFiltration φ h x :=
  RankedSubspaceSystem.map_filtration_smul φ h t x
theorem map_filtration_zero : RankedSubspaceSystem.mapFiltration φ h 0 = 0 := RankedSubspaceSystem.map_filtration_zero φ h
theorem isometric_hom_map_mean_eq (x) : (RankedSubspaceSystem.mapFiltration φ h x).slopeMoment = x.slopeMoment := ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ x
theorem rank_hom_map_const_filtration (S) : RankedSubspaceSystem.mapFiltration φ h (ValuedFiltration.unitStep S) = ValuedFiltration.unitStep (φ.app Unit S) := ValuedFiltration.map_valuation_preserving_unit_step _ _ _ S
theorem map_filtration_truncate (A x) : RankedSubspaceSystem.mapFiltration φ h (ValuedFiltration.truncateRange A x) = ValuedFiltration.truncateRange A (RankedSubspaceSystem.mapFiltration φ h x) :=
  RankedSubspaceSystem.map_filtration_truncate φ h A x
theorem opposite_map_filtration {x y} : ValuedFiltration.IsOppositeFiltration (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) ↔ ValuedFiltration.IsOppositeFiltration x y :=
  ⟨fun e => (isometry_rank_hom_filtration_map φ h).injective (by rwa [map_filtration_convolution, map_filtration_zero]), RankedSubspaceSystem.opposite_map_filtration φ h⟩
theorem isometric_hom_preserves_convolution {x y z} :
    ValuedFiltration.IsSplitAlongFiltration (RankedSubspaceSystem.mapFiltration φ h x) (RankedSubspaceSystem.mapFiltration φ h y) (RankedSubspaceSystem.mapFiltration φ h z) ↔ ValuedFiltration.IsSplitAlongFiltration x y z := by
  unfold ValuedFiltration.IsSplitAlongFiltration ValuedFiltration.IsSplitElement
  simp [← rank_hom_map_const_filtration φ h, isometric_hom_map_innerProd_eq]
end FiltrationTransport
section RankMorphism
variable (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N)
theorem pairing_le_rank_morphism_pairing (x y) : conePairing x y ≤ conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) := d.pairing_opposite_add_nonpos x y
theorem rank_morphism_filtration_norm (x) : radialNorm (d.actOnFiltration2 x) = radialNorm x := d.morphism_filtration_norm x
theorem lipschitz_rank_morphism_filtration_map : LipschitzWith 1 d.actOnFiltration2 := d.lipschitz_filtration_morphism
theorem rank_morphism_map_smul (t : ℝ≥0) (x) : d.actOnFiltration2 (t • x) = t • d.actOnFiltration2 x := d.filtration_morphism_smul t x
theorem rank_morphism_filtration_mean (x) : (d.actOnFiltration2 x).slopeMoment = x.slopeMoment := d.morphism_filtration_first_moment x
theorem rank_morphism_filtration_distribution (x) : (d.actOnFiltration2 x).slopeMeasure = x.slopeMeasure := d.morphism_filtration_slope_measure x
/-- A rank comparison map commutes with convolution when the pairing of the images is bounded above by the original pairing. -/
theorem map_box_eq_of_pairing_le {x y} (h : conePairing (d.actOnFiltration2 x) (d.actOnFiltration2 y) ≤ conePairing x y) :
    d.actOnFiltration2 (x ⊞₂ y) = d.actOnFiltration2 x ⊞₂ d.actOnFiltration2 y := d.filtration_action_convolution (h.antisymm (d.pairing_opposite_add_nonpos x y))
theorem is_opposite_of_map_is_opposite {x y} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 y)) : ValuedFiltration.IsOppositeFiltration x y := by
  obtain ⟨hn, hi, -⟩ := opposite_box_norm_pairing_dist h
  exact box_eq_zero_of_eq_norm_pairing_le (by rw [← d.morphism_filtration_norm y, hn, d.morphism_filtration_norm x])
    (by rw [← d.morphism_filtration_norm x, ← hi]
        exact d.pairing_opposite_add_nonpos x y)
/-- A rank comparison map preserves a compatible parallel filtration and its pairings when the images of the two directions remain opposite. -/
theorem map_parallel_and_pairing_eq {x x' z} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x')) (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) :
    ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x') (d.actOnFiltration2 z) ∧ conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 x) = conePairing z x ∧
      conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 x') = conePairing z x' := by
  have := ((is_opposite_of_map_is_opposite d h).is_split_along_iff_pairing_sum_zero z).1 hz
  refine ⟨(h.is_split_along_iff_pairing_sum_zero _).2 ?_, ?_, ?_⟩ <;> linarith [d.pairing_opposite_add_nonpos z x, d.pairing_opposite_add_nonpos z x', h.pairing_opposite_add_nonpos (d.actOnFiltration2 z)]
end RankMorphism
/-- If two opposite filtrations lie in the parallel set of a second opposite pair, then the reverse containment holds for the two directions. -/
theorem mutual_filtration_parallelism {L : Type*} [NormalizedCompleteValuedLattice L] {x x' n n' : ValuedFiltration L} (hx : ValuedFiltration.IsOppositeFiltration x x')
    (hn : ValuedFiltration.IsOppositeFiltration n n') (h : ValuedFiltration.IsSplitAlongFiltration n n' x) (h' : ValuedFiltration.IsSplitAlongFiltration n n' x') :
    ValuedFiltration.IsSplitAlongFiltration x x' n ∧ ValuedFiltration.IsSplitAlongFiltration x x' n' := by
  have e := (hn.is_split_along_iff_pairing_sum_zero x).1 h
  have e' := (hn.is_split_along_iff_pairing_sum_zero x').1 h'
  rw [cone_pairing_comm x n, cone_pairing_comm x n'] at e
  rw [cone_pairing_comm x' n, cone_pairing_comm x' n'] at e'
  exact ⟨(hx.is_split_along_iff_pairing_sum_zero n).2 (by linarith [hx.pairing_opposite_add_nonpos n, hx.pairing_opposite_add_nonpos n']),
    (hx.is_split_along_iff_pairing_sum_zero n').2 (by linarith [hx.pairing_opposite_add_nonpos n, hx.pairing_opposite_add_nonpos n'])⟩

/-- A ranked subspace system of ambient rank one together with a rank-preserving group action. -/
structure EquivariantRankedObject (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : RankedSubspaceSystem.{0} K
  a : SubspaceSystemAction G M
  one : M.totalValuation = 1
@[reducible] def EquivariantRankedObject.transportData (O : EquivariantRankedObject K G) (ρ : G' →* G) : EquivariantRankedObject K G' := ⟨O.M, O.a.comp ρ, O.one⟩
/-- Packages an equivariant rank morphism between two normalized equivariant ranked objects. -/
structure EquivariantRankArrow (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : EquivariantRankedObject K G
  tgt : EquivariantRankedObject K G
  d : EquivariantRankMorphism src.a tgt.a
@[reducible] def EquivariantRankArrow.transportData (S : EquivariantRankArrow K G) (ρ : G' →* G) : EquivariantRankArrow K G' :=
  ⟨S.src.transportData ρ, S.tgt.transportData ρ, S.d.transportData ρ⟩
/-- Uses the identity equivariant embedding to make an arrow from a ranked object to itself. -/
@[reducible] def EquivariantRankedObject.identityRankArrow (O : EquivariantRankedObject K G) : EquivariantRankArrow K G := ⟨O, O, (EquivariantRankEmbedding.reductionChain_refl O.a).inducedRankedMorphism⟩
structure Ext (S T : EquivariantRankArrow K G) where
  i : EquivariantRankEmbedding S.src.a T.src.a
  i' : EquivariantRankEmbedding S.tgt.a T.tgt.a
  comm : ∀ x, T.d.actOnFiltration2 (i.actOnFiltration2 x) = i'.actOnFiltration2 (S.d.actOnFiltration2 x)
def Ext.reductionChain_refl (S : EquivariantRankArrow K G) : Ext S S := ⟨EquivariantRankEmbedding.reductionChain_refl _, EquivariantRankEmbedding.reductionChain_refl _, fun _ => rfl⟩
def Ext.trans {S T U : EquivariantRankArrow K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.transportData {S T : EquivariantRankArrow K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.transportData ρ) (T.transportData ρ) :=
  ⟨E.i.transportData ρ, E.i'.transportData ρ, E.comm⟩
def IsCentralComplementPair (a : SubspaceSystemAction G M) : Prop :=
  ∀ u : M.F, (∀ g, a.actOnFiltration2 g u = u) → ∃ (N : RankedSubspaceSystem.{0} K) (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := N) (φ.app ι A) = RankedSubspaceSystem.subspaceRank A) (u' : N.F),
    ValuedFiltration.IsOppositeFiltration (RankedSubspaceSystem.mapFiltration φ (h Unit) u) u' ∧
      ∀ x, ValuedFiltration.IsSplitAlongFiltration (RankedSubspaceSystem.mapFiltration φ (h Unit) u) u' (RankedSubspaceSystem.mapFiltration φ (h Unit) x)

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

section Cone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MetricSpace Y] [MetricCone Y]
  [CompleteCAT0Space Y]
/-- Every transposition of sequence indices is realized by a homogeneous isometry of the ambient cone. -/
def IsSwapInvariantSequence (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
/-- Takes the limit of the sequence of canonical averages. -/
def sequenceCenter (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (inductiveMean x)
/-- Iterates binary convolution over an initial segment of a sequence, starting at zero. -/
def partialConvolution (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partialConvolution x n ⊞₂ x n
theorem partial_convolution_eq_finite_box (x : ℕ → X) (n : ℕ) : partialConvolution x n = iteratedBoxSum x n := by
  induction n <;> simp_all [partialConvolution, iteratedBoxSum]
theorem sum_pairing_le_partial_convolution (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, conePairing (x i) ξ ≤ conePairing (partialConvolution x n) ξ := by
  simpa [cone_pairing_comm, partial_convolution_eq_finite_box] using sum_pairing_le_iterated_box_pairing ξ x n
variable {x : ℕ → X}

/-- A point is equidistant from the sequence and satisfies the squared-distance inequality for every eventual enclosing ball. -/
private structure IsSequenceVarianceCenter (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

theorem IsSwapInvariantSequence.realization_norm_eq (h : IsSwapInvariantSequence x) (i : ℕ) : radialNorm (x i) = radialNorm (x 0) := by
  rcases h 0 i with ⟨f, hf, hs, hx⟩
  have := hs 0 0
  grind [radialNorm, Isometry.dist_eq, zero_smul_cone_point]

/-- The squared distance from the sequence average to its center is bounded by the common squared radius divided by the sample size. -/
private theorem IsSequenceVarianceCenter.dist_sq_average_center_le {p : X} (hp : IsSequenceVarianceCenter x p) (h : IsSwapInvariantSequence x) (n : ℕ) :
    dist (inductiveMean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine dist_sq_inductive_mean_le_div_count n (fun i _ ↦ by rw [dist_comm, hp.dist_eq]) fun i _ ↦ ?_
  rw [hp.dist_eq]
  refine hp.var _ _ $ (eventually_gt_atTop (i + 1)).mono fun j hj ↦ ?_
  rcases h j (i + 1) with ⟨f, hf, _, hx⟩
  rw [← hf.dist_eq, isometry_map_inductive_mean hf,
    inductive_mean_congr_prefix (y := x) i fun k hk ↦ by grind]
  grind
private theorem IsSwapInvariantSequence.sequence_center_has_variance_bound (h : IsSwapInvariantSequence x) : IsSequenceVarianceCenter x (sequenceCenter x) := by
  -- Finite swaps preserve the ultralimit of distances. Its square has a unique minimizer.
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let d y := realUltralimit u (dist y ∘ x)
  have t y := tendsto_real_ultralimit_of_bounded u (f := dist y ∘ x) (C := dist y 0 + radialNorm (x 0)) $
    .of_forall fun i ↦ by dsimp
                          rw [abs_of_nonneg dist_nonneg, ← h.realization_norm_eq i]
                          exact dist_triangle_right ..
  have l : LipschitzWith 1 d := .of_dist_le_mul fun y z ↦ by
    simpa using le_of_tendsto' ((t y).dist (t z)) fun _ ↦ dist_dist_dist_le_left ..
  have T y := (t y).pow 2
  have s : ConvexProjection.IsUnitStronglyGeodesicConvex (fun y ↦ d y ^ 2) := fun y z a ha ↦
    le_of_tendsto_of_tendsto' (T _) (.sub_const (.add (.const_mul _ (T y)) (.const_mul _ (T z))) _)
      fun i ↦ by simpa [dist_comm (x i)] using dist_sq_geodesic_interpolate_le y z (x i) ha
  rcases s.exists_minimizer_with_gap IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
    (fun _ ↦ isClosed_le (l.continuous.pow 2) continuous_const) (fun _ ↦ sq_nonneg _) with ⟨p, -, hp⟩
  have e i : dist p (x i) = dist p (x 0) := by
    rcases h 0 i with ⟨f, hf, _, hx⟩
    have := tendsto_nhds_unique_of_eventuallyEq (t (f p)) (t p) $ Ultrafilter.of_le _ $
      (eventually_gt_atTop i).mono fun j hj ↦ by grind [Isometry.dist_eq]
    have := hp (f p) trivial
    grind [Isometry.dist_eq, ConvexProjection.eq_of_dist_sq_nonpos]
  have v : IsSequenceVarianceCenter x p := ⟨e, fun y r hr ↦ by
    rw [add_comm, dist_comm y, ← tendsto_nhds_unique ((t p).congr e) tendsto_const_nhds]
    exact (hp y trivial).trans $ le_of_tendsto (T _) $ Ultrafilter.of_le atTop $ hr.mono fun i hi ↦ by bound⟩
  convert v
  apply Tendsto.limUnder_eq
  apply tendsto_iff_dist_tendsto_zero.2
  simpa using (squeeze_zero (fun n ↦ sq_nonneg _) (v.dist_sq_average_center_le h)
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _)).sqrt
theorem IsSwapInvariantSequence.dist_sq_average_center_le (h : IsSwapInvariantSequence x) (n : ℕ) :
    dist (inductiveMean x n) (sequenceCenter x) ^ 2 ≤ dist (x 0) (sequenceCenter x) ^ 2 / (n + 1) := by
  simpa [dist_comm] using h.sequence_center_has_variance_bound.dist_sq_average_center_le h n
theorem IsSwapInvariantSequence.tendsto_defect_sequence (h : IsSwapInvariantSequence x) : Tendsto (inductiveMean x) atTop (𝓝 (sequenceCenter x)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simpa using (squeeze_zero (fun n ↦ sq_nonneg _) h.dist_sq_average_center_le
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _)).sqrt
theorem IsSwapInvariantSequence.sequence_center_fixed_of_tail_fixed (h : IsSwapInvariantSequence x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (sequenceCenter x) = sequenceCenter x :=
  ConvexProjection.eq_of_dist_sq_nonpos $ add_le_iff_nonpos_left.mp $
    h.sequence_center_has_variance_bound.var _ _ $ hx.mono fun i hi ↦ by
      rw [← hi, hf.dist_eq, h.sequence_center_has_variance_bound.dist_eq]
theorem IsSwapInvariantSequence.sequence_center_fixed_of_swap (h : IsSwapInvariantSequence x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (sequenceCenter x) = sequenceCenter x :=
  h.sequence_center_fixed_of_tail_fixed hf $ (eventually_gt_atTop (i + j)).mono fun n hn ↦ by
    grind
theorem IsSwapInvariantSequence.pairing_sequence_center_eq_norm_sq (h : IsSwapInvariantSequence x) (i : ℕ) : conePairing (x i) (sequenceCenter x) = radialNorm (sequenceCenter x) ^ 2 := by
  have v := h.sequence_center_has_variance_bound
  have key (a : ℝ≥0) := v.var (a • sequenceCenter x) (dist (a • sequenceCenter x) (x i)) $ .of_forall fun k ↦ by
    rcases h k i with ⟨f, hf, hs, hx⟩
    have := h.sequence_center_fixed_of_swap hf hx
    grind [Isometry.dist_eq]
  rw [cone_pairing_comm]
  simp [← v.dist_eq i, dist_sq_eq_norm_sq_sub_pairing, cone_pairing_smul_left, cone_pairing_self] at key
  have := key 2
  have := key 0
  norm_num at *
  linarith
theorem IsSwapInvariantSequence.dist_sq_to_sequence_center (h : IsSwapInvariantSequence x) (i : ℕ) :
    dist (x i) (sequenceCenter x) ^ 2 = radialNorm (x 0) ^ 2 - radialNorm (sequenceCenter x) ^ 2 := by
  simp [dist_sq_eq_norm_sq_sub_pairing, h.pairing_sequence_center_eq_norm_sq, h.realization_norm_eq]
  ring
theorem IsSwapInvariantSequence.sequence_center_norm_le (h : IsSwapInvariantSequence x) : radialNorm (sequenceCenter x) ≤ radialNorm (x 0) :=
  le_of_sq_le_sq (by nlinarith [h.dist_sq_to_sequence_center 0]) (radial_norm_nonneg _)
/-- The center of a swap-invariant sequence lies in any closed convex set containing its tail. -/
theorem IsSwapInvariantSequence.sequence_center_mem_of_eventually_mem (h : IsSwapInvariantSequence x) {C : Set X} (hC : IsNonemptyClosedGeodesicConvex C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    sequenceCenter x ∈ C := by
  rcases proj_mem_and_pythagorean_le hC _ with ⟨hp, hq⟩
  have v := h.sequence_center_has_variance_bound
  convert hp
  symm
  refine ConvexProjection.eq_of_dist_sq_nonpos $ add_le_iff_nonpos_left.mp $ v.var _ _ $ hx.mono fun i hi ↦ ?_
  rw [← v.dist_eq i]
  exact le_of_sq_le_sq (by nlinarith [hq _ hi]) dist_nonneg
/-- A nonempty pairing superlevel set is closed and convex. -/
theorem closed_convex_pairing_superlevel {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ conePairing z ξ) : IsNonemptyClosedGeodesicConvex {z | t ≤ conePairing z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_cone_pairing.comp (.prodMk_left _)), fun u hu v hv s hs ↦ ?_, ne⟩
  simp [cone_pairing_comm _ ξ] at *
  nlinarith [geodesic_concave_cone_pairing ξ u v s hs]
/-- An eventual lower bound on the pairing with the sequence also bounds the pairing with its center. -/
theorem IsSwapInvariantSequence.le_pairing_sequence_center (h : IsSwapInvariantSequence x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ conePairing (x i) ξ) :
    t ≤ conePairing (sequenceCenter x) ξ :=
  h.sequence_center_mem_of_eventually_mem (closed_convex_pairing_superlevel ⟨_, ht.exists.choose_spec⟩) ht
/-- An injective subsequence remains swap invariant and has the same center. -/
theorem IsSwapInvariantSequence.sequence_center_comp_embedding (h : IsSwapInvariantSequence x) (ι : ℕ ↪ ℕ) : IsSwapInvariantSequence (x ∘ ι) ∧ sequenceCenter (x ∘ ι) = sequenceCenter x := by
  have h' : IsSwapInvariantSequence (x ∘ ι) := fun i j ↦ (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ ↦
    ⟨hf, hs, fun n ↦ by aesop⟩
  let p := sequenceCenter (x ∘ ι)
  let k := ι 0
  have a := h'.sequence_center_has_variance_bound.var _ _ $ .of_forall fun i ↦
    (h.sequence_center_has_variance_bound.dist_eq (ι i)).le
  have b := h.sequence_center_has_variance_bound.var p (dist p (x k)) $ .of_forall fun j ↦ by
    rcases h j k with ⟨f, hf, _, hx⟩
    have := h'.sequence_center_fixed_of_tail_fixed hf $
      (ι.injective.nat_tendsto_atTop.eventually_gt_atTop (k + j)).mono fun i hi ↦ by grind
    grind [Isometry.dist_eq]
  grind [ConvexProjection.eq_of_dist_sq_nonpos]
/-- A distance-preserving map carries the center to the center of the image sequence. -/
theorem IsSwapInvariantSequence.isometry_sequence_center (h : IsSwapInvariantSequence x) {f : X → Y} (hf : Isometry f) : f (sequenceCenter x) = sequenceCenter (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendsto_defect_sequence).congr $ isometry_map_inductive_mean hf x).limUnder_eq.symm
/-- A uniform lower bound on term pairings is nonpositive when squared norms of partial convolutions grow at most linearly. -/
theorem pairing_lower_bound_nonpos_of_growth {ξ : X} {C t : ℝ} (h : ∀ n, radialNorm (partialConvolution x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ conePairing (x i) ξ) :
    t ≤ 0 := by
  by_contra! hp
  rcases exists_nat_gt (C * radialNorm ξ ^ 2 / t ^ 2) with ⟨n, hn⟩
  have a := (Finset.sum_le_sum fun i _ ↦ ht i).trans $ sum_pairing_le_partial_convolution x n.succ ξ
  have b := h n.succ
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at a b
  nlinarith [mul_self_le_mul_self (by positivity) (a.trans $ le_of_abs_le $ abs_cone_pairing_le_mul_norm ..)]

section FlatLocus
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : FlatLocus n n' y) (hz : FlatLocus n n' z)
include o hy
include hz
private theorem box_smul_parallel_add (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← ((hy.box o ((mem_flat_locus_of_box_eq_zero o).smul a)).flat_locus_smul_directions t).box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero o t) (hz.flat_locus_smul_directions t),
    cone_box_comm _ z, ← FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero o a) (hz.flat_locus_smul_directions a) (hy.flat_locus_smul_directions a),
    cone_box_comm z y, ConeCalculus.box_smul_same_assoc]
end FlatLocus


end Cone
variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}
theorem isNonemptyClosedGeodesicConvex_split {n n' : M.F} (h : ValuedFiltration.IsOppositeFiltration n n') : IsNonemptyClosedGeodesicConvex {z | ValuedFiltration.IsSplitAlongFiltration n n' z} :=
  h.isNonemptyClosedGeodesicConvex_split
theorem closed_convex_pairing_nonneg (u : M.F) : IsNonemptyClosedGeodesicConvex {z | 0 ≤ conePairing z u} :=
  closed_convex_pairing_superlevel ⟨0, by simp⟩
/-- The squared norm of the partial sum of translated image filtrations is bounded by the length times the sequence variance. -/
theorem IsSwapInvariantSequence.translated_filtration_sum_norm_sq_le {H : ℕ → M.F} (h : IsSwapInvariantSequence H) {c : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N} {b' : N.F}
    (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c (sequenceCenter H) b')
    (n : ℕ) : radialNorm (partialConvolution (fun i => c.actOnFiltration2 (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (sequenceCenter H) ^ 2 := by
  let b := sequenceCenter H
  let d := c.actOnFiltration2
  let u i := d (H i) ⊞₂ b'
  have o := hc.opposite_pairs
  have p y := o.is_split_along_iff_flat_locus.1 (hc.pairwise_split y)
  have e y := eq_neg_of_add_eq_zero_right (p y)
  simp [hc.cone_pairing_eq_joint_moment] at e
  have E := (opposite_box_norm_pairing_dist o).1.trans (c.morphism_filtration_norm _)
  induction n with
  | zero => simp [partialConvolution]
  | succ n ih =>
    suffices conePairing (partialConvolution u n) (u n) ≤ 0 by
      simp [partialConvolution, radial_norm_sq_box, E, c.morphism_filtration_norm, e,
        h.pairing_sequence_center_eq_norm_sq, h.realization_norm_eq]
      linarith [h.dist_sq_to_sequence_center 0]
    -- The swaps fixing the first n terms define a convex set K containing the center.
    choose f hf hs hx using fun j ↦ h j n
    let K := {y | ∀ j > n, f j y = y}
    have S (r : ℝ≥0) {y} (hy : y ∈ K) : r • y ∈ K := by aesop
    have hb r := S r fun j _ ↦ h.sequence_center_fixed_of_swap (hf j) (hx j)
    have B {y z} (hy : y ∈ K) (hz : z ∈ K) : y ⊞₂ z ∈ K := fun j hj ↦ by
      rw [map_box_of_smul_and_dist_preserved (hf j).lipschitzWith (hs j) ((hf j).dist_eq ..), hy j hj, hz j hj]
    -- On the translated image of K the pairing is nonpositive. Pass to its closure for sums.
    let A := {w | ∃ y ∈ K, ∃ t : ℝ≥0, w = d y ⊞₂ t • b'}
    refine closure_minimal ?_
      (isClosed_le (continuous_cone_pairing.comp (.prodMk_left (u n))) continuous_const)
      ((fun m hm ↦ ?_ : ∀ m ≤ n, partialConvolution u m ∈ closure A) n le_rfl)
    · rintro _ ⟨y, hy, t, rfl⟩
      -- Project onto K before taking the model limit.
      have lim := ge_of_tendsto' ((hc.dist_eq (H n) y).pow 2) (b := dist (H n) b ^ 2 + dist y b ^ 2) fun r ↦ by
        have F z : dist (r • b ⊞₂ z) ((r + 1) • b) = dist z b := by
          rw [← smul_box_smul_same, one_smul, cone_box_comm, cone_box_comm _ b]
          apply RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add
          rw [cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_self, add_comm]
        rw [← F _, ← F _, dist_comm (_ ⊞₂ y)]
        refine ConvexProjection.IsUnitStronglyGeodesicConvex.add_dist_sq_le_of_minimizer
          (geodesic_convex_of_smul_box_closed (fun r _ ↦ S r) (fun _ a _ ↦ B a))
          (f := fun q ↦ dist _ q ^ 2) (fun a d _ ↦ dist_sq_geodesic_interpolate_le a d _)
          (hb _) ?_ (B (hb _) hy)
        intro q hq
        let w := (r + 1)⁻¹ • q
        have l := h.sequence_center_has_variance_bound.var w (dist w (H n)) $ (eventually_gt_atTop n).mono
          fun j hj ↦ by rw [← (hf j).dist_eq, S _ hq j hj]
                        grind
        rw [← h.sequence_center_has_variance_bound.dist_eq n] at l
        have d := mul_le_mul_of_nonneg_left (le_of_sq_le_sq (le_trans (le_add_of_nonneg_left $ sq_nonneg _) l) dist_nonneg)
          (NNReal.coe_nonneg (r + 1))
        rw [← dist_scale_cone_points _ w, smul_inv_smul₀ (by positivity)] at d
        have a := d.trans $ dist_triangle_left _ _ (r • b ⊞₂ H n)
        rw [← smul_box_smul_same, one_smul] at a
        rw [F]
        apply pow_le_pow_left₀ dist_nonneg
        have k := dist_box_le_sum_dist (r • b) (H n) (r • H n) (H n)
        simp [dist_scale_cone_points, dist_comm (H n)] at k a ⊢
        linarith
      have q := (p (H n)).symm
      simp
      rw [cone_pairing_comm, FlatLocus.pairing_sum_le_pairing_box (o.symm.smul t)
        ((p y).symm.flat_locus_smul_directions _) ((q.box o.symm (mem_flat_locus_of_box_eq_zero o.symm)).flat_locus_smul_directions _),
        cone_pairing_comm _ (d y), q.pairing_sum_le_pairing_box o.symm (p y).symm, cone_pairing_smul_right,
        cone_pairing_comm (_ ⊞₂ _), cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_comm b', E, e, e, h.pairing_sequence_center_eq_norm_sq]
      simp [b, dist_sq_eq_norm_sq_sub_pairing, h.pairing_sequence_center_eq_norm_sq,
        c.morphism_filtration_norm, cone_pairing_comm _ (c.actOnFiltration2 y)] at lim
      linarith
    induction m with
    | zero => exact subset_closure ⟨_, hb 0, 0, by simp [partialConvolution, d, c.filtration_action_zero2]⟩
    | succ m im =>
      rw [partialConvolution, ← isClosed_closure.closure_eq]
      refine map_mem_closure₂ (t := A) continuous_cone_box (im (by omega))
        (subset_closure ⟨H m, fun j hj ↦ by grind, 1, by simp [u]⟩) ?_
      rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
      rw [box_smul_parallel_add o.symm (p y).symm (p z).symm]
      -- Translate both inputs together. The loss in squared distance tends to zero.
      refine mem_closure_of_tendsto
        (f := fun r ↦ d ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
        (b := atTop) (tendsto_iff_dist_tendsto_zero.2 ?_)
        $ .of_forall fun r ↦ ⟨_, B (B hy (hb r)) (B hz (hb r)), _, rfl⟩
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_)
        (by simpa using (tendsto_sub_nhds_zero_iff.2 ((hc.dist_eq y z).pow 2)).sqrt)
      rw [← ConeCalculus.box_smul_same_assoc, ← FlatLocus.box_cancel_opposite_translation
        (o.smul (r + r)) (((p y).box o (p z)).flat_locus_smul_directions _)]
      iterate 2
        refine (dist_box_le_sum_dist ..).trans ?_
        rw [dist_self, add_zero]
      rw [← box_smul_parallel_add o (p y) (p z)]
      apply Real.le_sqrt_of_sq_le
      rw [← FlatLocus.dist_box_le_sum_dist (o.smul r)
        ((p y).flat_locus_smul_directions _) ((p z).flat_locus_smul_directions _),
        ← hc.model_map_convolution_direction, ← hc.model_map_convolution_direction,
        cone_box_comm _ y, cone_box_comm _ z]
      generalize y ⊞₂ r • b = a, z ⊞₂ r • b = w
      have L := c.pairing_opposite_add_nonpos (a ⊞₂ w)
      have k := (add_le_add (L a) (L w)).trans $ pairing_sum_le_pairing_box ..
      simp [d, dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, c.morphism_filtration_norm]
      grind [ConeCalculus.pairing_left_box, cone_box_comm, cone_pairing_comm]
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.LinearFrames

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Extend
variable (inc : W →ₗ[K] V) (pr : V →ₗ[K] W)

/-- Extends an endomorphism along a split inclusion by applying its difference from the identity through the projection and inclusion. -/
def extendSplitEndomorphism (f : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + inc ∘ₗ (f - LinearMap.id) ∘ₗ pr
theorem extend_endomorphism_apply (f : W →ₗ[K] W) (v : V) :
    extendSplitEndomorphism inc pr f v = v + inc (f (pr v) - pr v) := rfl

variable {inc pr}

theorem project_extend_endomorphism (h : ∀ w, pr (inc w) = w) (f : W →ₗ[K] W) (v : V) :
    pr (extendSplitEndomorphism inc pr f v) = f (pr v) := by
  rw [extend_endomorphism_apply, map_add, h, add_sub_cancel]
theorem extend_endomorphism_comp (h : ∀ w, pr (inc w) = w) (f g : W →ₗ[K] W) (v : V) :
    extendSplitEndomorphism inc pr f (extendSplitEndomorphism inc pr g v) = extendSplitEndomorphism inc pr (f ∘ₗ g) v := by
  rw [extend_endomorphism_apply inc pr f, project_extend_endomorphism h, extend_endomorphism_apply, extend_endomorphism_apply,
    LinearMap.comp_apply, add_assoc, ← map_add, sub_add_sub_cancel']
/-- A split inclusion extends linear automorphisms of its source to a group homomorphism into automorphisms of the ambient space. -/
theorem exists_extend_linear_equiv_hom (h : ∀ w, pr (inc w) = w) :
    ∃ ρ : (W ≃ₗ[K] W) →* (V ≃ₗ[K] V), ∀ g v, ρ g v = v + inc (g (pr v) - pr v) := by
  have inv : ∀ g : W ≃ₗ[K] W,
      extendSplitEndomorphism inc pr (g : W →ₗ[K] W) ∘ₗ extendSplitEndomorphism inc pr g.symm.toLinearMap =
        LinearMap.id := fun g => LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, extend_endomorphism_comp h, extend_endomorphism_apply]
    simp
  refine ⟨{ toFun := fun g => .ofLinearMap _ _ (inv g) (by aesop)
            map_one' := ?_, map_mul' := fun g k => ?_ }, fun _ _ => rfl⟩
  · ext v
    simp [extend_endomorphism_apply]
  · ext v
    exact (extend_endomorphism_comp h g k v).symm

end Extend

section Frames
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two mutually annihilating biorthogonal frames can be matched by an automorphism that also matches the dual frames. -/
theorem exists_equiv_of_biorthogonal_frames (v w : ι → V) (φ ψ : ι → Module.Dual K V)
    (hSourceBiorthogonal : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (hTargetBiorthogonal : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (hTargetDualAnnihilatesSource : ∀ i j, ψ i (v j) = 0) :
    ∃ g : V ≃ₗ[K] V, (∀ i, g (v i) = w i) ∧ (∀ i x, φ i (g.symm x) = ψ i x) ∧
      ∀ x, (∀ i, φ i x = 0) → (∀ i, ψ i x = 0) → g x = x := by
  let f : V →ₗ[K] V := LinearMap.id + ∑ i, (φ i - ψ i).smulRight (w i - v i)
  have hf : ∀ x, f x = x + ∑ i, (φ i x - ψ i x) • (w i - v i) := by aesop
  have hφ : ∀ j x, φ j (f x) = ψ j x := by simp_all
  have hψ : ∀ j x, ψ j (f x) = φ j x := by simp_all
  have hinv : Function.Involutive f := fun x => by
    rw [hf (f x)]
    simp [hφ, hψ]
    rw [hf x, add_assoc, ← Finset.sum_add_distrib, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      module
  refine ⟨.ofInvolutive f hinv, fun i => ?_, fun i x => ?_, fun x h0 h1 => ?_⟩
  · simp_all
  · bound
  simp_all
omit [Fintype ι] in
/-- A linearly independent family of vectors admits linear forms with Kronecker-delta evaluations. -/
theorem exists_biorthogonal_linear_forms (v : ι → V) (statusFlagWeight : LinearIndependent K v) :
    ∃ φ : ι → Module.Dual K V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  choose φ hφ using fun i => LinearMap.exists_extend (Finsupp.lapply i ∘ₗ statusFlagWeight.repr)
  refine ⟨φ, fun i j => ?_⟩
  have := congr($(hφ i) ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩)
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, LinearMap.comp_apply, statusFlagWeight.repr_eq_single j _ rfl, Finsupp.lapply_apply,
    Finsupp.single_apply]
  aesop
/-- A linearly independent family of linear forms admits vectors with the prescribed Kronecker-delta evaluations. -/
theorem exists_dual_frame_vectors (φ : ι → Module.Dual K V) (hφ : LinearIndependent K φ) :
    ∃ v : ι → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  have hs : Function.Surjective (LinearMap.pi φ) := by
    by_contra hns
    rw [← LinearMap.range_eq_top, ← Ne, ← lt_top_iff_ne_top] at hns
    obtain ⟨c, hc0, hc⟩ := (LinearMap.range (LinearMap.pi φ)).exists_le_ker_of_lt_top hns
    have hrel : ∑ i, c (Pi.single i 1) • φ i = 0 := LinearMap.ext fun x => by
      have := hc ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← Finset.univ_sum_single (LinearMap.pi φ x), map_sum] at this
      rw [LinearMap.zero_apply, ← this, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
        ← Pi.single_smul', smul_eq_mul, mul_one, LinearMap.pi_apply]
    refine hc0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simpa using Fintype.linearIndependent_iff.1 hφ _ hrel i
  choose v statusFlagWeight using fun j => hs (Pi.single j 1)
  exact ⟨v, fun i j => by simpa [Pi.single_apply] using congr_fun (statusFlagWeight j) i⟩

end Frames

end Shukta.DigitFiltrations.LinearFrames
end
end
end

section
@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace Shukta.DigitFiltrations.LinearFrames

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem projective_rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem projective_rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

/-- Computes the alternating determinant of two vectors in two coordinates. -/
def wedgeDeterminant (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem wedge_rep_eq_zero_iff {s t : OnePoint K} : wedgeDeterminant (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [wedgeDeterminant, sub_eq_zero]

theorem wedge_determinant_smul_left (r : K) (x y : Fin 2 → K) : wedgeDeterminant (r • x) y = r * wedgeDeterminant x y := by
  simp [wedgeDeterminant, Pi.smul_apply]
  ring

theorem wedge_determinant_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    wedgeDeterminant (M *ᵥ x) (M *ᵥ y) = M.det * wedgeDeterminant x y := by
  simp [wedgeDeterminant, det_fin_two]
  ring

private theorem projective_rep_ne_zero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem gl_mulVec_projective_rep_ne_zero (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa using (smul_ne_zero_iff_ne γ).mpr (projective_rep_ne_zero c)

variable [DecidableEq K]

private theorem equivProjectivization_eq_mk_rep (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (projective_rep_ne_zero c) := by
  cases c <;> rfl

private theorem invariant_decomposition_formula γ (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (gl_mulVec_projective_rep_ne_zero γ c) := by
  rw [OnePoint.equivProjectivization_smul, equivProjectivization_eq_mk_rep, Projectivization.smul_mk]
  simp

/-- Acting on a chosen projective representative by an invertible matrix gives a nonzero multiple of the representative of the image point. -/
theorem exists_gl_mulVec_rep_eq_smul (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 ((invariant_decomposition_formula γ c).symm.trans (equivProjectivization_eq_mk_rep (γ • c)))
  refine ⟨r, fun h0 => gl_mulVec_projective_rep_ne_zero γ c ?_, hr.symm⟩
  simp_all

theorem projective_smul_eq_of_rep_eq_smul {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [invariant_decomposition_formula, equivProjectivization_eq_mk_rep, Projectivization.mk_eq_mk_iff']
  simp_all

/-- Every ordered triple of distinct projective points is the image of infinity, zero, and one under an invertible matrix. -/
theorem exists_gl_smul_infty_zero_one {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s
  set y := rep t
  have hw := fun h => h₁ (wedge_rep_eq_zero_iff.1 h)
  set a := wedgeDeterminant (rep u) y / wedgeDeterminant x y
  set b := wedgeDeterminant x (rep u) / wedgeDeterminant x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [wedgeDeterminant] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M (by
    rw [show M.det = a * b * wedgeDeterminant x y by simp [M, wedgeDeterminant]
                                                     ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (wedge_rep_eq_zero_iff.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (wedge_rep_eq_zero_iff.1 h)) hw)) hw), projective_smul_eq_of_rep_eq_smul (r := a) ?_,
    projective_smul_eq_of_rep_eq_smul (r := b) ?_, projective_smul_eq_of_rep_eq_smul (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

/-- An invertible two-by-two matrix can carry any ordered triple of distinct projective points to another such triple. -/
theorem exists_gl_smul_projective_triples {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := exists_gl_smul_infty_zero_one h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := exists_gl_smul_infty_zero_one h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end Shukta.DigitFiltrations.LinearFrames
end
end
end
section
@[expose] public section
open Filter
noncomputable section
namespace Shukta.DigitFiltrations
variable (p : ℕ) [Fact p.Prime]
/-- The vector space of finitely supported sequences over the prime field. -/
abbrev DigitVector := ℕ →₀ ZMod p
/-- The algebraic dual of the vector space of finitely supported sequences over the prime field. -/
abbrev DigitCovector := Module.Dual (ZMod p) (DigitVector p)
def e (n : ℕ) : DigitVector p := Finsupp.single n 1
/-- Evaluates a finitely supported digit vector at one natural-number coordinate. -/
def coordinateCovector (n : ℕ) : DigitCovector p := Finsupp.lapply n
theorem eventually_fixes_basis_mul {g h : DigitVector p ≃ₗ[ZMod p] DigitVector p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := (hg.and hh).mono fun _ ⟨a, b⟩ ↦ (congrArg g b).trans a
theorem eventually_fixes_basis_inv {g : DigitVector p ≃ₗ[ZMod p] DigitVector p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := hg.mono fun _ h ↦ g.symm_apply_eq.2 h.symm
/-- The subgroup of linear automorphisms fixing all sufficiently late standard basis vectors. -/
def finitaryDigitAutomorphisms : Subgroup (DigitVector p ≃ₗ[ZMod p] DigitVector p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fixes_basis_mul p
  one_mem' := Eventually.of_forall fun _ ↦ rfl
  inv_mem' := eventually_fixes_basis_inv p
/-- A covector is nonzero and vanishes on all sufficiently late basis vectors. -/
def IsFiniteNonzeroCovector (φ : DigitCovector p) := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
/-- Acts on a covector by precomposing it with the inverse linear automorphism. -/
abbrev contragredientAction (g : finitaryDigitAutomorphisms p) (φ : DigitCovector p) : DigitCovector p := φ ∘ₗ g.1.symm.toLinearMap
/-- Chooses a digit vector in the first two coordinates to represent a point of the projective line. -/
def projectiveDigitVector : OnePoint (ZMod p) → DigitVector p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
/-- Chooses a covector supported on the first two coordinates that annihilates the vector representing the projective point. -/
def projectiveDigitCovector : OnePoint (ZMod p) → DigitCovector p
  | OnePoint.infty => coordinateCovector p 0
  | (s : ZMod p) => s • coordinateCovector p 0 - coordinateCovector p 1

private theorem finitaryDigitAutomorphisms.digit_basis_ext {g h : finitaryDigitAutomorphisms p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.basisSingleOne.ext H))
private theorem contragredient_eq_iff_apply {g : finitaryDigitAutomorphisms p} {φ ψ : DigitCovector p} : contragredientAction g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v :=
  g.1.dualMap.symm_apply_eq.trans (LinearMap.ext_iff.trans (forall_congr' fun _ ↦ eq_comm))
private theorem contragredient_eq_of_basis_evals {g : finitaryDigitAutomorphisms p} {φ ψ : DigitCovector p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    contragredientAction g φ = ψ := g.1.dualMap.symm_apply_eq.2 (Finsupp.basisSingleOne.ext h).symm
private theorem eventually_digit_coordinates_zero (v : DigitVector p) : ∀ᶠ n in atTop, v n = 0 := Nat.cofinite_eq_atTop ▸ by
  simpa using v.support.eventually_cofinite_notMem
theorem digit_basis_vector_ne_zero (n : ℕ) : e p n ≠ 0 :=
  by simp [e]
@[simp] theorem coordinate_covector_apply_basis (i j : ℕ) : coordinateCovector p i (e p j) = if i = j then 1 else 0 := Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)
theorem coordinate_covector_is_finite (n : ℕ) : IsFiniteNonzeroCovector p (coordinateCovector p n) := ⟨DFunLike.ne_iff.2 ⟨e p n, by simp⟩,
    (eventually_gt_atTop n).mono fun _ h ↦ by aesop⟩
theorem IsFiniteNonzeroCovector.contragredientAction {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) g : IsFiniteNonzeroCovector p (contragredientAction g φ) :=
  ⟨g.1.symm.dualMap.map_ne_zero_iff.2 h.1,
      ((eventually_fixes_basis_inv p g.2).and h.2).mono fun _ ⟨a, b⟩ ↦ (congrArg φ a).trans b⟩
theorem IsFiniteNonzeroCovector.smul {φ} (h : IsFiniteNonzeroCovector p φ) {c : ZMod p} (hc : c ≠ 0) : IsFiniteNonzeroCovector p (c • φ)
    := by simp_all [IsFiniteNonzeroCovector]
/-- Includes two coordinates into the first two digit basis directions in reverse order. -/
private def includeProjectivePlane : (Fin 2 → ZMod p) →ₗ[ZMod p] DigitVector p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
/-- Projects a digit vector to its first two coordinates in reverse order. -/
private def projectProjectivePlane : DigitVector p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordinateCovector p 1, coordinateCovector p 0]
theorem projective_vector_ne_zero (s : OnePoint (ZMod p)) : projectiveDigitVector s ≠ 0 := by
  cases s
  · exact digit_basis_vector_ne_zero 1
  · intro h
    simpa [projectiveDigitVector] using congrArg (coordinateCovector p 0) h
theorem projective_covector_is_finite (s : OnePoint (ZMod p)) : IsFiniteNonzeroCovector p (projectiveDigitCovector s) := by
  cases s
  · exact coordinate_covector_is_finite 0
  · exact ⟨DFunLike.ne_iff.2 ⟨e p 1, by simp [projectiveDigitCovector]⟩,
      (eventually_gt_atTop 1).mono fun n hn ↦ by
        simp (disch := omega) [projectiveDigitCovector, ite_eq_right]⟩
theorem projective_covector_eval_eq_zero_iff {s t : OnePoint (ZMod p)} : projectiveDigitCovector s (projectiveDigitVector t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [projectiveDigitVector, projectiveDigitCovector, sub_eq_zero]
theorem finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in atTop, contragredientAction g (coordinateCovector p n) = coordinateCovector p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  filter_upwards [eventually_all.2 fun m : Fin N ↦ eventually_digit_coordinates_zero (g.1 (e p m)),
    eventually_ge_atTop N] with n hn hNn
  refine contragredient_eq_of_basis_evals fun m ↦ ?_
  rcases lt_or_ge m N with hm | hm
  · rw [coordinate_covector_apply_basis, ite_eq_right (by omega)]
    exact hn ⟨m, hm⟩
  simp_all
open Fin in
/-- A finite biorthogonal frame of vectors and finite covectors is the image of the standard frame under a finitary automorphism. -/
theorem finitaryDigitAutomorphisms.exists_finitary_map_standard_frame {n : ℕ} (v : Fin n → DigitVector p) (φ : Fin n → DigitCovector p)
    (hφ : ∀ i, IsFiniteNonzeroCovector p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : finitaryDigitAutomorphisms p, ∀ i : Fin n, g.1 (e p i) = v i ∧ contragredientAction g (coordinateCovector p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦ (hφ i).2.and (eventually_digit_coordinates_zero (v i)))
  let b a (i : Fin n) := e p (a + i)
  let c a (i : Fin n) := coordinateCovector p (a + i)
  let M := N + n
  obtain ⟨g, hg, hg', hgf⟩ := LinearFrames.exists_equiv_of_biorthogonal_frames
    (b 0) (b M) (c 0) (c M) (by aesop) (by aesop)
    (by simp [b, c]
        omega) (by simp [b, c]
                   omega)
  obtain ⟨k, hk, hk', hkf⟩ := LinearFrames.exists_equiv_of_biorthogonal_frames
    (b M) v (c M) φ (by simp [b, c, val_inj]) h
    (fun i j ↦ (hN _ (by omega) j).2) (fun i j ↦ (hN _ (by omega) i).1)
  refine ⟨⟨k * g, (eventually_ge_atTop (M + n)).mono fun m hm ↦ ?_⟩,
    fun i ↦ ⟨by simpa [b] using (congrArg k (hg i)).trans (hk i),
      LinearMap.ext fun x ↦ by simpa [c] using! (hg' i (k.symm x)).trans (hk' i x)⟩⟩
  have hc (i : Fin n) : c M i (e p m) = 0 := by simp [c]
                                                omega
  rw [LinearEquiv.mul_apply, hgf _ (by simp [c]
                                       omega) hc]
  grind
/-- Linearly independent digit vectors have finite nonzero covectors with Kronecker-delta evaluations. -/
theorem exists_finite_biorthogonal_covectors {n : ℕ} v (statusFlagWeight : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → DigitCovector p, (∀ i, IsFiniteNonzeroCovector p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := LinearFrames.exists_biorthogonal_linear_forms v statusFlagWeight
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j ↦ eventually_digit_coordinates_zero (v j))
  let F := Submodule.subtype _ ∘ₗ Finsupp.restrictDom (ZMod p) (ZMod p) (Set.Iio N)
  have hF j : F (v j) = v j := (Finsupp.filter_eq_self_iff ..).2 fun m hm ↦
    lt_of_not_ge fun h ↦ hm (hN m h j)
  exact ⟨fun i ↦ φ i ∘ₗ F, fun i ↦ ⟨DFunLike.ne_iff.2 ⟨v i, by simp_all⟩,
    (eventually_ge_atTop N).mono fun m hm ↦ by simp [F, e, not_lt.2 hm]⟩, fun i j ↦ by simp_all⟩
/-- A finitary automorphism realizes a projective triple map on vector and covector representatives and fixes the remaining basis coordinates. -/
theorem finitaryDigitAutomorphisms.exists_finitary_projective_triple_map {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : finitaryDigitAutomorphisms p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ contragredientAction g (coordinateCovector p n) = coordinateCovector p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projectiveDigitVector c) = r • projectiveDigitVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ contragredientAction g (projectiveDigitCovector c) = r • projectiveDigitCovector (π c) := open LinearFrames in by
  have hpr x : projectProjectivePlane (includeProjectivePlane (p := p) x) = x := by
    ext i
    fin_cases i <;> simp [projectProjectivePlane, includeProjectivePlane]
  obtain ⟨γ, hs, ht, hu⟩ := exists_gl_smul_projective_triples h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := exists_extend_linear_equiv_hom hpr
  let L := γ.toLin.toLinearEquiv
  have hf n (hn : 2 ≤ n) : ρ L (e p n) = e p n := by
    suffices projectProjectivePlane (e p n) = 0 by simp_all
    ext i
    fin_cases i <;> simp (disch := omega) [projectProjectivePlane, ite_eq_right]
  let g : finitaryDigitAutomorphisms p := ⟨ρ L, eventually_atTop.2 ⟨2, hf⟩⟩
  have hv s : projectiveDigitVector (p := p) s = includeProjectivePlane (rep s) := by
    cases s <;> simp [projectiveDigitVector, includeProjectivePlane]
  have hw s v : projectiveDigitCovector (p := p) s v =
      wedgeDeterminant (rep s) (projectProjectivePlane v) := by
    cases s <;> simp [projectiveDigitCovector, wedgeDeterminant, projectProjectivePlane]
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun _ ↦ rfl, fun n hn ↦ ⟨hf n hn, ?_⟩, fun c ↦ ?_⟩
  · exact contragredient_eq_iff_apply.2 fun v ↦ by
      simp (disch := omega) [g, hρ, includeProjectivePlane, ite_eq_right]
  · obtain ⟨r, hr0, hr⟩ := exists_gl_mulVec_rep_eq_smul γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero γ.det_ne_zero) hr0,
      contragredient_eq_iff_apply.2 fun v ↦ ?_⟩
    · aesop
    · have hd : r * projectiveDigitCovector (γ • c) (g.1 v) = γ.val.det * projectiveDigitCovector c v := by
        simp [hw, g, hρ, hpr, add_sub_cancel]
        erw [← wedge_determinant_mulVec, hr, wedge_determinant_smul_left]
        rfl
      simp [mul_assoc, hd, γ.det_ne_zero]
theorem eventually_domLCongr_fixes_basis (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ finitaryDigitAutomorphisms p := h.mono fun n hn ↦ by simp_all [e]
/-- Realizes an eventually identity permutation of coordinates as a finitary linear automorphism. -/
def finitaryPermutationAction (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : finitaryDigitAutomorphisms p := ⟨_, eventually_domLCongr_fixes_basis σ h⟩
theorem eventually_swap_apply_eq_self (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := (eventually_gt_atTop (max i j)).mono fun _ h ↦
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
/-- Swaps two basis coordinates and fixes every other basis vector. -/
def finitaryBasisSwap (p : ℕ) [Fact p.Prime] (i j : ℕ) : finitaryDigitAutomorphisms p := finitaryPermutationAction (Equiv.swap i j) (eventually_swap_apply_eq_self i j)
@[simp] theorem finitary_permutation_apply_basis (σ h n) : (finitaryPermutationAction (p := p) σ h).1 (e p n) = e p (σ n) := Finsupp.domLCongr_single ..
@[simp] theorem finitary_perm_action_coordinate_covector (σ h n) : contragredientAction (finitaryPermutationAction (p := p) σ h) (coordinateCovector p n) = coordinateCovector p (σ n) := rfl
/-- Reindexes a finitely supported vector along an embedding of its coordinates. -/
def embedDigitVector (ι : ℕ ↪ ℕ) : DigitVector p →ₗ[ZMod p] DigitVector p := Finsupp.lmapDomain _ _ ι
/-- Reindexes a covector along a coordinate embedding by precomposing it with restriction to the embedded coordinates. -/
def embedDigitCovector (ι : ℕ ↪ ℕ) (φ : DigitCovector p) : DigitCovector p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
/-- Embeds each natural-number coordinate into its successor. -/
def succIndexEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem succ_index_embedding_apply (n : ℕ) : succIndexEmbedding n = n + 1 := rfl
/-- Restricts a finitely supported vector to the coordinates selected by an index embedding. -/
private def pullDigitCoordinates (ι : ℕ ↪ ℕ) : DigitVector p →ₗ[ZMod p] DigitVector p := Finsupp.lcomapDomain ι ι.injective
private theorem pull_coords_embed_coords (ι : ℕ ↪ ℕ) (v : DigitVector p) : pullDigitCoordinates ι (embedDigitVector ι v) = v :=
  Finsupp.comapDomain_mapDomain ι ι.injective v
/-- An eventual property along an embedding also holds eventually on all indices if it holds everywhere outside its range. -/
private theorem eventually_of_embedding_and_off_range (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  exact (h.image ι).subset (by grind)
@[simp] theorem embed_digit_vector_basis (ι : ℕ ↪ ℕ) (n) : embedDigitVector ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem embed_coordinate_covector (ι : ℕ ↪ ℕ) (n) : embedDigitCovector ι (coordinateCovector p n) = coordinateCovector p (ι n) := rfl
@[simp] theorem embed_covector_apply_embed_vector (ι : ℕ ↪ ℕ) (φ : DigitCovector p) (v) : embedDigitCovector ι φ (embedDigitVector ι v) = φ v :=
  congrArg φ (pull_coords_embed_coords ι v)
theorem embed_digit_vector_injective (ι : ℕ ↪ ℕ) : Function.Injective (embedDigitVector (p := p) ι) :=
  Finsupp.mapDomain_injective ι.injective
theorem IsFiniteNonzeroCovector.embedDigitCovector {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) ι : IsFiniteNonzeroCovector p (embedDigitCovector ι φ) := ⟨fun h0 ↦ h.1 (LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun h0 (embedDigitVector ι v)),
    eventually_of_embedding_and_off_range ι (h.2.mono fun n hn ↦ by simpa [← embed_digit_vector_basis] using hn)
      fun n hn ↦ by simp [DigitFiltrations.embedDigitCovector, e, hn]⟩
/-- Every index embedding gives an automorphism homomorphism acting by the transported action on its image and fixing the other basis vectors. -/
theorem exists_finitary_reindex_hom (ι : ℕ ↪ ℕ) : ∃ ρ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, ∀ g,
    (∀ v, (ρ g).1 (embedDigitVector ι v) = embedDigitVector ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := LinearFrames.exists_extend_linear_equiv_hom (pull_coords_embed_coords (p := p) ι)
  have hf g n (h : n ∉ Set.range ι) : ρ g (e p n) = e p n := by
    simp [hρ, pullDigitCoordinates, e, h]
  have he g v : ρ g (embedDigitVector ι v) = embedDigitVector ι (g v) := by
    simp [hρ, pull_coords_embed_coords]
  have hm (g : finitaryDigitAutomorphisms p) :=
    eventually_of_embedding_and_off_range ι (Eventually.mono g.2 fun n hn ↦ by
      rw [← embed_digit_vector_basis, he, hn]) (hf g.1)
  exact ⟨(ρ.comp (finitaryDigitAutomorphisms p).subtype).codRestrict _ hm, fun _ ↦ ⟨he _, hf _⟩⟩
/-- Transports finitary automorphisms along an index embedding and extends them by the identity off its image. -/
def reindexFinitaryAutomorphism (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p := (exists_finitary_reindex_hom ι).choose
theorem reindex_finitary_apply_embed (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) (v) : (reindexFinitaryAutomorphism p ι g).1 (embedDigitVector ι v) = embedDigitVector ι (g.1 v) :=
  ((exists_finitary_reindex_hom ι).choose_spec g).1 v
theorem reindex_finitary_fixes_basis_off_range (ι : ℕ ↪ ℕ) g {n} (h : n ∉ Set.range ι) : (reindexFinitaryAutomorphism p ι g).1 (e p n) = e p n
    := ((exists_finitary_reindex_hom ι).choose_spec g).2 n h
theorem embed_covector_action (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) (φ) : contragredientAction (reindexFinitaryAutomorphism p ι g) (embedDigitCovector ι φ) = embedDigitCovector ι (contragredientAction g φ)
    := contragredient_eq_of_basis_evals fun n ↦ by
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · simp [← embed_digit_vector_basis, reindex_finitary_apply_embed]
  · rw [reindex_finitary_fixes_basis_off_range ι g hn]
    simp [embedDigitCovector, e, hn]
theorem reindex_finitary_fixes_covector_off_range (ι : ℕ ↪ ℕ) g {n} (h : n ∉ Set.range ι) :
    contragredientAction (reindexFinitaryAutomorphism p ι g) (coordinateCovector p n) = coordinateCovector p n := contragredient_eq_of_basis_evals fun m ↦ by
  obtain ⟨k, rfl⟩ | hm := em (m ∈ Set.range ι)
  · rw [← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [coordinateCovector, embedDigitVector,
      h, Finsupp.mapDomain_of_notMem_range]
  · rw [reindex_finitary_fixes_basis_off_range ι g hm]
theorem reindex_finitary_swap (ι : ℕ ↪ ℕ) (i j) : reindexFinitaryAutomorphism p ι (finitaryBasisSwap p i j) = finitaryBasisSwap p (ι i) (ι j) := finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ by
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · rw [← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [finitaryBasisSwap, ι.injective.swap_apply]
  · simp [reindex_finitary_fixes_basis_off_range ι _ hn, finitaryBasisSwap]
    grind
/-- Fixing both the first basis vector and its covector makes an automorphism the successor reindexing of a finitary automorphism. -/
theorem exists_reindex_succ_of_fixes_first (g : finitaryDigitAutomorphisms p) (h : g.1 (e p 0) = e p 0) (h' : contragredientAction g (coordinateCovector p 0) = coordinateCovector
    p 0) :
    ∃ g', reindexFinitaryAutomorphism p succIndexEmbedding g' = g := open Finsupp in by
  let i := succIndexEmbedding
  let A := pullDigitCoordinates (p := p) i
  let B := embedDigitVector (p := p) i
  have hE {v} (h : coordinateCovector p 0 v = 0) : B (A v) = v :=
    (mapDomain_comapDomain_nat_add_one v).trans (erase_of_notMem_support (notMem_support_iff.2 h))
  have h0 : 0 ∉ Set.range i := by aesop
  have hz v : coordinateCovector p 0 (B v) = 0 := mapDomain_of_notMem_range _ _ h0
  have he v := hE ((contragredient_eq_iff_apply.1 h' (B v)).trans (hz v))
  have hi v := hE (v := g.1.symm (B v)) ((LinearMap.congr_fun h' _).trans (hz v))
  refine ⟨⟨.ofLinearMap (A ∘ₗ g.1 ∘ₗ B) (A ∘ₗ g.1.symm ∘ₗ B)
    (LinearMap.ext fun v ↦ by simp [hi, A, B, pull_coords_embed_coords])
    (LinearMap.ext fun v ↦ by simp [he, A, B, pull_coords_embed_coords]),
    (i.injective.nat_tendsto_atTop.eventually g.2).mono fun n hn ↦ ?_⟩,
    finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ ?_⟩
  · change A (g.1 (B (e p n))) = _
    simpa only [B, embed_digit_vector_basis, hn] using pull_coords_embed_coords i (e p n)
  · cases n with
    | zero => exact (reindex_finitary_fixes_basis_off_range _ _ h0).trans h.symm
    | succ n =>
      erw [← embed_digit_vector_basis i n, reindex_finitary_apply_embed]
      exact he _
open Equiv in
theorem scalar_extension_compatibility (ι : ℕ ↪ ℕ) : ∃ c : ℕ → finitaryDigitAutomorphisms p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = embedDigitVector ι v) ∧
    (∀ φ, IsFiniteNonzeroCovector p φ → ∀ᶠ n in atTop, contragredientAction (c n) φ = embedDigitCovector ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = reindexFinitaryAutomorphism p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ contragredientAction (c n) (coordinateCovector p (f n)) = coordinateCovector p m := by
  have hp n : ∃ σ : Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
    induction n with
    | zero => exact ⟨1, .of_forall fun _ ↦ rfl, fun i hi ↦ by omega⟩
    | succ n ih =>
      obtain ⟨σ, hs, h⟩ := ih
      refine ⟨swap (σ n) (ι n) * σ, ?_, fun i hi ↦ ?_⟩
      · filter_upwards [hs, eventually_swap_apply_eq_self (σ n) (ι n)] with x h1 h2
        simp_all
      · grind [Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]
  choose σ hf hs using hp
  let c n := finitaryPermutationAction (p := p) (σ n) (hf n)
  have hv v : ∀ᶠ n in atTop, (c n).1 v = embedDigitVector ι v :=
    (v.support.eventually_all.2 fun m _ ↦ (eventually_gt_atTop m).mono (hs · m)).mono
      fun n h ↦ (Finsupp.equivMapDomain_eq_mapDomain (σ n) v).trans (Finsupp.mapDomain_congr h)
  have tail {n N m} (hn : N ≤ n) (hm : N ≤ m) :
      (∃ k ≥ N, ι k = σ n m) ∨ σ n m ∉ Set.range ι := by
    specialize hs n
    grind [apply_eq_iff_eq]
  refine ⟨c, hv, fun φ hφ ↦ ?_, fun g ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    refine (eventually_ge_atTop N).mono fun n hn ↦ contragredient_eq_of_basis_evals fun m ↦ ?_
    simp [c]
    rcases lt_or_ge m N with hm | hm
    · simp [hs n m (hm.trans_le hn), ← embed_digit_vector_basis]
    · rw [hN m hm]
      obtain ⟨k, hk, he⟩ | hk := tail hn hm
      · simp [← he, ← embed_digit_vector_basis, hN k hk]
      · simp [embedDigitCovector, e, hk]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    filter_upwards [eventually_ge_atTop N, eventually_all.2 fun m : Fin N ↦ hv (g.1 (e p m))] with n hn h
    refine mul_inv_eq_iff_eq_mul.2 (finitaryDigitAutomorphisms.digit_basis_ext fun m ↦ ?_)
    simp only [c]
    rcases lt_or_ge m N with hm | hm
    · simpa [hs n m (hm.trans_le hn), ← embed_digit_vector_basis, reindex_finitary_apply_embed] using h ⟨m, hm⟩
    · simp [hN m hm]
      obtain ⟨k, hk, he⟩ | hk := tail hn hm
      · rw [← he, ← embed_digit_vector_basis, reindex_finitary_apply_embed, hN k hk]
      · rw [reindex_finitary_fixes_basis_off_range ι _ hk]
  · exact ⟨_, tendsto_atTop_mono (fun n ↦ le_of_not_gt fun h ↦ hm
      ⟨_, (hs n _ h).symm.trans ((σ n).apply_symm_apply m)⟩) tendsto_id, fun n ↦ by aesop⟩
/-- Forms the linear functional given by the coordinate pairing with a finitely supported vector. -/
def coordinateDualCovector (u : DigitVector p) : DigitCovector p := Finsupp.linearCombination (ZMod p) u

private theorem coordinate_dual_injective : Function.Injective (coordinateDualCovector (p := p)) :=
  fun u w h ↦ Finsupp.ext fun n ↦ by
    simpa [coordinateDualCovector, e] using LinearMap.congr_fun h (e p n)
/-- A covector admits a vector whose coordinate dual equals it whenever the covector is finite and nonzero. -/
theorem exists_coeff_vector_of_finite_covector (φ : DigitCovector p) : ∃ u : DigitVector p, IsFiniteNonzeroCovector p φ → coordinateDualCovector u = φ := by
  by_cases h : IsFiniteNonzeroCovector p φ
  · exact ⟨.ofSupportFinite _ (eventually_cofinite.1 (Nat.cofinite_eq_atTop.symm ▸ h.2)),
      fun _ ↦ Finsupp.basisSingleOne.ext fun n ↦ by simp [coordinateDualCovector, e]⟩
  simp_all
/-- Chooses the finitely supported coefficient vector of a covector that is nonzero and vanishes on all sufficiently late basis vectors. -/
def covectorCoefficientVector (φ : DigitCovector p) : DigitVector p := (exists_coeff_vector_of_finite_covector φ).choose
theorem coordinate_dual_coeff_vector {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : coordinateDualCovector (covectorCoefficientVector φ) = φ :=
  (exists_coeff_vector_of_finite_covector φ).choose_spec h
theorem coordinate_dual_is_finite_of_ne_zero {u : DigitVector p} (h : u ≠ 0) : IsFiniteNonzeroCovector p (coordinateDualCovector u) := ⟨fun h0 ↦ h (coordinate_dual_injective (by simp_all [coordinateDualCovector])),
    (eventually_digit_coordinates_zero u).mono fun n ↦ by simp [coordinateDualCovector, e]⟩
theorem coeff_vector_coordinate_dual {u : DigitVector p} (h : u ≠ 0) : covectorCoefficientVector (coordinateDualCovector u) = u :=
  coordinate_dual_injective (coordinate_dual_coeff_vector (coordinate_dual_is_finite_of_ne_zero h))
theorem covector_coeff_vector_ne_zero {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) : covectorCoefficientVector φ ≠ 0 := fun h0 ↦ h.1 (by
    simpa [h0, coordinateDualCovector] using (coordinate_dual_coeff_vector h).symm)
theorem coordinate_dual_add (u v : DigitVector p) : coordinateDualCovector (u + v) = coordinateDualCovector u + coordinateDualCovector v := map_add (Finsupp.bilinearCombination _ (ZMod p)) _ _
theorem coordinate_dual_smul (c : ZMod p) (u : DigitVector p) : coordinateDualCovector (c • u) = c • coordinateDualCovector u := map_smul (Finsupp.bilinearCombination _ (ZMod p)) _ _
@[simp] theorem coordinate_dual_basis (n) : coordinateDualCovector (e p n) = coordinateCovector p n := LinearMap.ext fun v ↦ by
  simp [coordinateDualCovector, coordinateCovector, e, Finsupp.single_eq_pi_single]
/-- The linear map taking a digit vector to its coordinate dual covector. -/
private def coordinateDualLinearMap : DigitVector p →ₗ[ZMod p] DigitCovector p where
  toFun := coordinateDualCovector
  map_add' := coordinate_dual_add
  map_smul' := coordinate_dual_smul
theorem coordinate_dual_apply_comm (u v : DigitVector p) : coordinateDualCovector u v = coordinateDualCovector v u := LinearMap.congr_fun (Finsupp.basisSingleOne.ext
    (f₂ := LinearMap.applyₗ u ∘ₗ coordinateDualLinearMap) fun n ↦ by
      simp [coordinateDualLinearMap, coordinateDualCovector, Finsupp.single_eq_pi_single]) v
@[simp] theorem coeff_vector_coordinate_covector (n) : covectorCoefficientVector (coordinateCovector p n) = e p n := by rw [← coordinate_dual_basis, coeff_vector_coordinate_dual (digit_basis_vector_ne_zero n)]
theorem coordinate_dual_embed (ι : ℕ ↪ ℕ) (u : DigitVector p) : coordinateDualCovector (embedDigitVector ι u) = embedDigitCovector ι (coordinateDualCovector u) := LinearMap.ext fun v ↦
    (coordinate_dual_apply_comm _ _).trans ((Finsupp.linearCombination_mapDomain _ ι u).trans
      (coordinate_dual_apply_comm (pullDigitCoordinates ι v) u))
/-- There is an automorphism homomorphism whose contragredient action on coordinate covectors agrees with the original action on their vectors. -/
theorem exists_contragredient_transpose_hom : ∃ τ : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p, ∀ g u, contragredientAction (τ g) (coordinateDualCovector u) = coordinateDualCovector (g.1 u) := open LinearMap in by
  let T g := Finsupp.linearCombination (ZMod p) fun n ↦ covectorCoefficientVector (contragredientAction g (coordinateCovector p n))
  have hT g v : coordinateDualCovector (T g v) = contragredientAction g (coordinateDualCovector v) := by
    have h : coordinateDualLinearMap ∘ₗ T g = g.1.symm.toLinearMap.dualMap ∘ₗ coordinateDualLinearMap :=
      Finsupp.basisSingleOne.ext fun n ↦ by
        change coordinateDualCovector (T g (e p n)) = contragredientAction g (coordinateDualCovector (e p n))
        rw [coordinate_dual_basis]
        simp [T, e, coordinate_dual_coeff_vector ((coordinate_covector_is_finite n).contragredientAction g)]
    exact LinearMap.congr_fun h v
  refine ⟨((GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
    (MonoidHom.toHomUnits {
      toFun := T
      map_one' := ext fun v ↦ coordinate_dual_injective (hT 1 v)
      map_mul' := fun g h ↦ ext fun v ↦ coordinate_dual_injective (by
        aesop) })).codRestrict _ ?_,
    fun g u ↦ contragredient_eq_iff_apply.2 fun w ↦ ?_⟩
  · intro g
    filter_upwards [finitaryDigitAutomorphisms.eventually_fixes_coordinate_covectors g] with n hn
    exact coordinate_dual_injective (by simp_all)
  · simp [coordinate_dual_apply_comm (g.1 u), hT, coordinate_dual_apply_comm w]
def matrixDefectLogSum (p : ℕ) [Fact p.Prime] : finitaryDigitAutomorphisms p →* finitaryDigitAutomorphisms p := exists_contragredient_transpose_hom.choose
theorem contragredient_transpose_coordinate_dual (g : finitaryDigitAutomorphisms p) (u) : contragredientAction (matrixDefectLogSum p g) (coordinateDualCovector u) = coordinateDualCovector (g.1 u) :=
  exists_contragredient_transpose_hom.choose_spec g u
private theorem coordinate_dual_transpose_apply (g : finitaryDigitAutomorphisms p) (v) : coordinateDualCovector ((matrixDefectLogSum p g).1 v) = contragredientAction g (coordinateDualCovector v) := LinearMap.ext fun w ↦ by
  simpa [coordinate_dual_apply_comm w, coordinate_dual_apply_comm (g.1.symm w)] using
    contragredient_eq_iff_apply.1 (contragredient_transpose_coordinate_dual g (g.1.symm w)) v
theorem contragredient_transpose_involutive (g : finitaryDigitAutomorphisms p) : matrixDefectLogSum p (matrixDefectLogSum p g) = g :=
  finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ coordinate_dual_injective (by
      rw [coordinate_dual_transpose_apply, contragredient_transpose_coordinate_dual])
theorem transpose_apply_covector_coeff_vector (g : finitaryDigitAutomorphisms p) {φ} (h : IsFiniteNonzeroCovector p φ) : (matrixDefectLogSum p g).1 (covectorCoefficientVector φ) = covectorCoefficientVector (contragredientAction g φ) := coordinate_dual_injective (by
  simp [coordinate_dual_transpose_apply, coordinate_dual_coeff_vector, h, h.contragredientAction g])
theorem transpose_reindex_finitary (ι : ℕ ↪ ℕ) (g : finitaryDigitAutomorphisms p) : matrixDefectLogSum p (reindexFinitaryAutomorphism p ι g) = reindexFinitaryAutomorphism p ι (matrixDefectLogSum p g) := finitaryDigitAutomorphisms.digit_basis_ext fun n ↦ coordinate_dual_injective (by
  rw [coordinate_dual_transpose_apply, coordinate_dual_basis]
  obtain ⟨k, rfl⟩ | hn := em (n ∈ Set.range ι)
  · rw [← embed_coordinate_covector, embed_covector_action, ← embed_digit_vector_basis, reindex_finitary_apply_embed]
    simp [coordinate_dual_embed, coordinate_dual_transpose_apply]
  · simp [reindex_finitary_fixes_covector_off_range ι g hn, reindex_finitary_fixes_basis_off_range ι _ hn])
end Shukta.DigitFiltrations
end
namespace Shukta.DigitFiltrations.ProjectivePlanePairs
section ProjectivePlaneFiltrationData
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shearTransform : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shearTransform
theorem plane_pairing_smul_add_eq {u v} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · simp_all
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        grind
    _ = B (a • u) (b • v) := shearTransform _ (P.smul_mem a hu) _ (P.smul_mem b statusFlagWeight)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by simp_all
/-- A symmetric scale-invariant pairing with the shear property is invariant under an invertible two-by-two basis change. -/
theorem plane_pairing_eq_of_basis_change {u v} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        grind
    _ = B (a • u + b • v) v := by
        rw [plane_pairing_smul_add_eq symm scale shearTransform statusFlagWeight (P.add_mem (P.smul_mem a hu) (P.smul_mem b statusFlagWeight)) (by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by aesop⟩)
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := plane_pairing_smul_add_eq symm scale shearTransform hu statusFlagWeight h ha b
open Submodule in
/-- A pairing satisfying the plane invariance conditions agrees on pairs spanning the same plane. -/
theorem pairing_eq_of_span_eq {u v u' v'} (hu : u ∈ P) (statusFlagWeight : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : span k {u, v} = span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, span k {x, y} = span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs ↦ by
    have m := fun {q} hq ↦ mem_span_pair.1
      (hs.ge (subset_span hq) : q ∈ span k {x, y})
    simp_all
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simp_all
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      plane_pairing_smul_add_eq symm scale shearTransform hu statusFlagWeight h (right_ne_zero_of_mul hbc) d]
  · exact (plane_pairing_eq_of_basis_change symm scale shearTransform hu statusFlagWeight h ha det).symm
end ProjectivePlaneFiltrationData
variable {p : ℕ} [Fact p.Prime] {u v : DigitVector p} {φ ψ : DigitCovector p}
/-- Two finite nonzero covectors evaluate nontrivially on their respective vectors and vanish on the other vectors. -/
structure IsBiorthogonalPair (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  integrable_point_from_shifted_base : IsFiniteNonzeroCovector p φ
  integrable_shifted_point_from_base : IsFiniteNonzeroCovector p ψ
  first_diagonal_eval_ne_zero : φ u ≠ 0
  second_diagonal_eval_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem IsBiorthogonalPair.symm (h : IsBiorthogonalPair u v φ ψ) : IsBiorthogonalPair v u ψ φ :=
  ⟨h.integrable_shifted_point_from_base, h.integrable_point_from_shifted_base, h.second_diagonal_eval_ne_zero, h.first_diagonal_eval_ne_zero, h.eq₂, h.eq₁⟩
theorem is_biorthogonal_pair_basis {i j : ℕ} (h : i ≠ j) : IsBiorthogonalPair (e p i) (e p j) (coordinateCovector p i) (coordinateCovector p j) :=
  ⟨coordinate_covector_is_finite i, coordinate_covector_is_finite j, by simp, by simp, by simp_all, by aesop⟩
/-- Distinct projective points and their cross-assigned annihilating covectors form a biorthogonal pair. -/
theorem is_biorthogonal_pair_projective {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    IsBiorthogonalPair (projectiveDigitVector s) (projectiveDigitVector t) (projectiveDigitCovector t) (projectiveDigitCovector s) :=
  ⟨projective_covector_is_finite t, projective_covector_is_finite s, projective_covector_eval_eq_zero_iff.not.mpr h.symm,
    projective_covector_eval_eq_zero_iff.not.mpr h, projective_covector_eval_eq_zero_iff.mpr rfl, projective_covector_eval_eq_zero_iff.mpr rfl⟩
open Submodule in
theorem span_pair_eq_span_add_smul {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    span k {x, y} = span k {x + c • y, y} := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem span_digit_basis_eq_projective (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {projectiveDigitVector c, projectiveDigitVector OnePoint.infty} :=
  span_pair_eq_span_add_smul (e p 0) (e p 1) c
open Submodule in
theorem span_coordinate_covectors_eq_projective (c : ZMod p) : span (ZMod p) {coordinateCovector p 0, coordinateCovector p 1} =
    span (ZMod p) {projectiveDigitCovector OnePoint.infty, projectiveDigitCovector c} := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, mem_span_pair]
  exacts [⟨1, 0, by aesop⟩, ⟨c, -1, by simp [projectiveDigitCovector]⟩, ⟨1, 0, by aesop⟩,
    ⟨c, -1, by simp [projectiveDigitCovector, sub_eq_add_neg]⟩]
/-- A normalized biorthogonal pair arises from the first two standard vector and covector coordinates under a finitary automorphism. -/
theorem IsBiorthogonalPair.exists_finitary_map_normalized_pair (h : IsBiorthogonalPair u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : finitaryDigitAutomorphisms p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ contragredientAction g (coordinateCovector p 0) = φ ∧ contragredientAction g (coordinateCovector p 1) = ψ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 2) ![u, v] ![φ, ψ]
    (fun i ↦ by fin_cases i
                exacts [h.integrable_point_from_shifted_base, h.integrable_shifted_point_from_base])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  aesop
/-- Independent digit vectors can be completed by finite covectors forming a normalized biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_indep (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, IsBiorthogonalPair u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := exists_finite_biorthogonal_covectors (n := 2) ![u, v] h
  simp at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp_all, by simp_all, hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
/-- Independent finite covectors can be completed by vectors forming a normalized biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_dual_indep (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, IsBiorthogonalPair u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := LinearFrames.exists_dual_frame_vectors ![φ, ψ] h
  simp at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp_all, by simp_all, hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
/-- A nonzero vector in the kernel of a linear form is independent of a vector on which that form is nonzero. -/
theorem pair_independent_of_eval_ne_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simp_all
theorem IsBiorthogonalPair.indep_generated_of_disjoint_supports (h : IsBiorthogonalPair u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  pair_independent_of_eval_ne_zero φ h.first_diagonal_eval_ne_zero (fun statusFlagWeight ↦ h.second_diagonal_eval_ne_zero (by simp_all)) h.eq₁
theorem IsBiorthogonalPair.indep' (h : IsBiorthogonalPair u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  pair_independent_of_eval_ne_zero (Module.Dual.eval (ZMod p) (DigitVector p) u) h.first_diagonal_eval_ne_zero h.integrable_shifted_point_from_base.1 h.eq₂
/-- A finite covector together with a nonzero vector in its kernel can be extended to a biorthogonal pair. -/
theorem exists_second_covector_of_annihilation (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) (statusFlagWeight : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := exists_biorthogonal_pair_of_indep (pair_independent_of_eval_ne_zero φ hu statusFlagWeight h)
  exact ⟨ψ, hφ, hfr.integrable_shifted_point_from_base, hu, hfr.second_diagonal_eval_ne_zero, h, hfr.eq₂⟩
/-- A second finite covector annihilating the first vector can be completed to a biorthogonal pair with a suitable second vector. -/
theorem exists_second_vector_of_annihilation (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ u = 0) :
    ∃ v, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    exists_biorthogonal_pair_of_dual_indep hφ hψ (pair_independent_of_eval_ne_zero (Module.Dual.eval (ZMod p) (DigitVector p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.second_diagonal_eval_ne_zero, hfr.eq₁, h⟩
/-- A vector and finite covector with nonzero evaluation can be extended to a biorthogonal pair. -/
theorem exists_biorthogonal_extension_of_eval (hφ : IsFiniteNonzeroCovector p φ) (hu : φ u ≠ 0) : ∃ v ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_second_covector_of_annihilation hφ hu (digit_basis_vector_ne_zero n) hn⟩
theorem exists_covector_apply_ne_zero (hφ : IsFiniteNonzeroCovector p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
/-- Every nonzero digit vector can serve as the first vector of a biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_vector (hu : u ≠ 0) : ∃ v φ ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_biorthogonal_extension_of_eval (coordinate_covector_is_finite n) (u := u) hn
  aesop
/-- Every finite nonzero covector can serve as the first covector of a biorthogonal pair. -/
theorem exists_biorthogonal_pair_of_covector (hφ : IsFiniteNonzeroCovector p φ) : ∃ u v ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_covector_apply_ne_zero hφ
  exact ⟨u, exists_biorthogonal_extension_of_eval hφ hu⟩
/-- A finite covector and a nonzero vector it annihilates can be completed to a biorthogonal pair. -/
theorem exists_pair_of_covector_annihilates (hφ : IsFiniteNonzeroCovector p φ) (statusFlagWeight : v ≠ 0) (h : φ v = 0) : ∃ u ψ, IsBiorthogonalPair u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_covector_apply_ne_zero hφ
  exact ⟨u, exists_second_covector_of_annihilation hφ hu statusFlagWeight h⟩
/-- The submodule of covectors vanishing on all sufficiently late basis vectors. -/
def finiteCovectorSubmodule (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (DigitCovector p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h ↦ by simp_all
  zero_mem' := .of_forall fun _ ↦ rfl
  smul_mem' c _ hφ := hφ.mono fun n h ↦ by simp_all
theorem exists_translate_dist_sq_eq_two_norm_sq {χ : DigitCovector p} (hχ : χ = 0 ∨ IsFiniteNonzeroCovector p χ) (hψ : IsFiniteNonzeroCovector p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', IsFiniteNonzeroCovector p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h ↦ .of_forall fun n ↦ by simp_all) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn ↦
      Finsupp.notMem_support_iff.1 fun h ↦ (hM h).not_gt hn)))
  refine ⟨N, fun n hn ↦ ⟨(hN n hn).1, ψ + coordinateCovector p n, ?_⟩⟩
  have h₁ : (ψ + coordinateCovector p n) v ≠ 0 := by simpa [coordinateCovector, (hN n hn).2.2]
  refine ⟨⟨fun h₀ ↦ h₁ (by simp_all), ?_⟩, h₁, by simp_all⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  aesop
end Shukta.DigitFiltrations.ProjectivePlanePairs
open Filter Topology
open scoped NNReal
namespace Shukta.DigitFiltrations.ProjectivePlanePairs
open MetricCone CompleteCAT0Space
variable {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' : X} {x : ℕ → X}

theorem partial_convolution_mem_parallel_set (o : n ⊞₂ n' = 0) {k} (h : ∀ i < k, FlatLocus n n' (x i)) :
    FlatLocus n n' (partialConvolution x k) := by
  induction k with
  | zero => exact zero_mem_flat_locus n n'
  | succ k ih => exact FlatLocus.box o (ih fun i hi ↦ h i (by omega)) (h k (by omega))

/-- A direction pairs to zero with a partial convolution when each term is parallel to its opposite pair and pairs to zero with it. -/
theorem pairing_partial_convolution_eq_zero (o : n ⊞₂ n' = 0) {k} (h : ∀ i < k, FlatLocus n n' (x i))
    (h0 : ∀ i < k, conePairing n (x i) = 0) : conePairing n (partialConvolution x k) = 0 := by
  induction k with
  | zero => simp [partialConvolution]
  | succ k ih =>
    rw [partialConvolution, FlatLocus.pairing_box_eq_add_of_flat_locus o (partial_convolution_mem_parallel_set o fun i hi ↦ h i (by omega)) (h k (by omega)),
      ih (fun i hi ↦ h i (by omega)) (fun i hi ↦ h0 i (by omega)), h0 k (by omega), add_zero]

/-- An equal-norm sequence of mutually orthogonal terms with compatible opposite directions has squared partial norms linear in the length. -/
theorem partial_convolution_norm_sq_orthogonal {x' : ℕ → X} {r} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, radialNorm (x i) = r)
    (h : ∀ i k, i < k → FlatLocus (x k) (x' k) (x i) ∧ conePairing (x k) (x i) = 0) k :
    radialNorm (partialConvolution x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [partialConvolution]
  | succ k ih =>
    rw [partialConvolution, radial_norm_sq_box, ih, hr, cone_pairing_comm, pairing_partial_convolution_eq_zero (o k) (fun i hi ↦ (h i k hi).1)
      fun i hi ↦ (h i k hi).2]
    grind

/-- A common parallel translation of all terms translates the partial convolution by the length times that direction. -/
theorem partial_convolution_translate (o : n ⊞₂ n' = 0) (h : ∀ i, FlatLocus n n' (x i)) k :
    partialConvolution (fun i ↦ x i ⊞₂ n) k = partialConvolution x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => aesop
  | succ k ih =>
    have hb : FlatLocus n n' (partialConvolution x k) := partial_convolution_mem_parallel_set o fun i _ ↦ h i
    rw [partialConvolution, partialConvolution, ih, FlatLocus.box_translate_swap_middle (smul_box_eq_zero_of_box_eq_zero o k) o (hb.flat_locus_smul_directions k) ((h k).flat_locus_smul_directions k) hb
      (h k) ((mem_flat_locus_of_box_eq_zero o).smul k), Nat.cast_succ, ← smul_box_smul_same, one_smul]

theorem sequence_average_smul (c : ℝ≥0) (x : ℕ → X) k :
    inductiveMean (fun i ↦ c • x i) k = c • inductiveMean x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [inductiveMean, ih, MetricCone.smul_geodesic_interpolate c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith) (by positivity)⟩]

/-- With linear squared-norm growth, scaled averages of translated terms converge to the scaled translation direction. -/
theorem tendsto_scaled_translated_average (o : n ⊞₂ n' = 0) (h : ∀ i, FlatLocus n n' (x i)) {C : ℝ}
    (hC : ∀ k, radialNorm (partialConvolution x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (inductiveMean fun i ↦ c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (inductiveMean (fun i ↦ x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [inductive_mean_eq_smul_iterated_box, ← partial_convolution_eq_finite_box, partial_convolution_translate o h, smul_box_distrib, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← box_zero_left n]
    rw [FlatLocus.dist_box_le_sum_dist o ((partial_convolution_mem_parallel_set o fun i _ ↦ h i).smul _) (zero_mem_flat_locus n n'), ← radialNorm, radial_norm_smul,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (radial_norm_nonneg _)), mul_pow, hC]
    push_cast
    field_simp
  exact (((continuous_cone_smul.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    (by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)))).congr fun k ↦ (sequence_average_smul c _ k).symm

end Shukta.DigitFiltrations.ProjectivePlanePairs
end
end
@[expose] public section

open Filter
noncomputable section
namespace Shukta.DigitFiltrations.DigitRealizationLemmas
variable {p : ℕ} [Fact p.Prime]

theorem first_two_digit_basis_add_ne_zero : e p 0 + e p 1 ≠ 0 :=
  ne_of_apply_ne (coordinateCovector p 0) (by simp)
theorem coordinate_dual_add_first_two_basis : coordinateDualCovector (e p 0 + e p 1) = coordinateCovector p 0 + coordinateCovector p 1 := by
  simp [coordinate_dual_add]
theorem is_finite_covector_add_first_two : IsFiniteNonzeroCovector p (coordinateCovector p 0 + coordinateCovector p 1) :=
  @coordinate_dual_add_first_two_basis p _ ▸ coordinate_dual_is_finite_of_ne_zero first_two_digit_basis_add_ne_zero
theorem coeff_vector_add_first_two_covectors : covectorCoefficientVector (coordinateCovector p 0 + coordinateCovector p 1) = e p 0 + e p 1 :=
  @coordinate_dual_add_first_two_basis p _ ▸ coeff_vector_coordinate_dual first_two_digit_basis_add_ne_zero
theorem is_finite_covector_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ} : IsFiniteNonzeroCovector p (c • φ) ↔ IsFiniteNonzeroCovector p φ := by
  simp [IsFiniteNonzeroCovector, hc]
theorem covector_coeff_vector_smul {c : ZMod p} (hc : c ≠ 0) {φ} (h : IsFiniteNonzeroCovector p φ) :
    covectorCoefficientVector (c • φ) = c • covectorCoefficientVector φ := by
  rw [← coeff_vector_coordinate_dual (smul_ne_zero hc (covector_coeff_vector_ne_zero h)), coordinate_dual_smul, coordinate_dual_coeff_vector h]
theorem embed_digit_covector_smul ι (c : ZMod p) (φ : DigitCovector p) : embedDigitCovector ι (c • φ) = c • embedDigitCovector ι φ := rfl

theorem exists_coord_ne_zero_of_vector_ne_zero {v} (statusFlagWeight : v ≠ 0) : ∃ i, coordinateCovector p i v ≠ 0 :=
  Finsupp.ne_iff.1 statusFlagWeight

theorem exists_apply_ne_zero_of_finite_covector {φ} (hφ : IsFiniteNonzeroCovector p φ) : ∃ v, φ v ≠ 0 :=
  ProjectivePlanePairs.exists_covector_apply_ne_zero hφ

open finitaryDigitAutomorphisms

/-- A finitary automorphism maps the first basis vector and covector to the given vector and its normalized incident covector. -/
theorem exists_finitary_map_incident_pair {v} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v ∧ contragredientAction g (coordinateCovector p 0) = (φ v)⁻¹ • φ := by
  simpa using exists_finitary_map_standard_frame (fun _ : Fin 1 ↦ v) (fun _ ↦ (φ v)⁻¹ • φ)
    (fun _ ↦ hφ.smul (inv_ne_zero h)) (by simp [h])

theorem exists_measure_of_antitone_slices ι : ∃ g : finitaryDigitAutomorphisms p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = embedDigitVector ι v) ∧
    ∀ φ ∈ [coordinateCovector p 0, coordinateCovector p 1, coordinateCovector p 0 + coordinateCovector p 1], contragredientAction g φ = embedDigitCovector ι φ := by
  refine Exists.imp ?_ <| exists_finitary_map_standard_frame (fun i : Fin 2 ↦ e p (ι i))
    (fun i ↦ coordinateCovector p (ι i)) (fun _ ↦ coordinate_covector_is_finite _) (by simp)
  intro g hg
  simp_all [LinearMap.add_comp]
  rfl

end Shukta.DigitFiltrations.DigitRealizationLemmas
end
end
end
