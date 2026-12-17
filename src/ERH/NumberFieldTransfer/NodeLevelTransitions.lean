module

public import ERH.NumberFieldTransfer.NodeReductionRankLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib

section
open scoped BigOperators NumberField NNReal ENNReal
open Shukta.RankedSubspaceSystem (subspaceRank subspace_rank_mono lattice_val_eq_subspace_rank
  subspace_rank_direct_sum)
open Shukta.SubspaceSystem.Sub (subspace_le_iff_coe_le pullbackTensorValuation mem_subspace_map
  subspace_map_mono indexedSubspaceProduct mem_subspace_pullback subspace_map_map_eq_mul
  degree_direct_sum_of_generated subspace_map_le_iff_le_pullback coe_subspace_inf subspace_pullback_one
  subspace_map_one mem_tensor_subspace_iff mem_indexed_subspace_product)
open Shukta.PolynomialFiltrations (homogeneousEvaluationMatrix linearPolynomialMulMatrix
  coordinateProduct IsBoundedIntegralFiltration polynomialMulMatrix rank_coordinate_product_eq_sum
  linear_polynomial_mul_matrix_map mem_coordinate_product_iff homogeneousSubstitutionMatrix
  coordinate_product_mono)
open Finset (range univ mem_univ sum_congr sum_le_sum mul_sum sum_comm single_le_sum sum_sub_distrib
  sum_add_distrib sum_mul mem_range sum_const sum_neg_distrib card_range)

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open Shukta Polynomial
open ShuktaAnalysis.LinearFactorInterpolation (transitionBasisPolynomial transitionNodeExponent transition_basis_total_exponent_eq transition_basis_poly_nat_degree_le reflect_transition_basis_polynomial coeff_zero_pair_linear_mul coeff_succ_pair_linear_mul nat_degree_pair_linear_pow_le nat_degree_pair_linear_prod_pow_le reflect_pair_linear reflect_pair_linear_pow reflect_pair_linear_prod_pow pair_linear_is_coprime_of_cross_ne pair_linear_not_dvd_nonzero_const interpolation_coeff_eq_zero_of_relation)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem added_node_step_mem_common_level (hW : h.IsCommonLevelSubspaceFamily E s W) (m j : ℤ)
    (hm : j + 2 ≤ m) (v : Fin k) {i : ℕ} (hi : i < s v) :
    (E.z v).step ((m : ℝ) * s v - i) ≤ W j := by
  have hi' : (i : ℝ) + 1 ≤ s v := by exact_mod_cast hi
  exact ((E.z v).anti (by push_cast; nlinarith)).trans ((hW.ge v (m - 1)).trans (hW.anti (by omega)))

private theorem coeff_vector_mul_row_product_mem_frame (w : Fin k) (f : Fin k → ℕ)
    {e : ℕ} {Q : L[X]} {b : ℤ} {y : h.W.M.W}
    (hd : Q.natDegree < e) (hy : polynomialCoeffVector e Q y ∈ (nodeFrameSubspace E w b e).1) :
    polynomialCoeffVector (e + ∑ u, f u) ((∏ u, pairLinearPolynomial (nodeRowPair E u 0) ^ f u) * Q) y ∈
      (nodeFrameSubspace E w (b + f w) (e + ∑ u, f u)).1 := by
  classical
  let S := univ.erase w
  rw [← Finset.sum_erase_add univ f (mem_univ w), ← Nat.add_assoc,
    ← Finset.mul_prod_erase univ _ (mem_univ w), mul_assoc]
  have := nat_degree_pair_linear_prod_pow_le S (fun u ↦ nodeRowPair E u 0) f
  exact coeff_vector_mul_node_pow_mem_frame E w (natDegree_mul_le.trans_lt (by omega))
    (coeff_vector_mul_factor_prod_mem_frame E w hd hy S (fun u ↦ nodeRowPair E u 0) f) (f w)

private theorem sum_transition_step {A : Type*} [AddCommMonoid A] (f : Fin k → ℕ → A) :
    ∑ p : (Σ v, Fin (s v)), f p.1 p.2 = ∑ v, ∑ i ∈ range (s v), f v i := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun v _ ↦ Fin.sum_univ_eq_sum_range (f v) (s v)

/-- The transition matrix maps the direct sum of the common level subspace and added node steps onto the successor common level subspace. -/
theorem transition_image_eq_succ_common_level (hOff : E.IsOffDivisor (0, 1)) (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubspaceSystem.Sub.map (levelTransitionMatrix E s e) (degree_direct_sum_of_generated (commonLevelSubspace E s n e)
      (coordinateProduct fun p ↦ (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      commonLevelSubspace E s (n + 1) (e + ∑ v, s v) := by
  refine PolynomialFiltrations.GradedMatrixCalculus.subspace_eq_of_le_of_rank_ge ?_ ?_
  · refine le_iInf fun w ↦ ?_
    rw [subspace_map_le_iff_le_pullback, subspace_le_iff_coe_le]
    intro x hx
    rw [mem_subspace_pullback, action_transition_matrix_eq_block_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ ↦ ?_)
    · rw [← common_level_pullback_factor_prod_eq E s n e] at hx
      exact subspace_le_iff_coe_le.1 (iInf_le _ w) (mem_subspace_pullback.1 hx.1)
    · have hy : (fun _ : Unit ↦ x (Sum.inr p)) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1 := (mem_coordinate_product_iff _ _).1 hx.2 p
      generalize x (Sum.inr p) = y at hy ⊢
      obtain ⟨v, i⟩ := p
      let j := transitionNodeExponent s e v - i
      let P := pairLinearPolynomial (nodeRowPair E v 1) ^ j
      classical
      let f (u : Fin k) := if u = v then (i : ℕ) else 3 * s u
      let b : ℤ := (n + 1) * s w - f w
      have hf u (hu : u ∈ univ.erase v) : f u = 3 * s u := by simp [f, (Finset.mem_erase.1 hu).1]
      have hsum : (∑ u, f u) = (i : ℕ) + ∑ u ∈ univ.erase v, 3 * s u := by
        rw [← Finset.add_sum_erase univ f (mem_univ v), sum_congr rfl hf]
        simp [f]
      have hdim := transition_basis_total_exponent_eq he ⟨v, i⟩
      have hd : P.natDegree ≤ j := nat_degree_pair_linear_pow_le _ _
      have hy' : (fun _ : Unit ↦ y) ∈ ((E.z w).step (b : ℝ)).1 := by
        by_cases hw : w = v
        · subst w
          simpa [b, f] using hy
        · have hyW := added_node_step_mem_common_level E hW (n + 1) (n - 1) (by omega) v i.isLt hy
          have hb : b = (n - 2) * s w := by simp [b, f, hw]; ring
          rw [hb]
          simp only [Int.cast_mul, Int.cast_natCast]
          apply hW.le w (n - 2)
          rwa [show n - 2 + 1 = n - 1 by omega]
      have hx : polynomialCoeffVector (1 + j) P y ∈ (nodeFrameSubspace E w b (1 + j)).1 := by
        simpa only [P, mul_one] using coeff_vector_mul_linear_pow_mem_frame E w (by simp)
          (coeff_vector_one_mem_node_frame E w hy') (nodeRowPair E v 1) j
      have hp : (∏ u, pairLinearPolynomial (nodeRowPair E u 0) ^ f u) * P =
          transitionBasisPolynomial s e (nodeRowPair E) ⟨v, i⟩ := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ v)]
        simp only [transitionBasisPolynomial, f, if_pos rfl]
        rw [Finset.prod_congr rfl (fun u hu ↦ by rw [if_neg (Finset.mem_erase.1 hu).1])]
        dsimp [P, j]
        ring
      have hdim' : 1 + j + (∑ u, f u) = e + ∑ u, s u := by
        rw [hsum]
        change (i : ℕ) + j + (∑ u ∈ univ.erase v, 3 * s u) = e + (∑ u, s u) - 1 at hdim
        omega
      have := coeff_vector_mul_row_product_mem_frame E w f (by omega) hx
      rwa [hp, show b + ↑(f w) = (n + 1) * s w by simp [b], hdim'] at this
  · refine (common_level_succ_rank_le E s n e).trans (le_of_eq ?_)
    rw [RankedSubspaceSystem.rank_matrix_map_of_trivial_kernel (eq_bot_iff.2 (subspace_le_iff_coe_le.2 fun x hx ↦ by
      simp [transition_matrix_action_eq_zero_imp E hOff he (x := x) (by simp_all)])), subspace_rank_direct_sum,
      rank_coordinate_product_eq_sum]
    congr 1
    exact (sum_transition_step fun v i ↦ subspaceRank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))).symm

theorem transition_poly_const_ne_zero (hOff : E.IsOffDivisor (0, 1)) : (levelTransitionPolynomial E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, levelTransitionPolynomial, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ ↦ by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using node_first_row_const_ne_zero E hOff v)

/-- The preceding common level subspace lies in the zero-evaluation image of the coefficient common level subspace. -/
theorem common_level_le_zero_eval_image (hOff : E.IsOffDivisor (0, 1)) (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ SubspaceSystem.Sub.map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) (commonLevelSubspace E s n e) := by
  have hc : (levelTransitionPolynomial E s ^ 2).coeff 0 ≠ 0 := by
    simpa only [pow_two, mul_coeff_zero] using pow_ne_zero 2 (transition_poly_const_ne_zero E hOff (s := s))
  intro y hy
  refine mem_subspace_map.2 ⟨((levelTransitionPolynomial E s ^ 2).coeff 0)⁻¹ • polynomialCoeffVector e (levelTransitionPolynomial E s ^ 2) (y ()),
    Submodule.smul_mem _ _ ?_, ?_⟩
  · rw [commonLevelSubspace, PolynomialFiltrations.GradedMatrixCalculus.mem_iInf_subspace_iff]
    intro w
    let f (v : Fin k) := s v * 2
    let padding := e - 1 - 2 * ∑ v, s v
    have hbase : polynomialCoeffVector (1 + padding) (1 : L[X]) (y ()) ∈
        (nodeFrameSubspace E w ((n - 2) * s w) (1 + padding)).1 := by
      have h1 := coeff_vector_one_mem_node_frame E w (a := (n - 2) * s w) (y := y ()) (by
        simp only [Int.cast_mul, Int.cast_natCast]
        apply hW.le w (n - 2)
        rwa [show n - 2 + 1 = n - 1 by omega, show (fun _ : Unit ↦ y ()) = y from funext fun ⟨⟩ ↦ rfl])
      simpa [pairLinearPolynomial] using coeff_vector_mul_linear_pow_mem_frame E w
        (Q := (1 : L[X])) (by simp) h1 ((0 : L), 1) padding
    have hstep := coeff_vector_mul_row_product_mem_frame E w f (by simp) hbase
    have hp : (∏ u, pairLinearPolynomial (nodeRowPair E u 0) ^ f u) * 1 =
        levelTransitionPolynomial E s ^ 2 := by
      rw [mul_one, transition_poly_eq_prod_row_factors, ← Finset.prod_pow]
      simp [f, pow_mul]
    rw [hp, show (n - 2) * (s w : ℤ) + ↑(f w) = n * s w by simp [f]; ring] at hstep
    exact (coeff_vector_mem_frame_congr_dim E w (by simp [f, ← sum_mul, padding]; omega)).1 hstep
  rw [map_smul, ← to_field_tensor_functional_zero e, CoefficientSubspaceCuts.eval_zero_matrix_action (h := h) (by omega)]
  ext u
  simp [polynomialCoeffVector, smul_smul, inv_mul_cancel₀ hc]

end ShuktaAnalysis.Field.LevelSubspaceEstimates.LevelTransitionMatrices
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelSubspaceEstimates
namespace LevelEvaluationStability
open LevelTransitionMatrices
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- The zero-evaluation image of a common level subspace stays constant across a level transition with the matching dimension increase. -/
theorem zero_eval_common_level_succ_eq (E : h.IntegralNumberFieldNodeFamily k) (hOff : E.IsOffDivisor (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.IsCommonLevelSubspaceFamily E s W) (n : ℤ) {e} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubspaceSystem.Sub.map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) (e + ∑ v, s v)) (commonLevelSubspace E s (n + 1) (e + ∑ v, s v)) =
      SubspaceSystem.Sub.map (homogeneousEvaluationMatrix ((0 : L), (1 : L)) e) (commonLevelSubspace E s n e) := by
  let V (d : ℕ) := homogeneousEvaluationMatrix ((0 : L), (1 : L)) d
  let B := V (e + ∑ v, s v) * levelTransitionMatrix E s e
  let R : Matrix Unit (Σ v, Fin (s v)) L := fun u p ↦ B u (Sum.inr p)
  let c := (levelTransitionPolynomial E s).coeff 0
  have hc : c ≠ 0 := transition_poly_const_ne_zero E hOff
  have hd : 0 < e + ∑ v, s v := by omega
  have hv {d : ℕ} (i : Fin d) : V d () i = if (i : ℕ) = 0 then 1 else 0 := by
    simp [V, homogeneousEvaluationMatrix, zero_pow_eq]
  have hb : B = Matrix.fromCols ((c • (1 : Matrix Unit Unit L)) * V e) R := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext ⟨⟩ (j | p)
    · have hz (i : Fin (e + ∑ v, s v)) : (i : ℕ) = 0 ↔ i = ⟨0, hd⟩ := by simp [Fin.ext_iff]
      simp [B, Matrix.mul_apply, hv, ite_mul, hz, c, levelTransitionMatrix,
        Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, eq_comm (a := (0 : ℕ))]
    · rfl
  change (commonLevelSubspace E s (n + 1) _).map (V _) = (commonLevelSubspace E s n e).map (V e)
  rw [← transition_image_eq_succ_common_level E hOff hW n he, subspace_map_map_eq_mul]
  change SubspaceSystem.Sub.map B _ = _
  rw [hb, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols,
    ← subspace_map_map_eq_mul, h.toExt.extended_scalar_image_eq_self _ hc]
  apply sup_eq_left.2
  have hw := SubspaceSystem.Sub.matrix_map_pow_le R (W (n - 1))
  rw [SubspaceSystem.Sub.subspace_pow_unit_eq] at hw
  refine (subspace_map_mono _ ?_).trans (hw.trans (common_level_le_zero_eval_image E hOff hW n he))
  rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
  exact coordinate_product_mono fun p ↦ added_node_step_mem_common_level E hW (n + 1) (n - 1) (by omega) p.1 p.2.isLt

end LevelEvaluationStability
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

end LevelSubspaceEstimates
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

end Ext

open MeasureTheory
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelTransitionDegrees
open LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

end LevelTransitionDegrees
end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.LevelTransitionDegrees.CommonLevelRankBounds
open Shukta MetricCone DigitFiltrations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

end ShuktaAnalysis.Field.LevelTransitionDegrees.CommonLevelRankBounds
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations
namespace LevelTransitionDegrees
open LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

end LevelTransitionDegrees
namespace TransitionCoefficientHeights
open Polynomial NumberField LevelSubspaceEstimates.LevelTransitionMatrices
open ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights (field_house_zero_eq)

section Dom
variable {L : Type} [Field L] [NumberField L]

theorem field_house_one_eq : house (1 : L) = 1 := by
  simpa using house_intCast (K := L) 1

private theorem house_coeff_mul_linear_pow_le {H : ℝ} {x : L × L}
    (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) (a : ℕ) {p : L[X]} {N : ℕ}
    (hp : ∀ n, house (p.coeff n) ≤ (2 * H) ^ N) (n : ℕ) :
    house ((pairLinearPolynomial x ^ a * p).coeff n) ≤ (2 * H) ^ (a + N) := by
  rw [house, ← coeff_map, add_comm a, pow_add]
  simpa [pairLinearPolynomial, mul_comm (a := _ ^ a)] using
    (norm_coeff_mul_linear_pow_le (fun j ↦ by simpa [house] using hp j) h1 h2 a n)

private theorem house_coeff_mul_linear_prod_le {ι : Type} {H : ℝ}
    (s : Finset ι) (a : ι → ℕ) (x : ι → L × L)
    (hx : ∀ i, house (x i).1 ≤ H ∧ house (x i).2 ≤ H) {p : L[X]} {N : ℕ}
    (hp : ∀ n, house (p.coeff n) ≤ (2 * H) ^ N) (n : ℕ) :
    house (((∏ i ∈ s, pairLinearPolynomial (x i) ^ a i) * p).coeff n) ≤
      (2 * H) ^ ((∑ i ∈ s, a i) + N) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using hp n
  | insert i s hi ih =>
    simpa [Finset.prod_insert hi, Finset.sum_insert hi, mul_assoc, add_assoc] using
      house_coeff_mul_linear_pow_le (hx i).1 (hx i).2 (a i) ih n

end Dom

section integralTransitionCoefficients
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

/-- Returns the two integral coefficients of a row of a number field node matrix. -/
def numberFieldIntegralNodeRow (E : h.IntegralNumberFieldNodeFamily k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.integralNodeMatrices v a 0, E.integralNodeMatrices v a 1)

/-- Forms the level-transition matrix over the ring of integers using the integral node rows. -/
def integralLevelTransitionMatrix (E : h.IntegralNumberFieldNodeFamily k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c ↦
  Sum.elim (fun j : Fin e ↦ ((∏ v, pairLinearPolynomial (numberFieldIntegralNodeRow E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p ↦ (LinearFactorInterpolation.transitionBasisPolynomial s e (numberFieldIntegralNodeRow E) p).coeff r) c

/-- The house of each transition matrix entry is bounded by twice the node height raised to the transition degree. -/
theorem house_transition_matrix_entry_le (E : h.IntegralNumberFieldNodeFamily k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (levelTransitionMatrix E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hb v a : house (nodeRowPair E v a).1 ≤ (E.H : ℝ) ∧
      house (nodeRowPair E v a).2 ≤ (E.H : ℝ) := by
    simpa [nodeRowPair, E.cast, toF] using And.intro (E.bound v a 0) (E.bound v a 1)
  have hX (j n : ℕ) : house (((X : L[X]) ^ j).coeff n) ≤ (2 * (E.H : ℝ)) ^ 0 := by
    rw [coeff_X_pow, pow_zero]
    split <;> simp [field_house_zero_eq, field_house_one_eq]
  rcases c with j | p
  · simp only [levelTransitionMatrix, Sum.elim_inl, transition_poly_eq_prod_row_factors]
    exact (house_coeff_mul_linear_prod_le univ s (fun v ↦ nodeRowPair E v 0)
      (fun v ↦ hb v 0) (hX j) r).trans (pow_le_pow_right₀ (by linarith) (by omega))
  · have h := house_coeff_mul_linear_prod_le (univ.erase p.1) (fun u ↦ 3 * s u)
      (fun v ↦ nodeRowPair E v 0) (fun v ↦ hb v 0) (hX 0)
    have h' := house_coeff_mul_linear_pow_le (hb p.1 1).1 (hb p.1 1).2
      (LinearFactorInterpolation.transitionNodeExponent s e p.1 - p.2) h
    have h'' := house_coeff_mul_linear_pow_le (hb p.1 0).1 (hb p.1 0).2
      (p.2 : ℕ) h' r
    rw [← LinearFactorInterpolation.transition_basis_total_exponent_eq he p]
    simpa [levelTransitionMatrix, LinearFactorInterpolation.transitionBasisPolynomial, mul_assoc, add_assoc] using h'' 

end integralTransitionCoefficients

end TransitionCoefficientHeights

namespace LevelSubspaceEstimates
open TransitionCoefficientHeights NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

end LevelSubspaceEstimates

namespace LevelSubspaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : NumberFieldLocalShuktaData L} {k : ℕ}

open Real in
/-- The successor common level degree bounds the source degree minus errors controlled by the rank drop, node height, and total scale. -/
theorem exists_level_transition_degree_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.IntegralNumberFieldNodeFamily k), E.IsOffDivisor (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.IsCommonLevelSubspaceFamily E s W → ∀ n : ℤ,
      h.normalizedLevelObjective (commonLevelSubspace E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ range (s v), h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * log (2 * E.H) * (subspaceRank (W (n - 3)) - subspaceRank (W (n + 2))) -
          c * (∑ v, s v : ℕ) * log (24 * (∑ v, s v : ℕ)) ≤
        h.normalizedLevelObjective (commonLevelSubspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨B, hB, hb⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  let a : ℝ := (C : ℝ) + 3
  let logD := log (Fintype.card h.D)
  have hD : 0 ≤ logD := log_natCast_nonneg _
  refine ⟨4 * a + 36 + 36 * logD, by positivity, ?_⟩
  intro k hk E hOff s W hW n
  set d := ∑ v, s v
  let m := 2 * d + 1
  let ι := Fin m ⊕ (Σ v, Fin (s v))
  have hd : 1 ≤ d := (hW.pos ⟨0, hk⟩).trans (single_le_sum (by simp) (mem_univ _))
  have hm : m + d = 3 * d + 1 := by omega
  have hcard : Fintype.card ι = m + d := by simp [ι, d]
  let X := commonLevelSubspace E s n m
  let U (p : Σ v, Fin (s v)) := (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
  let Z := coordinateProduct U
  let S := X.degree_direct_sum_of_generated Z
  let P := SubspaceSystem.Sub.pow ι (W (n + 2))
  have hX := is_generated_common_level_subspace E s n m
  have hU (p) : h.W.IsGeneratedSubspace (U p) := (E.fin p.1).2 _
  have hZ : h.W.IsGeneratedSubspace Z := PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product hU
  have hS : h.W.IsGeneratedSubspace S := SubspaceSystem.IsGeneratedSubspace.degree_direct_sum_of_generated hX hZ
  have hP : h.W.IsGeneratedSubspace P := by
    dsimp only [P]
    rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
    exact PolynomialFiltrations.DivisorProducts.is_generated_coordinate_product fun _ ↦ hW.word _
  have hle : P ≤ S := by
    dsimp [P, S, X, Z, U]
    push_cast
    rw [SubspaceSystem.Sub.subspace_pow_sum]
    refine SubspaceSystem.Sub.generated_direct_sum_mono (le_iInf fun v ↦ ?_) ?_
    · rw [← SubspaceSystem.Sub.matrix_map_pow_of_right_inverse (by
        rw [← PolynomialFiltrations.homogeneous_substitution_matrix_mul, Matrix.nonsing_inv_mul _ (E.det v).isUnit,
          PolynomialFiltrations.homogeneous_substitution_matrix_one]) (W (n + 2)),
        ← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
      exact subspace_map_mono _ (coordinate_product_mono fun i ↦ (hW.anti (by omega)).trans ((hW.le v n).trans ((E.z v).anti (by simp))))
    rw [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow]
    exact coordinate_product_mono fun p ↦ (hW.anti (by omega)).trans ((hW.le p.1 (n + 1)).trans ((E.z p.1).anti (by simp)))
  let A := TransitionCoefficientHeights.integralLevelTransitionMatrix E s m
  have hcast : toF A = LevelTransitionMatrices.levelTransitionMatrix E s m := by
    ext r (j | p) <;> simp only [A, TransitionCoefficientHeights.integralLevelTransitionMatrix, LevelTransitionMatrices.levelTransitionMatrix, Matrix.map_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [← Polynomial.coeff_map, LevelTransitionMatrices.transition_poly_eq_prod_row_factors]
      simp [Polynomial.map_prod, pairLinearPolynomial, LevelTransitionMatrices.nodeRowPair, TransitionCoefficientHeights.numberFieldIntegralNodeRow, E.cast, toF]
    · rw [← Polynomial.coeff_map]
      simp [LinearFactorInterpolation.transitionBasisPolynomial, Polynomial.map_prod, pairLinearPolynomial, LevelTransitionMatrices.nodeRowPair, TransitionCoefficientHeights.numberFieldIntegralNodeRow, E.cast, toF]
  have hA : Function.Injective (toF (𝔽 := L) A).mulVec := by
    rw [hcast]
    exact (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun _ ↦
      LevelTransitionMatrices.transition_matrix_mul_vec_eq_zero_imp E hOff le_rfl
  have hinj := restrict_scalars_mulVec_injective h.ω (t := A) fun x y hxy ↦ funext fun i ↦
    FaithfulSMul.algebraMap_injective (𝓞 L) L
      (congrFun (@hA (_ ∘ x) (_ ∘ y) (funext fun r ↦ by
        rw [toF, ← RingHom.map_mulVec _ A x, ← RingHom.map_mulVec _ A y, hxy])) i)
  have himage : S.map (toF A) = commonLevelSubspace E s (n + 1) (m + d) := by
    simpa [S, X, Z, U, hcast] using LevelTransitionMatrices.transition_image_eq_succ_common_level E hOff hW n (e := m) le_rfl
  let p := 2 * (E.H : ℝ)
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hp : 2 ≤ p := by dsimp [p]; linarith
  let N := (2 * E.H) ^ ((C + 3) * d)
  have hN : 1 ≤ N := by have := E.one_le; dsimp [N]; bound
  have hN' : (N : ℝ) = p ^ ((C + 3) * d) := by simp [N, p]
  have hb' : HasBoundedRatMatrixEntries (castIntMatrix ℚ (restrictScalarsMatrix h.ω A)) N := by
    have hAb := hb A (p ^ (3 * d)) fun i j ↦ by
      change NumberField.house (toF A i j) ≤ _
      rw [hcast]
      simpa only [show m + ∑ v, s v - 1 = 3 * d by omega] using
        TransitionCoefficientHeights.house_transition_matrix_entry_le E (e := m) le_rfl i j
    rw [restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq] at hAb
    have hB' := hC.le.trans (pow_le_pow_left₀ (by norm_num) hp C)
    intro i j
    rw [hN']
    refine (hAb i j).trans ((mul_le_mul_of_nonneg_right hB' (by positivity)).trans ?_)
    rw [← pow_add, Nat.add_mul]
    exact pow_le_pow_right₀ (by linarith) (by nlinarith)
  have hdeg := degree_gap_le_injective_int_image_gap h.deg (h.is_generated_restriction_image S hS)
    (h.is_generated_restriction_image P hP) (OrderHomClass.mono (h.e ι) hle)
    (restrictScalarsMatrix h.ω A) hinj hN hb'
  rw [h.restriction_embedding_rank, h.restriction_embedding_rank, Fintype.card_prod, Fintype.card_prod,
    ← mul_assoc 2, ← add_mul, h.mul_log_twice_nat_mul_basis_card, ← mul_sub,
    mul_assoc (Fintype.card h.D : ℝ), mul_left_comm (3 : ℝ)] at hdeg
  simp only [ArithmeticShukta.integerMatrixSubspaceImage] at hdeg
  rw [← h.embed_integral_matrix_image A S, ← h.embed_integral_matrix_image A P] at hdeg
  replace hdeg := div_le_div_of_nonneg_right hdeg h.basis_card_cast_pos.le
  have hn {κ : Type} [Fintype κ] (Y : h.W.M.Sub κ) :
      h.deg.deg ((h.e κ) Y) / Fintype.card h.D = h.normalizedLevelObjective Y := rfl
  simp only [sub_div, mul_div_cancel_left₀ _ h.basis_card_cast_pos.ne', hn] at hdeg
  have hpow : h.normalizedLevelObjective (P.map (toF A)) = h.normalizedLevelObjective P := by
    have hc : Fintype.card ι = Fintype.card (Fin (m + d)) := by simp [hcard]
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (toF (𝔽 := L) A).mulVecLin) (by simpa using hc)).mp hA
    obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
    dsimp only [P]
    rw [SubspaceSystem.Sub.matrix_map_pow_of_right_inverse hB]
    simp only [← PolynomialFiltrations.GradedSaturation.coordinate_product_const_eq_pow,
      h.field_degree_box_eq_sum _ (fun _ ↦ hW.word _), sum_const, Finset.card_univ, Fintype.card_fin, hcard, d]
  rw [h.field_degree_direct_sum _ _ hX hZ, h.field_degree_box_eq_sum U hU,
    LevelTransitionMatrices.sum_transition_step (fun v i ↦
      h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))),
    hpow, himage, hcard, Fintype.card_fin, hm] at hdeg
  let ℓ := log p
  let Λ := log (24 * (d : ℝ))
  let Δ := subspaceRank (W (n - 3)) - subspaceRank (W (n + 2))
  have hDelta : 0 ≤ Δ := sub_nonneg.2 (subspace_rank_mono (hW.anti (by omega)))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hEll0 : 0 ≤ ℓ := log_nonneg (by linarith)
  have hLog : 1 ≤ Λ := (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9])
  have hlog : log N = a * d * ℓ := by simp [hN', log_pow, a, ℓ]
  rw [hlog] at hdeg
  have hrS : subspaceRank S ≤ ((3 * d + 1 : ℕ) : ℝ) * subspaceRank (W (n - 3)) := by
    let R (t : ℤ) := ∑ v, ∑ i ∈ range (s v), subspaceRank ((E.z v).step ((t : ℝ) * s v - i))
    classical
    rw [subspace_rank_direct_sum, rank_coordinate_product_eq_sum]
    have hR (t : ℤ) (ht : n - 1 ≤ t) : R t ≤ d * subspaceRank (W (n - 3)) := by
      push_cast [d]
      rw [sum_mul]
      exact sum_le_sum fun v _ ↦ (sum_le_sum fun i hi ↦ subspace_rank_mono
        (LevelTransitionMatrices.added_node_step_mem_common_level E hW t (n - 3) (by omega) v (mem_range.mp hi))).trans_eq (by simp)
    have hbot : subspaceRank (commonLevelSubspace E s (n - 2) 1) ≤ subspaceRank (W (n - 3)) := by
      let v0 : Fin k := ⟨0, hk⟩
      refine (subspace_rank_mono (iInf_le _ v0)).trans ?_
      unfold nodeFrameSubspace
      rw [RankedSubspaceSystem.rank_matrix_map_of_trivial_kernel (PolynomialFiltrations.GradedMatrixCalculus.pullback_bot_of_det_ne (PolynomialFiltrations.homogeneous_substitution_det_ne_zero (E.det v0) 1)), rank_coordinate_product_eq_sum,
        Fin.sum_univ_one]
      apply subspace_rank_mono
      simpa [show n - 2 - 1 = n - 3 by omega] using hW.ge v0 (n - 2)
    have step (t : ℤ) (e : ℕ) :
        subspaceRank (commonLevelSubspace E s (t + 1) (e + d)) ≤
          subspaceRank (commonLevelSubspace E s t e) + R (t + 1) :=
      LevelTransitionMatrices.common_level_succ_rank_le E s t e
    have h1 := step (n - 1) (d + 1)
    have h2 := step (n - 2) 1
    rw [sub_add_cancel, show d + 1 + d = m by dsimp [m]; omega] at h1
    rw [show n - 2 + 1 = n - 1 by omega, add_comm 1 d] at h2
    simp only [U, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      LevelTransitionMatrices.sum_transition_step (fun v i ↦ subspaceRank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)))]
    change subspaceRank X + R (n + 1) ≤ _
    push_cast
    linarith only [h1, h2, hbot, hR n (by omega), hR (n - 1) le_rfl, hR (n + 1) (by omega)]
  have hrP := RankedSubspaceSystem.subspace_rank_pow_eq_card_mul (ι := ι) (W (n + 2))
  rw [hcard, hm] at hrP
  have hgap : subspaceRank S - subspaceRank P ≤ 4 * d * Δ := by
    have hOne : ((3 * d + 1 : ℕ) : ℝ) ≤ 4 * d := by push_cast; linarith
    change subspaceRank P = _ at hrP
    dsimp [Δ]
    nlinarith only [hrS, hrP, mul_nonneg (sub_nonneg.mpr hOne) hDelta]
  have hheight : (subspaceRank S - subspaceRank P) * (a * d * ℓ) ≤
      4 * a * (d : ℝ) ^ 2 * ℓ * Δ :=
    (mul_le_mul_of_nonneg_right hgap (by positivity)).trans_eq (by ring)
  have hc : 3 * d + 1 + 2 * (3 * d + 1) ≤ 12 * d := by omega
  have hsize : 3 * mulLogTwiceNat (3 * d + 1 + 2 * (3 * d + 1)) ≤ 36 * d * Λ :=
    (mul_le_mul_of_nonneg_left (monotone_log_size_bound hc) (by norm_num)).trans_eq
      (by unfold mulLogTwiceNat Λ; push_cast; ring_nf)
  have hsizeD : 3 * ((3 * d + 1 + 2 * (3 * d + 1) : ℕ) : ℝ) * logD ≤ 36 * logD * d * Λ := by
    calc _ ≤ 3 * (12 * (d : ℝ)) * (logD * Λ) := by
          gcongr
          · exact_mod_cast hc
          · exact le_mul_of_one_le_right hD hLog
         _ = _ := by ring
  have hpos1 : 0 ≤ (36 + 36 * logD) * (d : ℝ) ^ 2 * ℓ * Δ := by positivity
  have hpos2 : 0 ≤ 4 * a * d * Λ := by positivity
  dsimp only [X, m, p, ℓ, Λ, Δ, logD] at hdeg hheight hsize hsizeD hpos1 hpos2 ⊢
  push_cast at hdeg hsizeD ⊢
  linarith only [hdeg, hheight, hsize, hsizeD, hpos1, hpos2]

end LevelSubspaceEstimates
namespace AffineEvaluationDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

def move {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hgamma : γ.det = 1) (H' : ℕ) (hParameterLowerBound : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.integralNodeMatrices v * γ) i j : 𝓞 L) : L) ≤ H') : h.IntegralNumberFieldNodeFamily k where
  g v := toF (E.integralNodeMatrices v * γ)
  det v := by simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one, hgamma]
  pairwise_distinct_directions := by
    intro v w hvw
    have h1 := E.pairwise_distinct_directions hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, hgamma]
    simp only [E.cast, toF, Matrix.map_mul, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h1 hc ⊢
    grind
  z := E.z
  R := E.R
  int := E.int
  integralNodeMatrices v := E.integralNodeMatrices v * γ
  cast _ := rfl
  one v := by simp [E.one, hgamma]
  fin := E.fin
  H := H'
  one_le := hParameterLowerBound
  bound := hb

variable {h}

end AffineEvaluationDegrees
namespace AffineEvaluationDegrees

open Int in
/-- A primitive integer pair extends to the second column of a determinant-one integer matrix whose entries are bounded by its maximum absolute entry plus one. -/
theorem exists_bounded_det_one_with_column {a b : ℤ} (hab : IsCoprime a b) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ 0 1 = a ∧ γ 1 1 = b ∧ γ.det = 1 ∧
      ∀ i j, |γ i j| ≤ (max a.natAbs b.natAbs : ℕ) + 1 := by
  obtain ⟨u, w, huw⟩ := hab
  by_cases hb : b = 0
  · subst hb
    have hFirstConstraint : |a| = 1 := isUnit_iff_abs_eq.1 (.of_mul_eq_one_right u (by simpa using huw))
    refine ⟨!![0, a; -a, 0], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      grind
    simp_all
  · set u' := u % b
    set w' := w + u / b * a
    have hLocalDivisibility := mul_ediv_add_emod u b
    have hBezoutCombinationEqOne : u' * a + w' * b = 1 := by
      grind
    have hu0 := emod_nonneg u hb
    have hu1 : u' < |b| := by simpa using emod_lt u hb
    have hNonzeroSizeLowerBound : 1 ≤ |b| := one_le_abs hb
    have hw : |w'| ≤ |a| + 1 := by
      by_contra! hcon
      have e1 : |w' * b| = |1 - u' * a| := by grind
      have e2 : |1 - u' * a| ≤ 1 + |b| * |a| := (abs_sub _ _).trans (by rw [abs_one, abs_mul, abs_of_nonneg hu0]; gcongr)
      rw [abs_mul] at e1
      nlinarith
    refine ⟨!![w', a; -u', b], rfl, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linear_combination hBezoutCombinationEqOne
    · simp [Fin.forall_fin_two]
      grind

end AffineEvaluationDegrees
open MeasureTheory
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open NumberField

/-- Both integral affine evaluations and primitive integer evaluations satisfy the degree estimate for every sufficiently large constant. -/
theorem exists_integral_evaluation_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasIntegralEvaluationDegreeBound fieldConstant := by
  obtain ⟨c, hc⟩ := AffineEvaluationDegrees.exists_zero_eval_degree_bound h
  refine ⟨4 * max c 0, fun fieldConstant hC k E ↦ ?_⟩
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  let r : ℝ := (E.totalWindowRadius : ℝ) + 1
  have hr : 1 ≤ r := by simp [r]
  have transfer (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hgamma : γ.det = 1)
      {U : ℝ} (hEU : (E.H : ℝ) ≤ U) (hgammaU : ∀ i j, house (γ i j : L) ≤ 2 * U)
      {q : L × L} (hcol : ((γ 0 1 : L), (γ 1 1 : L)) = q) (hq : E.IsOffDivisor q) :
      h.numberFieldFiltrationDegree (E.evaluationFiber q) ≤ ∑ v, h.numberFieldFiltrationDegree (E.z v) +
        fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * U * r) := by
    have hU := hH.trans hEU
    let H' := ⌈4 * U ^ 2⌉₊
    have hH' : 0 < H' := by positivity
    have hb v i j : house ((E.integralNodeMatrices v * γ) i j : L) ≤ H' := by
      refine le_trans ?_ (Nat.le_ceil (4 * U ^ 2))
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      push_cast
      have entry (k : Fin 2) := (house_mul_le _ _).trans
        (mul_le_mul ((E.bound v i k).trans hEU) (hgammaU k j) (house_nonneg _) (by positivity))
      exact (house_add_le _ _).trans (by nlinarith only [entry 0, entry 1])
    let E' := AffineEvaluationDegrees.move h E γ hgamma H' hH' hb
    have h0 : E'.IsOffDivisor (0, 1) := ⟨by simp, fun v ↦ by
      simpa [← hcol, PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, E', E.cast,
        AffineEvaluationDegrees.move, toF, Matrix.mul_apply] using hq.2 v⟩
    have h1 : E'.evaluationFiber (0, 1) = E.evaluationFiber q := by
      rw [← E'.generated_fiber_eq_of_avoids_nodes h0, ← E.generated_fiber_eq_of_avoids_nodes hq,
        PolynomialFiltrations.generated_fiber_change_coordinates E.toDivisorFiltrationData E'.toDivisorFiltrationData
          (toF γ) (by simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, hgamma])
          (fun v ↦ by simp only [E', AffineEvaluationDegrees.move, E.cast, Matrix.map_mul]) rfl]
      simpa [toF] using congrArg E.toDivisorFiltrationData.divisorFiltration.evaluationFiber hcol
    have key := hc _ h0
    rw [h1] at key
    change h.numberFieldFiltrationDegree (E.evaluationFiber q) ≤
      ∑ v, h.numberFieldFiltrationDegree (E.z v) +
        c * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * H' * (E.totalWindowRadius + 1)) at key
    have hceil : (H' : ℝ) ≤ 4 * U ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hlim : 2 * (H' : ℝ) ≤ (2 * U) ^ 4 := by
      nlinarith only [hceil, one_le_pow₀ hU (n := 2), pow_le_pow_right₀ hU (by decide : 2 ≤ 4)]
    have hH'' : (1 : ℝ) ≤ H' := by exact_mod_cast hH'
    let a := Real.log (2 * H' * r)
    let b := Real.log (2 * U * r)
    have ha : 0 ≤ a := Real.log_nonneg (by bound)
    have hab : a ≤ 4 * b := by
      dsimp [a, b]
      rw [show 4 * Real.log (2 * U * r) = Real.log ((2 * U * r) ^ 4) by simp [Real.log_pow], mul_pow]
      exact Real.log_le_log (by positivity) (mul_le_mul hlim (le_self_pow₀ hr (by decide)) (by positivity) (by positivity))
    have hb0 : 0 ≤ b := by linarith
    have hcb : c * a ≤ fieldConstant * b := by
      calc _ ≤ max c 0 * (4 * b) := mul_le_mul (le_max_left ..) hab ha (by positivity)
           _ = 4 * max c 0 * b := by ring
           _ ≤ _ := by gcongr
    exact key.trans (by nlinarith only [mul_le_mul_of_nonneg_right hcb (sq_nonneg (E.totalWindowRadius : ℝ))])
  refine ⟨fun s hs ↦ ⟨AffineEvaluationDegrees.output_filtration_is_generated h E hs, ?_⟩,
    fun p hp hoff ↦ ⟨AffineEvaluationDegrees.output_filtration_is_generated h E hoff, ?_⟩⟩
  · let γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1]
    have hs0 := house_nonneg (s : L)
    refine transfer γ (by simp [γ]) (le_add_of_nonneg_right hs0) (fun i j ↦ ?_) (by simp [γ]) hs
    fin_cases i <;> fin_cases j <;>
      simp [γ, TransitionCoefficientHeights.field_house_one_eq,
        ModifiedNodeEvaluation.NodeEvaluationEstimates.NodeFactorProductHeights.field_house_zero_eq] <;> linarith
  · obtain ⟨A, ha, hb, hdet, hA⟩ := AffineEvaluationDegrees.exists_bounded_det_one_with_column hp
    let M := max p.1.natAbs p.2.natAbs
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast NodeDegreeTelescoping.one_le_max_natAbs_of_coprime hp
    let γ := A.map (Int.castRingHom (𝓞 L))
    let U := (E.H : ℝ) * M
    have hEU : (E.H : ℝ) ≤ U := by dsimp [U]; bound
    have hgamma : γ.det = 1 := (RingHom.map_det _ A).symm.trans (by simp [hdet])
    have hB : ∀ i j, house (γ i j : L) ≤ 2 * U := fun i j ↦ by
      have hh : house (γ i j : L) ≤ (M : ℝ) + 1 := by
        simp [γ]
        exact_mod_cast hA i j
      exact hh.trans (by dsimp [U]; nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hM)])
    change _ ≤ _ + fieldConstant * (E.totalWindowRadius : ℝ)^2 * (Real.log (2 * E.H * r) + Real.log (M : ℝ))
    rw [← Real.log_mul (by positivity) (by positivity),
      show 2 * E.H * r * (M : ℝ) = 2 * U * r by dsimp [U]; ring]
    exact transfer γ hgamma hEU hB (by simp [γ, ha, hb]) hoff

private theorem sum_integral_window_blocks {y : h.W.M.F} {N : ℕ}
    (hf : h.IsFinitelyGeneratedFiltration y) (hy : IsBoundedIntegralFiltration y N)
    (a : ℤ) (b T : ℕ) (ha : a ≤ -(N : ℤ) + 1) (hb : (N : ℤ) + 1 ≤ a + (T * b : ℕ)) :
    ∑ t ∈ range T, ∑ i ∈ range b, h.normalizedLevelObjective (y.step ((a + t * b + i : ℤ) : ℝ)) =
      -h.numberFieldFiltrationDegree y := open LevelSubspaceEstimates in by
  let g (i : ℤ) := h.normalizedLevelObjective (y.step i)
  rw [integral_filtration_degree_eq_neg_sum hf hy, neg_neg]
  change (∑ t ∈ range T, ∑ i ∈ range b, g (a + t * b + i)) = ∑ i ∈ Finset.Ioc (-(N : ℤ)) N, g i
  rw [sum_blocks_eq_sum_range, sum_range_add_eq_sum_Ico, int_Ioc_symm_eq_Ico]
  exact (sum_Ico_eq_wider_of_zero_outside g ha hb (field_step_degree_eq_zero_outside hy)).symm

theorem exists_uniform_level_subspace_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasLevelSubspaceDegreeBound fieldConstant := open LevelSubspaceEstimates in by
  classical
  obtain ⟨cF, hcF, hG⟩ := exists_degree_prefix_tail_bound (h := h)
  obtain ⟨levelTransitionErrorConstant, hcR, hR⟩ := exists_level_transition_degree_bound (h := h)
  refine ⟨5 * levelTransitionErrorConstant + 8 * cF + 1, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro k E hk hOff s W hW m hm
  set sg := ∑ v, s v
  have hTotalWeightGeOne : 1 ≤ sg := (hW.pos ⟨0, hk⟩).trans (single_le_sum (by simp) (mem_univ _))
  set F := E.evaluationFiber (0, 1)
  have hPrependLiftShearMatched : IsBoundedIntegralFiltration F (m * sg) := zero_evaluation_support_of_node_scales E hOff hm
  set g : ℤ → ℝ := fun j ↦ h.normalizedLevelObjective (F.step (j : ℝ))
  set a : ℤ → ℝ := fun n ↦ h.normalizedLevelObjective (commonLevelSubspace E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n ↦ h.normalizedLevelObjective (commonLevelSubspace E s n (2 * sg + 1))
  set Z : ℤ → ℝ := fun n ↦
    ∑ v, ∑ i ∈ range (s v), h.normalizedLevelObjective ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with integerNodeProjectiveConv
  set w : ℤ → ℝ := fun j ↦ subspaceRank (W j)
  have heval (t : ℕ) {e : ℕ} (he : 2 * sg + 1 ≤ e) :
      (commonLevelSubspace E s ((↑(m + 3 : ℕ) : ℤ) - t) e).map (homogeneousEvaluationMatrix ((0 : L), 1) e) =
        F.step ((((↑(m + 3 : ℕ) : ℤ) - t) * sg - e + 1 : ℤ) : ℝ) := by
    have hN (v) := (hm v).mono (Nat.mul_le_mul_right _ (show m ≤ m + 3 by omega))
    induction t generalizing e with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
      convert (RescaledNodeRadii.zero_eval_step_eq_common_level_image E hOff s (m + 3) hN j).symm using 3
      · simp
      · dsimp [sg]; push_cast; ring
    | succ t ih =>
      have := LevelEvaluationStability.zero_eval_common_level_succ_eq E hOff hW ((↑(m + 3 : ℕ) : ℤ) - (t + 1 : ℕ)) he
      grind
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2
  set L2 := Real.log (2 * E.H)
  set logTwentyFourWidth := Real.log (24 * (sg : ℝ))
  have hSlotActiveIffSource : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = ((m + 3 : ℕ) : ℤ) - t := ⟨(((m + 3 : ℕ) : ℤ) - n).toNat, by omega⟩
    have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (is_generated_common_level_subspace E s (((m + 3 : ℕ) : ℤ) - t) (3 * sg + 1))
    rw [monomial_tail_common_level_eq E hOff s _ (e := 3 * sg + 1) (i := sg) (by omega), show 3 * sg + 1 - sg = 2 * sg + 1 by omega] at key
    refine key.trans_eq (congrArg (· + _) (sum_congr rfl fun i hi ↦ ?_))
    rw [mem_range] at hi
    simp only [g, F, localAssociatedGradedSubspace, monomial_tail_common_level_eq E hOff s _ (e := 3 * sg + 1) (i := i) (by omega), to_field_tensor_functional_zero, heval t (e := 3 * sg + 1 - i) (by omega)]
    congr 3
    grind
  let T := 2 * m + 3
  let n (t : ℕ) : ℤ := -(m : ℤ) + t
  let Δ := ∑ t ∈ range T, (w (n t - 3) - w (n t + 2))
  have hFlat : ∑ t ∈ range (T + 1), ∑ i ∈ range sg, g ((n t - 3) * sg + i) =
      -h.numberFieldFiltrationDegree F := by
    have eq (t : ℕ) (i : ℕ) : (n t - 3) * sg + i = (-((m : ℤ) + 3) * sg + t * sg + i) := by
      dsimp [n]; ring
    simp_rw [eq]
    apply sum_integral_window_blocks h (zero_evaluation_finitely_generated E hOff) hPrependLiftShearMatched
    · push_cast; nlinarith
    · dsimp [T]; nlinarith
  have hNode : ∑ t ∈ range T, Z (n t) = -∑ v, h.numberFieldFiltrationDegree (E.z v) := by
    simp only [integerNodeProjectiveConv]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    let z (x : ℤ) := h.normalizedLevelObjective ((E.z v).step (x : ℝ))
    change (∑ t ∈ range T, ∑ i ∈ range (s v), z ((n t + 1) * s v - i)) = _
    have eq (t : ℕ) : ∑ i ∈ range (s v), z ((n t + 1) * s v - i) =
        ∑ i ∈ range (s v), z (-(m : ℤ) * s v + 1 + t * s v + i) := by
      rw [← Finset.sum_range_reflect (fun i : ℕ ↦ z (-(m : ℤ) * s v + 1 + t * s v + i))]
      refine sum_congr rfl fun i hi ↦ congrArg z ?_
      rw [mem_range] at hi
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      dsimp [n]
      ring
    simp_rw [eq]
    apply sum_integral_window_blocks h (E.fin v) (hm v)
    · push_cast; ring_nf; rfl
    · dsimp [T]; nlinarith
  have hp := sum_le_sum fun t (ht : t ∈ range (T + 1)) ↦ hSlotActiveIffSource (n t) (by
    rw [mem_range] at ht
    dsimp [T] at ht
    dsimp [n]
    omega)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hFlat] at hp
  have hq := sum_le_sum fun t (_ : t ∈ range T) ↦ hR hk E hOff hW (n t)
  change (∑ t ∈ range T, (b (n t) + Z (n t) -
    levelTransitionErrorConstant * (sg : ℝ)^2 * L2 * (w (n t - 3) - w (n t + 2)) -
    levelTransitionErrorConstant * sg * logTwentyFourWidth)) ≤ ∑ t ∈ range T, a (n t + 1) at hq
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hq
  rw [hNode] at hq
  have ha0 : a (n 0) = 0 := by
    simp [n, ha, common_level_subspace_neg_radius_top E hm, h.field_degree_top_eq_zero]
  have hb0 := h.field_degree_nonpos_of_generated _ (is_generated_common_level_subspace E s (n T) (2 * sg + 1))
  change b (n T) ≤ 0 at hb0
  rw [Finset.sum_range_succ' (fun t ↦ a (n t)), Finset.sum_range_succ (fun t ↦ b (n t)), ha0, add_zero] at hp
  have hn (t : ℕ) : n (t + 1) = n t + 1 := by simp [n, add_assoc]
  simp only [hn] at hp
  have hDelta : Δ ≤ 5 := by
    have ht := sum_five_shift_sub_le_five w (fun _ ↦ RankedSubspaceSystem.subspace_rank_nonneg _)
      (fun _ ↦ unit_subspace_rank_le_one _) (-(m : ℤ) - 3) T
    convert ht using 2 with t
    dsimp [n]
    ring_nf
  have hL2 : 0 ≤ L2 := Real.log_nonneg (by have := E.one_le; norm_cast; omega)
  have hLog : 0 ≤ logTwentyFourWidth := by bound
  have hErrDelta := mul_le_mul_of_nonneg_left hDelta
    (show 0 ≤ levelTransitionErrorConstant * (sg : ℝ)^2 * L2 by positivity)
  have hcR' : 5 * levelTransitionErrorConstant ≤ fieldConstant := by linarith
  have hErrDelta' := mul_le_mul_of_nonneg_right hcR' (show 0 ≤ (sg : ℝ)^2 * L2 by positivity)
  have hc1 := level_cut_dimension_log_le hTotalWeightGeOne
  have hErr : (T + 1 : ℕ) * (cF * c1) + T * (levelTransitionErrorConstant * sg * logTwentyFourWidth) ≤
      fieldConstant * (m + 2) * sg * logTwentyFourWidth := by
    calc _ ≤ (T + 1 : ℕ) * (cF * (4 * sg * logTwentyFourWidth)) +
            (T + 1 : ℕ) * (levelTransitionErrorConstant * sg * logTwentyFourWidth) := by
           gcongr
           omega
         _ = (8 * cF + 2 * levelTransitionErrorConstant) * (m + 2) * sg * logTwentyFourWidth := by
           dsimp [T]; push_cast; ring
         _ ≤ _ := by gcongr; linarith
  change _ ≤ _ + fieldConstant * (sg : ℝ) ^ 2 * L2 + fieldConstant * (m + 2) * sg * logTwentyFourWidth
  simp only [Δ, sum_sub_distrib] at hErrDelta
  linarith only [hp, hq, hb0, hErrDelta, hErrDelta', hErr]

end NumberFieldLocalShuktaData

open Shukta
namespace LocalKernelDefectBounds

end LocalKernelDefectBounds
open MeasureTheory
open Shukta MetricCone CompleteCAT0Space DigitFiltrations PolynomialFiltrations
namespace ShearNodeDegreeBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L) {k} (E : h.IntegralNumberFieldNodeFamily k)

/-- The sum of the defects of the truncated node families is bounded by the defect of the modified node family. -/
theorem sum_level_defects_le_node_defect : ∑ j ∈ range (2 * E.totalWindowRadius), (E.saturatedDivisorFamily (j + 1)).degreeDefect ≤ E.divisorFiltration.degreeDefect := by
  let f (a : ℝ) := (E.divisorFiltration.step a).degreeDefect
  let s (j : ℕ) := Set.Ioc ((E.totalWindowRadius : ℝ) - j - 1) (E.totalWindowRadius - j)
  have hint := FractionalDegreeApproximation.integrable_finite_filtration_degree E.divisorFiltration
  have he (j : ℕ) : ∫ a in s j, f a = (E.saturatedDivisorFamily (j + 1)).degreeDefect := by
    rw [setIntegral_congr_fun (s := s j) (f := f) measurableSet_Ioc (g := fun _ ↦ (E.saturatedDivisorFamily (j + 1)).degreeDefect)
      (fun a ha ↦ congrArg (fun n ↦ (E.saturatedDivisorFamily n).degreeDefect)
        (by
          have hc : ⌈a⌉ = (E.totalWindowRadius : ℤ) - j := by
            rw [Int.ceil_eq_iff]
            simpa [s] using ha
          grind [DivisorFiltrationData.signedRelRank]))]
    simp [s, Real.volume_real_Ioc]
  have hs : Antitone fun j : ℕ ↦ (E.totalWindowRadius : ℝ) - j := fun _ _ h ↦ sub_le_sub_left (by exact_mod_cast h) _
  have hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j) := by
    simpa only [s, Function.onFun, Nat.succ_eq_succ, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
      using hs.pairwise_disjoint_on_Ioc_succ
  simp_rw [← he]
  rw [← integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) (fun _ _ _ _ h ↦ hdisj h)
    (fun _ _ ↦ hint.integrableOn)]
  exact setIntegral_le_integral hint (.of_forall fun _ ↦ SaturatedGradedFamily.degree_defect_nonneg _)

theorem local_size_eq (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) v :
    E.g v = !![1, ((v : ℕ) : L); 0, 1] := by
  rw [E.cast v, hg v]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF]

theorem shear_nat_point_avoids_nodes (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.IsOffDivisor ((Q : L), 1) := by
  refine ⟨by simp, fun v ↦ ?_⟩
  simp [DivisorFiltrationData.windowLogLinearForm, local_size_eq h E hg]
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

end ShearNodeDegreeBounds
end ShuktaAnalysis.Field
end
end
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field
open Shukta
namespace AffineEvaluationKernels
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

private theorem isOffDivisor_neg {k} (E : h.IntegralNumberFieldNodeFamily k) {p : L × L}
    (hp : E.IsOffDivisor p) : E.IsOffDivisor (-p.1, -p.2) :=
  ⟨fun hv ↦ hp.1 (by simpa [Prod.ext_iff] using hv), fun v ↦ by
    simpa only [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, mul_neg, ← neg_add, neg_ne_zero] using hp.2 v⟩

end AffineEvaluationKernels
open Shukta Shukta.PolynomialFiltrations
namespace ShearSaturationDefects
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem partial_saturation_mono_multiset {K} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) (e : ℕ)
    {m m'} (hm : m ≤ m') : partialSaturationSubspace D e m e ≤ partialSaturationSubspace D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (partial_saturation_le_cons D (by omega) a)

/-- Evaluation at the positive integer point has the same image on a partial saturation as on the original node constraint subspace. -/
theorem partial_saturation_shear_eval_image_eq {h : NumberFieldLocalShuktaData L} {k : ℕ}
    (E : h.IntegralNumberFieldNodeFamily k) {p : L × L} (hp : E.IsOffDivisor p)
    {e : ℕ} (he : e ≤ 2 * E.totalWindowRadius + 1) {m} (hm : m ≤ saturationNodeMultiset E.toDivisorFiltrationData) :
    (partialSaturationSubspace E.toDivisorFiltrationData e m e).map (homogeneousEvaluationMatrix p e) =
      (E.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix p e) := by
  refine le_antisymm ?_ ?_
  · rw [← E.divisor_generated_eval_off_divisor e hp, E.divisor_generated_eval_eq_diagonal e hp.1,
      ← partial_saturation_full_eq_saturated E.toDivisorFiltrationData he]
    exact subspace_map_mono _ (partial_saturation_mono_multiset E.toDivisorFiltrationData e hm)
  · rw [← partial_saturation_empty_eq_constraint]
    exact subspace_map_mono _ (partial_saturation_mono_multiset _ e (Multiset.zero_le m))


private theorem restricted_linear_factor_split (Q e : ℕ) :
    ∃ B : Matrix (Fin e × h.D) (Fin (e + 1) × h.D) ℤ,
      B * restrictScalarsMatrix h.ω (linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e) = 1 := by
  refine ⟨restrictScalarsMatrix h.ω (alphaScaledLeftInverse (1 : 𝓞 L) (-(Q : 𝓞 L)) e), ?_⟩
  rw [← restrict_scalars_matrix_mul, linear_mul_alpha_left_inverse_mul,
    one_pow, one_smul, restrict_scalars_matrix_one]

/-- The partial saturation rank gain splits into nonnegative node weights whose valuation-weighted sum bounds the decrease of each local evaluation defect. -/
theorem exists_padic_defect_weights_of_saturation {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.totalWindowRadius + 1) :
    let P (m : Multiset (Fin k)) := h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) m (d + 1))
    let C := h.e _ (E.divisorConstrainedLevel (d + 1))
    let ev := restrictScalarsMatrix h.ω (homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))
    ∀ m : Multiset (Fin k), m ≤ saturationNodeMultiset E.toDivisorFiltrationData →
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = subspaceRank (P m) - subspaceRank C ∧
      ∀ ℓ : Nat.Primes, h.A.localMatrixDefectENNReal ℓ ev (P m) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.localMatrixDefectENNReal ℓ ev C := by
  intro P C ev m hm
  classical
  have hp := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ ↦ le_rfl, ?_, fun ℓ ↦ ?_⟩ <;> simp [P, C, partial_saturation_empty_eq_constraint]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, htau⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    set Δ := subspaceRank (P (v ::ₘ m)) - subspaceRank (P m)
    have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by simp
    have hle : P m ≤ P (v ::ₘ m) := OrderHomClass.mono (h.e _)
      (partial_saturation_le_cons E.toDivisorFiltrationData (by omega) v)
    have hDelta : 0 ≤ Δ := sub_nonneg.mpr (subspace_rank_mono hle)
    refine ⟨fun w ↦ (if w = v then Δ else 0) + c w, fun w ↦ ?_, ?_, fun ℓ ↦ ?_⟩
    · grind
    · simp [Δ, sum_add_distrib, hcs]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    refine (add_le_add le_rfl ENNReal.ofReal_add_le).trans ?_
    rw [← add_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (add_le_add ?_ le_rfl).trans (htau ℓ)
    obtain ⟨B, hB⟩ := restricted_linear_factor_split h Q d
    let l := restrictScalarsMatrix h.ω (linearPolynomialMulMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d)
    let l' := restrictScalarsMatrix h.ω (linearPolynomialMulMatrix (0 : 𝓞 L) 1 d)
    let u : ℤ := Q + (v : ℕ)
    have hu : u ≠ 0 := by omega
    have hX : l - u • l' = restrictScalarsMatrix h.ω (linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
      let R : Matrix (Fin (d + 1)) (Fin d) (𝓞 L) →+ _ :=
        AddMonoidHom.mk' _ (restrict_scalars_matrix_add h.ω)
      change R _ - u • R _ = R _
      rw [← map_zsmul, ← map_sub]
      congr 1
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, linearPolynomialMulMatrix]
      split_ifs <;> push_cast <;> simp [zsmul_eq_mul, u] <;> ring
    have hs : B * (l - u • l') = 1 := by rwa [hX]
    let S := P m
    let S' := P (v ::ₘ m)
    let K := h.e _ (partialSaturationSubspace E.toDivisorFiltrationData (d + 1) (v ::ₘ m) d)
    have hImageSetIdentity : S.map (castIntMatrix ℚ ev) = S'.map (castIntMatrix ℚ ev) := by
      change ArithmeticShukta.integerMatrixSubspaceImage ev S = ArithmeticShukta.integerMatrixSubspaceImage ev S'
      simp only [S, S', P, ev, ArithmeticShukta.integerMatrixSubspaceImage, ← h.toExt.embed_integral_matrix_image]
      simp only [toF, homogeneous_evaluation_matrix_map, map_natCast, map_one]
      rw [partial_saturation_shear_eval_image_eq E hp hd ((Multiset.le_cons_self m v).trans hm),
        partial_saturation_shear_eval_image_eq E hp hd hm]
    have hKernelCondition : ArithmeticShukta.integerMatrixKernelPart ev S' = ArithmeticShukta.integerMatrixSubspaceImage (l - u • l') K := by
      rw [hX]
      simp only [S', P, K, ev, ArithmeticShukta.integerMatrixSubspaceImage, ← h.toExt.embed_integral_matrix_image]
      simp [toF, linear_polynomial_mul_matrix_map]
      change _ ⊓ pullbackTensorValuation (castIntMatrix ℚ _) ⊥ = _
      rw [show castIntMatrix ℚ (restrictScalarsMatrix h.ω _) = restrictScalarsMatrix h.b (toF _) from (restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq _).symm]
      simp only [toF, homogeneous_evaluation_matrix_map, map_natCast, map_one]
      rw [← map_bot (h.e Unit), ← h.restriction_embedding_comap, ← map_inf,
        pullback_bot_homogeneous_evaluation hp.1 d,
        ← (partial_saturation_pullback_transverse E.toDivisorFiltrationData (α := (1 : L)) (β := -(Q : L)) (AffineEvaluationKernels.isOffDivisor_neg h E hp) hcard), SubspaceSystem.Sub.map_pullback_eq_range_inf, inf_comm]
    have hl : ArithmeticShukta.integerMatrixSubspaceImage l K ≤ S := by
      simp only [S, P, l, K, ArithmeticShukta.integerMatrixSubspaceImage, ← h.toExt.embed_integral_matrix_image,
        toF, linear_polynomial_mul_matrix_map]
      apply OrderHomClass.mono (h.e _)
      rw [partial_saturation_cons_eq_pullback E.toDivisorFiltrationData (d + 1) v m d, ShearNodeDegreeBounds.local_size_eq h E hg]
      exact SubspaceSystem.Sub.matrix_map_comap_le _ _
    have hl' : ArithmeticShukta.integerMatrixSubspaceImage l' K ≤ S' := by
      simp only [S', P, l', K, ArithmeticShukta.integerMatrixSubspaceImage, ← h.toExt.embed_integral_matrix_image,
        toF, linear_polynomial_mul_matrix_map]
      exact OrderHomClass.mono (h.e _) (partial_saturation_map_linear_le E.toDivisorFiltrationData hcard 0 1)
    let A := h.A
    change A.localMatrixDefectENNReal ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (subspaceRank S' - subspaceRank S) ≤ A.localMatrixDefectENNReal ℓ ev S
    let T := (A.pl ℓ).T
    set X := A.localSubspaceOrderHom ℓ S'
    set Y := A.localSubspaceOrderHom ℓ S
    let q : ℝ := padicValInt ℓ u
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hX := A.local_image_pure_and_rank_eq ℓ S'
    have hY := A.local_image_pure_and_rank_eq ℓ S
    have hYX : Y ≤ X := (A.localSubspaceOrderHom ℓ).monotone hle
    have hKernel : X ⊓ pullbackTensorValuation ev ⊥ = (A.localSubspaceOrderHom ℓ K).map (l - u • l') := by
      rw [← ArithmeticShukta.loc_int_kernel_part_eq, hKernelCondition, ArithmeticShukta.loc_int_image_of_left_inv ℓ hs]
    have h1 := (A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone hl)
    have h2 := (A.local_matrix_image_le ℓ _ _).trans ((A.localSubspaceOrderHom ℓ).monotone hl')
    have hC : (A.localSubspaceOrderHom ℓ K).map l' ∈ T.C (Fin (d + 1) × h.D) := T.map_mem_closed _ _
      (A.local_image_pure_and_rank_eq ℓ K).1.1
    have hK : X ⊓ pullbackTensorValuation ev ⊥ ≤ Y ⊔ T.approx_tensor_pow q X := by
      rw [hKernel, sub_eq_add_neg, ← neg_smul]
      refine (FiniteJetPairings.matrix_map_add_le_sup _ _ _).trans (sup_le_sup h1 ?_)
      rw [← Matrix.one_mul l', ← Matrix.smul_mul, ← subspace_map_map_eq_mul,
        A.local_scalar_map_eq_valuation_shift ℓ _ hC _ (neg_ne_zero.2 hu), show padicValInt ℓ (-u) = padicValInt ℓ u by simp [padicValInt]]
      exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ hC hX.1.1).2 h2
    have hNormEstimate : ENNReal.ofReal (q * (subspaceRank S' - subspaceRank S)) ≤ T.rel (X.map ev) (Y.map ev) := by
      rw [← hX.2, ← hY.2, RelativeRankSubspaceSystem.rel_map_map_eq_rel_sup_inf_kernel T.toRelativeRankSubspaceSystem ev hYX]
      refine le_trans ?_ (T.toRelativeRankSubspaceSystem.rel_le_rel_of_right_ge X (sup_le le_sup_left hK))
      have hqo : 0 ≤ q * T.endomorphismRank Y := mul_nonneg hq0 ENNReal.toReal_nonneg
      rw [mul_sub, ENNReal.ofReal_sub _ hqo]
      exact tsub_le_iff_right.2 (by
        rw [← FiniteJetPairings.rel_truncation_add_rel_eq_rank_mul hX.1 hYX hq0,
          ← T.toRelativeRankSubspaceSystem.rel_eq_rel_inf_right Y (T.approx_tensor_pow q (T.o.pow (Fin (d + 1) × h.D))), hY.1.2.2 q hq0, hY.1.rel_shift_closed_eq hq0])
    have hB : X.map ev ≤ A.localSubspaceOrderHom ℓ (S.map (castIntMatrix ℚ ev)) := by
      simpa [X, ← hImageSetIdentity] using A.local_matrix_image_le ℓ ev S'
    have hm := subspace_map_mono ev hYX
    unfold ArithmeticShukta.localMatrixDefectENNReal
    rw [← hImageSetIdentity]
    have hch := T.toRelativeRankSubspaceSystem.rel_eq_sup_add_inf_fixed (hm.trans hB) (X.map ev)
    rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
    rw [hch]
    exact add_le_add le_rfl (by simpa [q] using hNormEstimate)

/-- The normalized logarithmic evaluation defect bounds the saturation rank gain times the logarithm of the positive integer evaluation point. -/
theorem log_q_mul_saturation_rank_gain_le {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (hePos : 1 ≤ e) (he : e ≤ 2 * E.totalWindowRadius) :
    Real.log Q * (subspaceRank (E.divisorGeneratedFamily e e) - subspaceRank (E.divisorConstrainedLevel e)) ≤
      h.A.matrixDefectLogSum (restrictScalarsMatrix h.ω (homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.divisorConstrainedLevel e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := by simpa
  have hd : d + 1 ≤ 2 * E.totalWindowRadius + 1 := by omega
  obtain ⟨c, hc0, hcs, htau⟩ := exists_padic_defect_weights_of_saturation h E hg hQ hd _ le_rfl
  dsimp only at hcs
  rw [partial_saturation_full_eq_saturated E.toDivisorFiltrationData hd, h.restriction_embedding_rank, h.restriction_embedding_rank] at hcs
  have hE := h.deg.summable (restrictScalarsMatrix h.ω (homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ (h.is_generated_restriction_image _ (NodeCoefficientCuts.node_subspace_is_generated h E (d + 1)))
  have h1 := fun ℓ ↦ (ENNReal.ofReal_le_iff_le_toReal (ArithmeticShukta.localMatrixDefect_ne_top_of_logSum ℓ hE)).1 (le_trans le_add_self (htau ℓ))
  let u (v : Fin k) : ℤ := (Q : ℤ) + (v : ℕ)
  have hu (v) : Real.log Q ≤ Real.log |(u v : ℝ)| :=
    Real.log_le_log (by positivity) ((show (Q : ℝ) ≤ (u v : ℝ) by simp [u]).trans (le_abs_self _))
  have hs := hasSum_sum (s := univ) fun (v : Fin k) _ ↦ (hasSum_log_mul_padicValInt (u v)).mul_right (c v)
  rw [le_div_iff₀ h.basis_card_cast_pos]
  calc _ = ∑ v, Real.log Q * c v := by rw [← mul_sum, hcs]; ring
       _ ≤ ∑ v, Real.log |(u v : ℝ)| * c v := sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hu v) (hc0 v)
       _ = _ := hs.tsum_eq.symm
       _ ≤ _ := Summable.tsum_le_tsum (fun ℓ ↦ by
         simpa only [mul_sum, mul_assoc, ArithmeticShukta.localMatrixDefectReal_eq_toReal] using mul_le_mul_of_nonneg_left (h1 ℓ) (Real.log_natCast_nonneg (ℓ : ℕ)))
         hs.summable (ArithmeticShukta.summable_log_mul_localMatrixDefect hE)


end ShearSaturationDefects
open Shukta
namespace LinearFactorLeftInverse

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Fintype in
/-- Multiplication by the affine vanishing factor decreases the degree by the rank times the logarithm of the evaluation point, up to a dimension-log error. -/
theorem exists_linear_factor_degree_drop : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.IsGeneratedSubspace S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.normalizedLevelObjective (S.map (linearPolynomialMulMatrix (1 : L) (-(Q : L)) e)) ≤
      h.normalizedLevelObjective S - subspaceRank S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have hd := h.basis_card_cast_pos
  have hEvaluationScalePos : (0 : ℝ) < 1 / (Q : ℝ) := by simpa
  let m := linearPolynomialMulMatrix (1 : L) (-(Q : L)) e
  let A := linearPolynomialMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e
  obtain ⟨sZ, hsplit⟩ := ShearSaturationDefects.restricted_linear_factor_split h Q e
  change sZ * restrictScalarsMatrix h.ω A = 1 at hsplit
  let M := restrictScalarsMatrix h.b m
  have hcast : M = castIntMatrix ℚ (restrictScalarsMatrix h.ω A) := by
    change _ = (restrictScalarsMatrix h.ω A).map Int.cast
    rw [← restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]
    simp [M, m, A, toF, linear_polynomial_mul_matrix_map]
  let q : ℚ := -(Q : ℚ)
  let U := (q ^ e)⁻¹ • betaScaledLeftInverse (1 : ℚ) q e
  let T := restrictScalarsMatrix h.b (U.map (algebraMap ℚ L))
  have hq : q ≠ 0 := by simpa [q] using (show Q ≠ 0 by omega)
  have hU : U * linearPolynomialMulMatrix 1 q e = 1 := by
    simp [U, Matrix.smul_mul, linear_mul_beta_left_inverse_mul, smul_smul, hq]
  have hMatrixOrScaleLowerRelation : T * M = 1 := by
    have hm' : m = (linearPolynomialMulMatrix 1 q e).map (algebraMap ℚ L) := by
      simp [m, q, linear_polynomial_mul_matrix_map]
    simp only [M, T, hm', ← restrict_scalars_matrix_mul, ← Matrix.map_mul, hU,
      Matrix.map_one _ (map_zero _) (map_one _), restrict_scalars_matrix_one]
  have hEntryOrPresentationBound : HasBoundedRatMatrixEntries T (1 / (Q : ℝ)) := by
    intro p r
    change |(h.b.repr (algebraMap ℚ L (U p.1 r.1) * h.b r.2) p.2 : ℝ)| ≤ _
    rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    simp only [U, Matrix.smul_apply, smul_eq_mul, betaScaledLeftInverse]
    split_ifs <;> simp [q, abs_mul, abs_inv, abs_pow]
    rw [mul_comm, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast hQ) (by have := p.1.isLt; omega)
  have hw1 := h.is_generated_restriction_image S hS
  have hmul := h.deg.rat_degree_defect_comp_with_kernel hw1 T M
  rw [hMatrixOrScaleLowerRelation, subspace_pullback_one, inf_bot_eq, h.deg.rat_degree_defect_one hw1,
    h.deg.rat_degree_defect_zero_of_image_bot ArithmeticShukta.isGeneratedSubspace_bot (SubspaceSystem.Sub.subspace_map_bot M)] at hmul
  rw [hcast, h.deg.rat_degree_defect_int_cast hw1,
    HasRoutingSizeBound.defect_eq_comap_add_map_split h.deg hsplit] at hmul
  simp only [ArithmeticShukta.integerMatrixSubspaceImage, ← hcast, zero_add] at hmul
  have hle := h.deg.rat_degree_defect_le_of_entry_bound (ArithmeticShukta.isGeneratedSubspace_map M hw1) hEvaluationScalePos hEntryOrPresentationBound
  rw [subspace_map_map_eq_mul, hMatrixOrScaleLowerRelation, subspace_map_one, h.restriction_embedding_rank] at hle
  simp only [card_prod, card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  unfold Ext.normalizedLevelObjective
  rw [h.e_map m S, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  change 0 = h.deg.deg ((h.e (Fin e)) S) - h.deg.deg (SubspaceSystem.Sub.map M ((h.e (Fin e)) S)) + _ at hmul
  linarith [show 2 * mulLogTwiceNat ((e + 1) * card h.D + e * card h.D) ≤ card h.D * (4 * ((e : ℝ) + 1) * Real.log (4 * card h.D * ((e : ℝ) + 1))) from
    (mul_le_mul_of_nonneg_left (monotone_log_size_bound (by nlinarith : (e + 1) * card h.D + e * card h.D ≤ 2 * card h.D * (e + 1))) (by norm_num)).trans_eq (by unfold mulLogTwiceNat; push_cast; ring_nf)]

end LinearFactorLeftInverse
namespace ShearEvaluationStepDegrees
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

private theorem log_le_two_mul_log {x y : ℝ} (hx : 0 < x) (hy : 2 ≤ y)
    (h : x ≤ 2 * y) : Real.log x ≤ 2 * Real.log y := by
  rw [← show Real.log (y ^ 2) = 2 * Real.log y by simp [Real.log_pow]]
  apply Real.log_le_log hx
  nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y - 2 by linarith)]

open Real in
/-- Each shear evaluation step has degree bounded below by the successive node degree difference minus the rank defect logarithm and a uniform error. -/
theorem exists_shear_step_degree_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralNumberFieldNodeFamily k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.totalWindowRadius →
    h.normalizedLevelObjective (E.divisorConstrainedLevel (j + 1)) - h.normalizedLevelObjective (E.divisorConstrainedLevel j) - log Q * (E.toDivisorFiltrationData.saturatedDivisorFamily (j + 1)).degreeDefect -
        c * ((E.totalWindowRadius : ℝ) + 1) * log (4 * Fintype.card h.D * ((E.totalWindowRadius : ℝ) + 1)) ≤
      h.normalizedLevelObjective ((E.evaluationFiber ((Q : L), 1)).step ((E.totalWindowRadius : ℝ) - j)) := by
  obtain ⟨hSpectralSequenceData, hChosenConstantNonneg, hLocalDivisibility⟩ := LinearFactorLeftInverse.exists_linear_factor_degree_drop h
  obtain ⟨fieldConstant, data_const_le_T, hnorm⟩ := TraceCoordinateBounds.exists_restrict_scalars_house_bound h
  have hLogMatrixConstantNonneg := log_nonneg data_const_le_T
  refine ⟨log fieldConstant + 4 + 4 * hSpectralSequenceData, by positivity, fun {k} E {Q} hQ hg {j} hj ↦ ?_⟩
  have hp := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  have hvol := h.field_degree_matrix_defect_le (E.divisorConstrainedLevel (j + 1)) (NodeCoefficientCuts.node_subspace_is_generated h E (j + 1)) _ (by positivity) (hnorm (homogeneousEvaluationMatrix ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)) ((Q : ℝ) ^ j) fun u i ↦ by
    have hi := Nat.lt_succ_iff.1 i.2
    have hQ' : NumberField.house (Q : L) = Q := mod_cast NumberField.house_intCast (K := L) (Q : ℤ)
    simp [homogeneousEvaluationMatrix, one_pow]
    rw [NumberField.house_pow, hQ']
    bound)
  have hRank := LevelSubspaceEstimates.unit_subspace_rank_le_one ((E.divisorConstrainedLevel (j + 1)).map (homogeneousEvaluationMatrix ((Q : L), 1) (j + 1)))
  simp only [toF, homogeneous_evaluation_matrix_map, map_natCast, map_one] at hvol
  rw [pullback_bot_homogeneous_evaluation hp.1 j, inf_comm, ← SubspaceSystem.Sub.map_pullback_eq_range_inf,
    E.divisor_level_comap_off_divisor (AffineEvaluationKernels.isOffDivisor_neg h E hp) j, log_mul (by linarith) (by positivity), log_pow] at hvol
  rw [← E.divisor_generated_eval_off_divisor (j + 1) hp,
    (E.saturatedDivisorFamily (j + 1)).rank_evaluation_fiber_eq_asymptotic hp.1, E.divisor_generated_rank_eq_slope] at hvol hRank
  rw [E.divisor_evaluation_filtration_step hp, PolynomialFiltrations.PolynomialBundleEstimates.cutoff_index_sub_nat E.toDivisorFiltrationData j,
    ← E.divisor_generated_eval_off_divisor (j + 1) hp]
  dsimp only at hvol
  have hKernelCondition := hLocalDivisibility (E.divisorConstrainedLevel j) (NodeCoefficientCuts.node_subspace_is_generated h E j) hQ
  have hDefectEstimate := ShearSaturationDefects.log_q_mul_saturation_rank_gain_le h E hg hQ (e := j + 1) (by omega) (by omega)
  have hdelta := (E.saturatedDivisorFamily (j + 1)).level_deficit_monotone.ge_of_tendsto
    (E.divisor_generated_has_bounded_defect _).tendsto_defect_sequence (j + 1)
  rw [E.divisor_generated_rank_eq_slope] at hdelta
  change _ - subspaceRank (E.divisorGeneratedFamily (j + 1) (j + 1)) ≤ _ at hdelta
  have h5 := mul_le_mul_of_nonneg_left hdelta (by positivity : 0 ≤ log Q)
  have hLocalOperationComplexity : log Q * subspaceRank (E.divisorConstrainedLevel (j + 1)) = log Q * (subspaceRank (E.divisorConstrainedLevel j) + E.asymptoticSlope (j + 1)) := by
    simp [DivisorFiltrationData.asymptoticSlope]
  push_cast [Fintype.card_fin, Fintype.card_unit] at hvol h5 hLocalOperationComplexity
  let d := (Fintype.card h.D : ℝ)
  let m := (E.totalWindowRadius : ℝ) + 1
  let B := 4 * d * m
  let ℓ := log B
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ Fintype.card h.D
    exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hm : 1 ≤ m := by simp [m]
  have hB : 4 ≤ B := by dsimp [B]; nlinarith
  have hEll : 1 ≤ ℓ := (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9])
  have hjm : (j : ℝ) + 2 ≤ 2 * m := by
    have : (j : ℝ) + 1 ≤ 2 * E.totalWindowRadius := by exact_mod_cast hj
    dsimp [m]
    linarith
  have hconst : log fieldConstant * E.asymptoticSlope (j + 1) ≤ log fieldConstant * m * ℓ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hRank.trans (one_le_mul_of_one_le_of_one_le hm hEll)) hLogMatrixConstantNonneg
  have hdim : 2 * mulLogTwiceNat (j + 1 + 1) + 2 * ((j : ℝ) + 2) * log d ≤ 4 * m * ℓ := by
    unfold mulLogTwiceNat
    push_cast
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    have hlog : log (2 * ((j : ℝ) + 2)) + log d ≤ ℓ := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by
        dsimp [B]
        nlinarith only [mul_le_mul_of_nonneg_right hjm (show 0 ≤ 2 * d by positivity)])
    nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (j : ℝ) + 2 by positivity),
      mul_le_mul_of_nonneg_right hjm (show 0 ≤ ℓ by linarith)]
  have hfactor : log (4 * d * ((j : ℝ) + 1)) ≤ 2 * ℓ :=
    log_le_two_mul_log (by positivity) (by linarith) (by
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_left hjm (show 0 ≤ 4 * d by positivity)])
  have herr : hSpectralSequenceData * ((j : ℝ) + 1) * log (4 * d * ((j : ℝ) + 1)) ≤
      4 * hSpectralSequenceData * m * ℓ := by
    calc _ ≤ hSpectralSequenceData * (2 * m) * (2 * ℓ) := by
           gcongr
           · exact log_nonneg (by nlinarith)
           · linarith
         _ = _ := by ring
  dsimp only [d, m, ℓ, B] at hconst hdim herr
  linarith

end ShearEvaluationStepDegrees
namespace ShearEvaluationDegreeSums
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

end ShearEvaluationDegreeSums
end ShuktaAnalysis.Field
open MeasureTheory
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Real in
/-- The shear evaluation degree estimate holds for every constant above a threshold. -/
theorem exists_uniform_shear_degree_bound : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasShearEvaluationDegreeBound fieldConstant := by
  obtain ⟨c1, hc1, H1⟩ := ShearEvaluationStepDegrees.exists_shear_step_degree_lower_bound h
  obtain ⟨c2, hSecondaryRatePos, htop⟩ := FullNodeSubspaceDegrees.exists_full_node_subspace_degree_lower h
  refine ⟨c2 + 8 * c1, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  set d : ℝ := (Fintype.card h.D : ℝ)
  have hTotalRadiusCastEqCountMulRadius : (E.totalWindowRadius : ℝ) = k * R := by
    simp_all [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius]
  have hsum := sum_le_sum fun j (hj : j ∈ range (2 * E.totalWindowRadius)) ↦ H1 E hQ hg (mem_range.1 hj)
  rw [sum_sub_distrib, sum_sub_distrib, Finset.sum_range_sub (fun j ↦ h.normalizedLevelObjective (E.divisorConstrainedLevel j)), ← mul_sum, sum_const, card_range, nsmul_eq_mul, show E.divisorConstrainedLevel 0 = ⊥ from Subtype.ext (Subsingleton.elim _ _), h.field_degree_bot_eq_zero] at hsum
  push_cast at hsum
  have hoff := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes h E hg hQ
  have hD := ModifiedNodeEvaluation.modified_eval_degree_eq_step_sum h E hoff.1
  rw [E.generated_fiber_eq_of_avoids_nodes hoff, sum_neg_distrib] at hD
  have hLogScaledPairingGapBound := mul_le_mul_of_nonneg_left (show
      ∑ j ∈ range (2 * E.totalWindowRadius), (E.saturatedDivisorFamily (j + 1)).degreeDefect ≤
        ∑ v, conePairing (E.z v) (E.divisorFiltration.evaluationFiber (-((v : ℕ) : L), 1)) -
          radialNorm (E.evaluationFiber ((Q : L), 1)) ^ 2 from by
    have h1 := E.generated_integral_self_eq_pairing
    simp [PolynomialFiltrations.DivisorFiltrationData.divisorDegree] at h1
    have h2 := E.divisorFiltration.generic_self_pairing_eq_fiber_norm_sq hoff.1
    rw [E.generated_fiber_eq_of_avoids_nodes hoff] at h2
    have h3 := sum_le_sum fun v (_ : v ∈ univ) ↦
      (PolynomialFiltrations.slope_pairing_cutoff_bounds (E.det v) E.divisorFiltration (E.z v) (E.R v) (E.int v)).2
    simp only [show ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) from fun v ↦ by
      simp [ShearNodeDegreeBounds.local_size_eq h E hg]] at h3
    linarith [ShearNodeDegreeBounds.sum_level_defects_le_node_defect h E]) (by positivity : 0 ≤ log Q)
  have hCastLower : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hRadiusOrIntegralLowerBound : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hHeightCastComparison : (E.H : ℝ) = k := by exact_mod_cast hH
  let t : ℝ := (k : ℝ) * R
  let A : ℝ := 4 * d * (k : ℝ)^2 * R
  let Λ := log A
  let K : ℝ := (k : ℝ)^3 * (R : ℝ)^2
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hCastLower hRadiusOrIntegralLowerBound
  have hA : 4 ≤ A := by
    calc (4 : ℝ) = 4 * 1 * 1 * 1 := by norm_num
         _ ≤ A := by dsimp [A]; gcongr; exact one_le_pow₀ hCastLower
  have hLog : 0 ≤ Λ := log_nonneg (by linarith)
  have hr : (E.totalWindowRadius : ℝ) + 1 ≤ 2 * t := by linarith
  have hsq : (E.totalWindowRadius : ℝ) ^ 2 ≤ K := by
    rw [hTotalRadiusCastEqCountMulRadius, mul_pow]
    dsimp [K]
    gcongr <;> omega
  have hh : log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) ≤ Λ := by
    rw [hHeightCastComparison]
    refine log_le_log (by positivity) ?_
    calc _ ≤ 2 * (k : ℝ) * (2 * t) := by gcongr
         _ ≤ 2 * (k : ℝ) * (2 * t) * d := by bound
         _ = A := by dsimp [t, A]; ring
  have he : log (4 * d * ((E.totalWindowRadius : ℝ) + 1)) ≤ 2 * Λ :=
    ShearEvaluationStepDegrees.log_le_two_mul_log (by positivity) (by linarith) (by
      dsimp [A, t]
      calc _ ≤ 4 * d * (2 * ((k : ℝ) * R)) := by gcongr
           _ ≤ _ := by nlinarith only
             [mul_nonneg (show 0 ≤ 8 * d * (k : ℝ) * R by positivity) (sub_nonneg.mpr hCastLower)])
  have he0 : 0 ≤ log (4 * d * ((E.totalWindowRadius : ℝ) + 1)) := log_nonneg (by bound)
  have hOne : c2 * (E.totalWindowRadius : ℝ) ^ 2 * log (2 * E.H * ((E.totalWindowRadius : ℝ) + 1)) ≤ c2 * K * Λ := by bound
  have hTwo : 2 * E.totalWindowRadius * (c1 * (E.totalWindowRadius + 1) *
        log (4 * d * ((E.totalWindowRadius : ℝ) + 1))) ≤ 8 * c1 * K * Λ := by
    calc _ ≤ 2 * t * (c1 * (2 * t) * (2 * Λ)) := by
           gcongr
           exact hTotalRadiusCastEqCountMulRadius.le
         _ = 8 * c1 * (E.totalWindowRadius : ℝ)^2 * Λ := by rw [hTotalRadiusCastEqCountMulRadius]; dsimp [t]; ring
         _ ≤ _ := by bound
  have hThree : (c2 + 8 * c1) * K * Λ ≤ fieldConstant * K * Λ := by bound
  dsimp only [K, Λ, A] at hOne hTwo hThree
  linarith [htop E]

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
open NumberField

namespace ShuktaAnalysis.Field

variable (L : Type*) [Field L] [NumberField L]

open Ideal in
private theorem principal_ideal_norm_eq_abs_norm (π : 𝓞 L) :
    (absNorm (span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
  rw [absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Int.norm_eq_abs]

open Ideal in
/-- A nonzero ideal has a short element whose principal ideal has a uniformly bounded complementary factor. -/
theorem exists_small_nonzero_ideal_element :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ α ∈ 𝔞, α ≠ 0 ∧
      house (α : L) ≤ c * (absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
      ∃ 𝔪 : Ideal (𝓞 L), 𝔪 ≠ ⊥ ∧ span {α} = 𝔞 * 𝔪 ∧ (absNorm 𝔪 : ℝ) ≤ c ^ Module.finrank ℚ L := by
  obtain ⟨B, hB, hex⟩ := exists_ideal_element_house_le (L := L)
  let d := Module.finrank ℚ L
  let c := B ^ (d : ℝ)⁻¹
  refine ⟨c, Real.one_le_rpow hB (by positivity), fun 𝔞 h𝔞 ↦ ?_⟩
  obtain ⟨α, hα, hα0, hhouse⟩ := hex 𝔞 h𝔞
  let N := (absNorm 𝔞 : ℝ)
  let r := c * N ^ (1 / (d : ℝ))
  have hr : house (α : L) ≤ r := by
    dsimp only [r, c, N]
    simpa only [one_div, Real.mul_rpow (by linarith : 0 ≤ B) (Nat.cast_nonneg _)] using hhouse
  obtain ⟨𝔪, hm⟩ := dvd_iff_le.mpr ((span_singleton_le_iff_mem _).2 hα)
  refine ⟨α, hα, hα0, hr, 𝔪, by rintro rfl; simp [hα0] at hm, hm, ?_⟩
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr h𝔞))
  have hnorm : N * absNorm 𝔪 ≤ r ^ d := by
    dsimp only [N]
    rw [← Nat.cast_mul, ← map_mul, ← hm, principal_ideal_norm_eq_abs_norm, ← Nat.sub_add_cancel (show 1 ≤ d from Module.finrank_pos), pow_succ']
    let σ : L →+* ℂ := Classical.arbitrary _
    exact (norm_norm_le_norm_mul_house_pow (α : L) σ).trans
      (mul_le_mul ((norm_embedding_le_house _ σ).trans hr)
        (pow_le_pow_left₀ (house_nonneg _) hr _) (pow_nonneg (house_nonneg _) _) ((house_nonneg _).trans hr))
  dsimp only [r] at hnorm
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hN.le Module.finrank_pos.ne'] at hnorm
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using hnorm) hN

end ShuktaAnalysis.Field
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
namespace ShuktaAnalysis.Field

variable (L : Type*) [Field L] [NumberField L]

open Ideal in
/-- Every nonzero ideal contains an element with comparable normalized sizes at all embeddings and a uniformly bounded complementary factor dividing a fixed principal ideal. -/
theorem exists_balanced_ideal_element_factor :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ π ∈ 𝔞, π ≠ 0 ∧
        (∀ σ : L →+* ℂ,
          c * (absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ ‖σ (π : L)‖ ∧
          ‖σ (π : L)‖ ≤ C * (absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
        ∃ 𝔪 : Ideal (𝓞 L), span {π} = 𝔞 * 𝔪 ∧ (absNorm 𝔪 : ℝ) ≤ C ∧
          𝔪 ∣ span {((Nat.factorial ⌈C⌉₊ : ℕ) : 𝓞 L)} := by
  obtain ⟨B, hB1, hB⟩ := exists_small_nonzero_ideal_element L
  let d := Module.finrank ℚ L
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have hB0 : 0 < B := by linarith
  refine ⟨1 / B ^ (d - 1), B ^ d, by positivity, by positivity, fun 𝔞 h𝔞 ↦ ?_⟩
  obtain ⟨π, hπ, hπ0, hshort, 𝔪, hm0, hm, hmB⟩ := hB 𝔞 h𝔞
  have hmpos := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hm0)
  let N : ℝ := absNorm 𝔞
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr h𝔞))
  let s := N ^ ((1 : ℝ) / d)
  have hs : 0 < s := by positivity
  have hsd : s ^ d = N := by
    simpa only [s, one_div] using Real.rpow_inv_natCast_pow hN.le hd
  refine ⟨π, hπ, hπ0, fun σ ↦ ⟨?_, ?_⟩, 𝔪, hm, hmB, ?_⟩
  · have hnorm : N ≤ ‖Algebra.norm ℚ (π : L)‖ := by
      rw [← principal_ideal_norm_eq_abs_norm, hm, map_mul, Nat.cast_mul]
      exact le_mul_of_one_le_right hN.le (by exact_mod_cast hmpos)
    have hσ := hnorm.trans ((norm_norm_le_norm_mul_house_pow (π : L) σ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hshort _) (norm_nonneg _)))
    have hcancel : s ≤ ‖σ (π : L)‖ * B ^ (d - 1) := by
      apply le_of_mul_le_mul_right _ (pow_pos hs (d - 1))
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd), hsd]
      simpa only [mul_pow, mul_assoc] using hσ
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (pow_pos hB0 _)).2 hcancel
  · exact (norm_embedding_le_house _ σ).trans (hshort.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hB1 hd) hs.le))
  · rw [dvd_iff_le, span_singleton_le_iff_mem]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hmpos (by
      exact_mod_cast hmB.trans (Nat.le_ceil (B ^ d)))
    rw [hq, Nat.cast_mul]
    exact mul_mem_right _ _ (absNorm_mem 𝔪)

end ShuktaAnalysis.Field
end
@[expose] public section

noncomputable section
open NumberField
namespace ShuktaAnalysis.Field

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem basis_card_cast_eq_finrank : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by simp [Module.finrank_eq_card_basis h.b]

/-- The ideal coset representative bound holds for all sufficiently large constants. -/
theorem exists_uniform_ideal_coset_cover : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasBoundedIdealCosetRepresentatives fieldConstant := by
  classical
  let b := integralBasis L
  let H := ∑ i, house (b i)
  obtain ⟨C, hC, hrep⟩ := exists_small_nonzero_ideal_element L
  let B := C * max 1 H
  have hB : 0 ≤ B := by positivity
  choose c hc hcoord using fun τ ↦ exists_integral_basis_coord_bound (h.binaryFormBasisPolynomial τ)
  refine ⟨∑ τ, c τ * B, fun F hF τ 𝔞 h𝔞 x ↦ ?_⟩
  obtain ⟨α, hα, hα0, hhouse, -⟩ := hrep 𝔞 h𝔞
  let u := (x : L) / (α : L)
  let r := b.repr u
  let z : 𝓞 L := ∑ i, ⌊r i⌋ • RingOfIntegers.basis L i

  have hz : (z : L) = ∑ i, (⌊r i⌋ : ℚ) • b i := by
    simp [z, b, Int.cast_smul_eq_zsmul]
  have hu : u - (z : L) = ∑ i, Int.fract (r i) • b i := by
    rw [hz]
    simp_rw [Int.fract, sub_smul, sum_sub_distrib, show (∑ i, r i • b i) = u from b.sum_repr u]
  have hr : house (u - (z : L)) ≤ H := by
    rw [hu]
    refine (house_sum_le_sum_house _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [Algebra.smul_def]
    refine (house_mul_le _ _).trans ?_
    have hc : house (algebraMap ℚ L (Int.fract (r i))) ≤ 1 := by
      have hf : (0 : ℝ) ≤ (Int.fract (r i) : ℚ) := by exact_mod_cast Int.fract_nonneg (r i)
      rw [house, pi_norm_le_iff_of_nonneg zero_le_one]
      intro σ
      change ‖σ ((Int.fract (r i) : ℚ) : L)‖ ≤ 1
      rw [map_ratCast, Complex.norm_ratCast, abs_of_nonneg hf]
      exact_mod_cast (Int.fract_lt_one (r i)).le
    exact mul_le_of_le_one_left (house_nonneg _) hc
  have he : (↑(x - α * z) : L) = (α : L) * (u - (z : L)) := by
    push_cast
    have ha : (α : L) ≠ 0 := by exact_mod_cast hα0
    dsimp [u]
    field_simp
  have hyb : house (↑(x - α * z) : L) ≤ B * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
    dsimp only [B]
    rw [he, mul_right_comm]
    exact (house_mul_le _ _).trans (mul_le_mul hhouse (hr.trans (le_max_right ..)) (house_nonneg _) (by positivity))
  refine ⟨x - α * z, by simpa using 𝔞.mul_mem_right z hα,
    fun j ↦ (hcoord τ _ j).trans ((mul_le_mul_of_nonneg_left hyb (hc τ)).trans ?_)⟩
  rw [basis_card_cast_eq_finrank, ← mul_assoc]
  gcongr
  exact (single_le_sum (fun τ _ ↦ mul_nonneg (hc τ) hB) (mem_univ τ)).trans hF


/-- The basis coordinate and house comparison holds for every sufficiently large constant. -/
theorem exists_uniform_basis_house_comparison : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasBasisHouseComparison fieldConstant := by
  let ω := h.binaryFormBasisPolynomial
  choose c hc hcoord using fun τ ↦ exists_integral_basis_coord_bound (ω τ)
  let B (τ : L ≃ₐ[ℚ] L) := ∑ j, house (ω τ j : L)
  have hB τ : 0 ≤ B τ := Finset.sum_nonneg fun _ _ ↦ house_nonneg _
  refine ⟨∑ τ, (c τ + B τ), fun C hC τ a ↦ ?_⟩
  have hsum := (single_le_sum (fun τ _ ↦ add_nonneg (hc τ) (hB τ)) (mem_univ τ)).trans hC
  have hBC : B τ ≤ C := by linarith [hc τ]
  refine ⟨fun j ↦ (hcoord τ a j).trans (mul_le_mul_of_nonneg_right (by linarith [hB τ]) (house_nonneg _)), ?_⟩
  have hy := house_basis_combination_le_sum (ω τ) ((ω τ).equivFun a)
  rw [LinearEquiv.symm_apply_apply] at hy
  refine hy.trans ?_
  rw [mul_comm C, sum_mul]
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((single_le_sum (f := fun i ↦ house (ω τ i : L)) (fun i _ ↦ house_nonneg _) (mem_univ j)).trans hBC) (abs_nonneg _)

/-- A positive clearing integer and a uniform constant suffice for the balanced short element estimate across all nonzero ideals. -/
theorem exists_uniform_balanced_ideal_elements : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ fieldConstant ≥ c, h.HasBalancedShortIdealElements fieldConstant m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := exists_balanced_ideal_element_factor L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun fieldConstant data_const_le_T 𝔞 weighted_point_bound ↦ ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, hSpanningFamily, -, hdvd⟩ := hS 𝔞 weighted_point_bound
  refine ⟨π, hπ, 𝔪, hSpanningFamily, Ideal.le_of_dvd hdvd, fun φ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci := inv_pos.2 hc
  rw [basis_card_cast_eq_finrank]
  exact ⟨h2.trans (by bound), ((le_inv_mul_iff₀ hc).2 h1).trans (by bound)⟩

end NumberFieldLocalShuktaData

open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galois_subspace_unit_top_eq (σ : L ≃ₐ[ℚ] L) : h.galoisSubspaceAction σ Unit ⊤ = ⊤ :=
  RankedSubspaceSystem.eq_of_le_of_rank_ge le_top (h.galois_subspace_action_rank σ ⊤).ge

/-- Acts on a filtration by applying the Galois automorphism to every subspace step. -/
def galoisActOnFiltration (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  ValuedFiltration.mapValuationPreserving ⟨h.galoisSubspaceAction σ Unit, fun _ _ hS ↦ h.galois_subspace_action_mono σ hS⟩ (fun S ↦ h.galois_subspace_action_rank σ S) (h.galois_subspace_unit_top_eq σ) y

theorem galois_filtration_mul_and_one (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.galoisActOnFiltration (σ * τ) y = h.galoisActOnFiltration σ (h.galoisActOnFiltration τ y) ∧ h.galoisActOnFiltration 1 y = y :=
  ⟨ValuedFiltration.ext (funext fun _ ↦ h.galois_subspace_action_mul σ τ _), ValuedFiltration.ext (funext fun _ ↦ h.galois_subspace_action_one _)⟩

end Ext

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open SubspaceSystem in
/-- Restriction of scalars takes a subspace generated on a finite coordinate support to an ambient subspace generated on the same support. -/
theorem restrict_supported_generated_subspace (I : Finset RichIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) κ S) :
    IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.extended_realization_step x a hx, h.embed_scalar_extension_eq_copies]
    exact .indexedSubspaceProduct fun _ ↦ .gen ⟨x, a, hx, hxI, rfl⟩
  | _ =>
    simp only [map_bot, map_inf, map_sup, h.e_map, h.restriction_embedding_comap]
    constructor <;> assumption

end ShuktaAnalysis.Field.GaloisAveragedPairings
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

/-- Returns the basis dual to a rational basis under the algebra trace pairing. -/
def thetaSeries (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (L ≃ₐ[ℚ] L)) ((Unit × D) × (Unit × D)) ℚ :=
  fun p q ↦ b.repr (p.2 (b q.2.2) * b q.1.2) p.1.2

/-- Uses the trace dual basis to invert the matrix expressing the Galois splitting of the tensor product. -/
def inverseGaloisTensorMatrix (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (Unit × D)) ((Unit × D) × (L ≃ₐ[ℚ] L)) ℚ :=
  fun q p ↦ b.repr (p.2 (b.traceDual q.2.2) * b p.1.2) q.1.2

theorem inverse_galois_tensor_mul_eq_one (b : Module.Basis D ℚ L) : inverseGaloisTensorMatrix b * thetaSeries b = 1 := by
  ext ⟨⟨u, i⟩, ⟨u', c⟩⟩ ⟨⟨v, j⟩, ⟨v', c'⟩⟩
  simp [Matrix.mul_apply, thetaSeries, inverseGaloisTensorMatrix, Matrix.one_apply]
  simp [Fintype.sum_prod_type]
  rw [sum_comm]
  have eq (a z : L) := congrFun (Algebra.leftMulMatrix_mulVec_repr b a z) i
  simp only [Matrix.mulVec_apply_eq_sum, Algebra.leftMulMatrix_eq_repr_mul] at eq
  simp_rw [eq, ← mul_assoc, ← map_mul]
  rw [← Finsupp.finsetSum_apply, ← map_sum, ← sum_mul, ← trace_eq_sum_automorphisms,
    b.trace_traceDual_mul, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
    b.repr_self, Finsupp.single_apply, smul_eq_mul]
  aesop

end ShuktaAnalysis.Field.GaloisTensorSplitting
end
noncomputable section
open scoped Kronecker
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace GaloisTensorMatrixActions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

end GaloisTensorMatrixActions

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace GaloisTensorMatrixActions

theorem restrict_scalar_action_mem (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    generated_subspace_action _ (restrictScalarsMatrix h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 :=
  subspace_le_iff_coe_le.1 (by rw [← h.e_map]; exact OrderHomClass.mono (h.e Unit) (h.matrix_map_smul_le S a))
    (mem_subspace_map.2 ⟨z, hz, rfl⟩)

end GaloisTensorMatrixActions

open GaloisTensorMatrixActions in
/-- The tensor splitting maps the restricted tensor box into the product of the restrictions of Galois-twisted intersections. -/
theorem galois_tensor_box_image_le_product (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).subspaceTensorBox (h.e Unit T)).map (thetaSeries h.b) ≤
      indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_subspace_map.1 hy
  obtain ⟨hcol, hCoordinateFormula⟩ := mem_tensor_subspace_iff.1 hx
  refine mem_indexed_subspace_product.2 fun σ ↦ ?_
  rw [map_inf, coe_subspace_inf, h.embed_galois_action_eq_matrix_map]
  refine ⟨?_, ?_⟩
  · have eq : (fun p ↦ generated_subspace_action _ (thetaSeries h.b) x (p, σ)) =
        ∑ c : h.D, generated_subspace_action _ (restrictScalarsMatrix h.b (σ (h.b c) • (1 : Matrix Unit Unit L))) (fun p ↦ x (p, ((), c))) := by
      funext p
      simp [generated_subspace_action_apply, Fintype.sum_prod_type, thetaSeries, restrictScalarsMatrix]
      exact sum_comm
    rw [eq]
    exact Submodule.sum_mem _ fun c _ ↦ restrict_scalar_action_mem h S _ (hcol ((), c))
  · refine mem_subspace_map.2 ⟨∑ i : h.D, generated_subspace_action _
        (restrictScalarsMatrix h.b (σ.symm (h.b i) • (1 : Matrix Unit Unit L))) (fun k ↦ x (((), i), k)),
        Submodule.sum_mem _ fun i _ ↦ restrict_scalar_action_mem h T _ (hCoordinateFormula ((), i)), ?_⟩
    funext ⟨⟨⟩, p⟩
    simp [generated_subspace_action_apply, Fintype.sum_prod_type, thetaSeries,
      restrictScalarsMatrix, Matrix.kroneckerMap_apply, Finset.smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_comm.trans (sum_congr rfl fun c _ ↦ ?_)
    rw [← Finset.sum_smul, ← basis_repr_galois_apply_eq_sum, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end ShuktaAnalysis.Field.GaloisTensorSplitting
namespace ShuktaAnalysis.Field.GaloisTensorSplitting
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace TraceDualTensorIdentities

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

end TraceDualTensorIdentities

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- The inverse splitting maps the product of restricted Galois-twisted intersections into the restricted tensor box. -/
theorem inverse_galois_product_image_le_box (S T : h.W.M.Sub Unit) :
    (indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T)).map (inverseGaloisTensorMatrix h.b) ≤
      (h.e Unit S).subspaceTensorBox (h.e Unit T) := by
  intro _ hx
  obtain ⟨y, hy, rfl⟩ := mem_subspace_map.1 hx
  rw [mem_indexed_subspace_product] at hy
  simp_rw [map_inf, h.embed_galois_action_eq_matrix_map, coe_subspace_inf, Submodule.mem_inf] at hy
  choose w hw hwy using fun σ ↦ mem_subspace_map.1 (hy σ).2
  rw [mem_tensor_subspace_iff]
  constructor
  · intro k
    have hk : (fun i ↦ generated_subspace_action _ (inverseGaloisTensorMatrix h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, generated_subspace_action _ (restrictScalarsMatrix h.b (σ (h.b.traceDual k.2) • (1 : Matrix Unit Unit L))) (fun p ↦ y (p, σ)) := by
      funext i
      simp [generated_subspace_action_apply]
      rw [Fintype.sum_prod_type, sum_comm]
      simp [inverseGaloisTensorMatrix, restrictScalarsMatrix]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ ↦
      GaloisTensorMatrixActions.restrict_scalar_action_mem h S _ (hy σ).1
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k ↦ generated_subspace_action _ (inverseGaloisTensorMatrix h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, generated_subspace_action _ (restrictScalarsMatrix h.b (σ.symm (h.b.traceDual i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      simp [generated_subspace_action_apply]
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun σ _ ↦ ?_
      have hyw (p) := congrFun (hwy σ).symm p
      simp only [generated_subspace_action_apply] at hyw
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_smul, Fintype.sum_prod_type]
      simp [inverseGaloisTensorMatrix, Matrix.kroneckerMap_apply, galoisAutomorphismMatrix, restrictScalarsMatrix]
      simp_rw [← Algebra.leftMulMatrix_eq_repr_mul, ← Matrix.mulVec_apply_eq_sum,
        Algebra.leftMulMatrix_mulVec_repr, Algebra.leftMulMatrix_eq_repr_mul]
      congr 1
      let b := h.b
      change b.repr (σ (b.traceDual k.2) * σ (b q.2)) i = b.repr (σ.symm (b.traceDual i) * b q.2) k.2
      rw [show b.repr = b.traceDual.traceDual.repr by simp [Module.Basis.traceDual_traceDual]]
      simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
      rw [show σ (b.traceDual k.2) * σ (b q.2) * b.traceDual i =
          σ (b.traceDual k.2 * b q.2 * σ.symm (b.traceDual i)) by simp,
        Algebra.trace_eq_of_algEquiv]
      ring
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ ↦
      GaloisTensorMatrixActions.restrict_scalar_action_mem h T _ (hw σ)

end ShuktaAnalysis.Field.GaloisTensorSplitting
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open GaloisTensorSplitting in
/-- The rank of the restricted tensor box is the basis cardinality times the sum of the ranks of the Galois-twisted intersections. -/
theorem restrict_tensor_box_rank_eq_galois_sum (S T : h.W.M.Sub Unit) :
    subspaceRank ((h.e Unit S).subspaceTensorBox (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, subspaceRank (S ⊓ h.galoisSubspaceAction σ Unit T) := by
  classical
  have heq : ((h.e Unit S).subspaceTensorBox (h.e Unit T)).map (thetaSeries h.b) =
      indexedSubspaceProduct fun σ ↦ h.e Unit (S ⊓ h.galoisSubspaceAction σ Unit T) := by
    have := subspace_map_mono (thetaSeries h.b) (inverse_galois_product_image_le_box h S T)
    have hc : Fintype.card ((Unit × h.D) × (L ≃ₐ[ℚ] L)) = Fintype.card ((Unit × h.D) × (Unit × h.D)) := by
      simp only [Fintype.card_prod, Fintype.card_unit, one_mul]
      rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
        Module.finrank_eq_card_basis h.b]
    rw [subspace_map_map_eq_mul, (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ hc).2
      (inverse_galois_tensor_mul_eq_one h.b), subspace_map_one] at this
    exact le_antisymm (galois_tensor_box_image_le_product h S T) this
  rw [← ScalarRestrictionCalculus.rank_matrix_map_of_left_inverse (inverse_galois_tensor_mul_eq_one h.b) ((h.e Unit S).subspaceTensorBox (h.e Unit T)), heq,
    RankedSubspaceSystem.subspace_rank_product_eq_sum, finsum_eq_sum_of_fintype, mul_sum]
  exact sum_congr rfl fun σ _ ↦ h.restriction_embedding_rank _

end ShuktaAnalysis.Field.GaloisAveragedPairings
open MeasureTheory

namespace ShuktaAnalysis.Field.GaloisAveragedPairings.StepIntegralIdentities
open Shukta MetricCone ContinuousValuedLattice NormalizedCompleteValuedLattice

variable {Λ : Type*} [NormalizedCompleteValuedLattice Λ]

open ValuedFiltration in
theorem step_integral_congr {f g : Λ → ℝ} {x : ValuedFiltration Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    integratedFiltrationDegree f x = integratedFiltrationDegree g x := by
  unfold integratedFiltrationDegree
  simp_all

open ValuedFiltration in
theorem step_integral_valuation_eq_mean (x : ValuedFiltration Λ) : integratedFiltrationDegree (fun S ↦ val S) x = x.slopeMoment := by
  rw [← pairing_unit_step_top_eq_moment, cone_pairing_comm, pairing_eq_integrated_step_degree]
  simp [pairing_unit_step_unit_step]

end ShuktaAnalysis.Field.GaloisAveragedPairings.StepIntegralIdentities

namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ContinuousValuedLattice NormalizedCompleteValuedLattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open ValuedFiltration in
/-- The disjoint-support Galois rank identity lifts to the product of the filtration means after summing their Galois pairings. -/
theorem sum_galois_pairing_eq_mean_mul_of_rank
    (I J : Finset RichIndex) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : (Set.range y.step).Finite)
    (hu : (Set.range u.step).Finite)
    (hyI : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit (y.step a))
    (hEnlargedSupportFixed : ∀ a, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ u) = Fintype.card h.D * y.slopeMoment * u.slopeMoment := by
  rw [finsum_eq_sum_of_fintype]
  let gen (I : Finset RichIndex) := SubspaceSystem.IsGeneratedSubspace
    (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F I) Unit
  let χ (σ : L ≃ₐ[ℚ] L) (S T : h.W.M.Sub Unit) := val (h.galoisSubspaceAction σ Unit T ⊓ S)
  have hst (S T) (hS : gen I S) (hT : gen J T) : ∑ σ, χ σ S T = Fintype.card h.D * val S * val T := by
    have hr := restrict_tensor_box_rank_eq_galois_sum h S T
    rw [HasIndependentSupports.indep_generated_of_disjoint_supports h.A.prod hIJ
      (h.e Unit S) (restrict_supported_generated_subspace h I S hS)
      (h.e Unit T) (restrict_supported_generated_subspace h J T hT),
      h.restriction_embedding_rank, h.restriction_embedding_rank, finsum_eq_sum_of_fintype] at hr
    simp_rw [χ, inf_comm (h.galoisSubspaceAction _ Unit T) S, lattice_val_eq_subspace_rank]
    nlinarith only [hr, h.basis_card_cast_pos]
  have hbot (σ : L ≃ₐ[ℚ] L) : h.galoisSubspaceAction σ Unit ⊥ = ⊥ :=
    (RankedSubspaceSystem.eq_of_le_of_rank_ge bot_le (h.galois_subspace_action_rank σ ⊥).le).symm
  have inner (S) (hS : gen I S) :
      ∑ σ, integratedFiltrationDegree (χ σ S) u = Fintype.card h.D * u.slopeMoment * val S := by
    rw [← filtration_integral_finset_sum hu univ (χ := fun σ ↦ χ σ S) (fun σ ↦ by simp [χ, hbot, val_bot]),
      StepIntegralIdentities.step_integral_congr (g := fun T ↦ (Fintype.card h.D * val S) * val T)
        (fun a ↦ hst S _ hS (hEnlargedSupportFixed a)) (hst S ⊤ hS (.top _)),
      filtration_integral_const_mul, StepIntegralIdentities.step_integral_valuation_eq_mean]
    ring
  have hip (σ S) : conePairing (unitStep S) (h.galoisActOnFiltration σ u) = integratedFiltrationDegree (χ σ S) u := by
    rw [cone_pairing_comm, pairing_eq_integrated_step_degree, Ext.galoisActOnFiltration, filtration_integral_map_steps]
    simp [pairing_unit_step_unit_step, χ]
    rfl
  simp_rw [pairing_eq_integrated_step_degree y, hip]
  rw [← filtration_integral_finset_sum hy univ
    (χ := fun σ S ↦ integratedFiltrationDegree (χ σ S) u) (by simp [χ, integratedFiltrationDegree, val_bot]),
    StepIntegralIdentities.step_integral_congr (g := fun S ↦ (Fintype.card h.D * u.slopeMoment) * val S)
      (fun a ↦ inner _ (hyI a)) (inner _ (.top _)),
    filtration_integral_const_mul, StepIntegralIdentities.step_integral_valuation_eq_mean]
  ring

end ShuktaAnalysis.Field.GaloisAveragedPairings
namespace ShuktaAnalysis.Field.GaloisAveragedPairings
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace GeneratedSubspaceTransport

theorem hom_app_is_generated {R} [CommRing R] {M N : SubspaceSystem R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S}
    (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι (φ.app ι S) :=
  φ.mapGeneratedSubspace (fun _ hu ↦ .gen (hUV _ hu)) hS

end GeneratedSubspaceTransport

end ShuktaAnalysis.Field.GaloisAveragedPairings
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open GaloisAveragedPairings (sum_galois_pairing_eq_mean_mul_of_rank)
open GaloisAveragedPairings.GeneratedSubspaceTransport (hom_app_is_generated)

open ValuedFiltration in
/-- The sum of Galois pairings with a renaming-invariant filtration equals the basis cardinality times the product of the means. -/
theorem sum_galois_pairing_of_renaming_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.galoisActOnFiltration σ p) = Fintype.card h.D * y.slopeMoment * p.slopeMoment := by
  rw [finsum_eq_sum_of_fintype]
  let X := h.W.M.F × h.W.M.F
  let F (q : X) := ∑ σ : L ≃ₐ[ℚ] L, conePairing q.1 (h.galoisActOnFiltration σ q.2)
  let G (q : X) := Fintype.card h.D * q.1.slopeMoment * q.2.slopeMoment
  have hF : Continuous F := continuous_finsetSum _ fun σ _ ↦ continuous_cone_pairing.comp
    (continuous_fst.prodMk ((isometry_map_of_preserves_inf
      ⟨h.galoisSubspaceAction σ Unit, fun _ _ ↦ h.galois_subspace_action_mono σ⟩
      (h.galois_subspace_action_rank σ) (h.galois_subspace_unit_top_eq σ)
      (h.galois_subspace_action_inf σ)).continuous.comp continuous_snd))
  have hG : Continuous G := (continuous_const.mul (continuous_filtration_mean.comp continuous_fst)).mul
    (continuous_filtration_mean.comp continuous_snd)
  change (y, p) ∈ {q | F q = G q}
  rw [← (isClosed_eq hF hG).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  let := h.extended_filtered_system_is_dense
  obtain ⟨I, y', hyy', hyFin, hyGen⟩ := exists_finite_step_support_approx y (half_pos hε)
  obtain ⟨J, q, hpq, hqFin, hqGen⟩ := exists_finite_step_support_approx p (half_pos hε)
  obtain ⟨I', g, hdisj, -, hf, ho⟩ := IndependentDecoupling.exists_disjoint_copy_renaming (I ∪ J)
  have huFin : (Set.range (g • q).step).Finite := by
    simpa only [← Set.range_comp, Function.comp_def, ← step_smul_action] using
      hqFin.image ((h.W.act.hom g).app Unit)
  have hz := sum_galois_pairing_eq_mean_mul_of_rank h I I'
    (hdisj.mono_left Finset.subset_union_left) y' (g • q) hyFin huFin hyGen (fun a ↦ by
      rw [step_smul_action]
      exact hom_app_is_generated _ (fun _ hS ↦ map_generated_steps_of_move hf ho
        (generating_steps_mono_support Finset.subset_union_right hS)) (hqGen a))
  rw [finsum_eq_sum_of_fintype] at hz
  refine ⟨(y', g • q), hz, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  have hpu : dist p (g • q) = dist p q := by
    conv_lhs => rw [← hp g]
    simp
  rw [hpu]
  exact ⟨hyy'.trans_lt (half_lt_self hε), hpq.trans_lt (half_lt_self hε)⟩

theorem mean_fold_box_eq_zero (l : List h.W.M.F) (hl : ∀ x ∈ l, x.slopeMoment = 0) :
    (l.foldr (· ⊞₂ ·) 0).slopeMoment = 0 := by
  induction l <;> simp_all [ValuedFiltration.slope_moment_zero, ValuedFiltration.slope_moment_box_add]

open ValuedFiltration in
/-- Every invariant filtration admits an invariant antipode with opposite pairing against every filtration. -/
theorem exists_invariant_box_antipode (p : h.W.M.F) (hp : IsGloballyDigitFixed p) :
    ∃ p' : h.W.M.F, IsGloballyDigitFixed p' ∧ IsOppositeFiltration p p' ∧ ∀ y : h.W.M.F, conePairing y p + conePairing y p' = 0 := by
  set m : ℝ := p.slopeMoment
  let c := p.centerBySlopeMoment
  have hp_eq : p = c.translateLevels m := by simp [c, centerBySlopeMoment, m, translate_levels_translate_levels, translate_levels_zero]
  have hshift {z : h.W.M.F} (hz : IsGloballyDigitFixed z) :
      IsGloballyDigitFixed (z.translateLevels (-m)) := fun g ↦ by
    rw [h.W.smul_eq_act_on_filtration, h.W.filtration_action_shift, ← h.W.smul_eq_act_on_filtration, hz g]
  classical
  have hc := hshift hp
  change IsGloballyDigitFixed c at hc
  have hm := centered_mean_eq_zero (L := h.W.M.Sub Unit) h.W.mass p
  change c.slopeMoment = 0 at hm
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, IsGloballyDigitFixed (h.galoisActOnFiltration σ c) := fun σ g ↦
    (ValuedFiltration.ext (funext fun a ↦ (h.galois_action_commutes_renaming σ g (c.step a)).symm)).trans
      (congrArg (h.galoisActOnFiltration σ) (hc g))
  set s : Finset (L ≃ₐ[ℚ] L) := univ.erase 1
  set q' : h.W.M.F := finsetBoxFold s (fun σ ↦ h.galoisActOnFiltration σ c) with hq'
  have hinv : IsGloballyDigitFixed q' := (globally_fixed_is_closed_cone (X := h.W.M.F)).1.finsetBoxFold (fun σ _ ↦ hσ σ)
  have h1 (y : h.W.M.F) : 0 ≤ conePairing y c + conePairing y q' := by
    have e : ∑ σ, conePairing y (h.galoisActOnFiltration σ c) = 0 := by
      simpa [finsum_eq_sum_of_fintype, hm] using h.sum_galois_pairing_of_renaming_fixed c hc y
    rw [← Finset.add_sum_erase _ _ (mem_univ (1 : L ≃ₐ[ℚ] L)), (h.galois_filtration_mul_and_one 1 1 c).2] at e
    have e2 := pairing_finset_box_fold y s (fun σ ↦ h.galoisActOnFiltration σ c)
    linarith
  set q : h.W.M.F := c ⊞₂ q' with hq
  have hThresholdBelowBudget : q.slopeMoment = 0 := by
    rw [hq, ValuedFiltration.slope_moment_box_add, hm, zero_add, hq']
    apply h.mean_fold_box_eq_zero
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    exact (ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ _).trans hm
  have hqNonneg := fun y ↦ (h1 y).trans (pairing_sum_le_pairing_box y c q')
  have hsq : ∑ σ, conePairing q (h.galoisActOnFiltration σ q) = 0 := by
    simpa only [finsum_eq_sum_of_fintype, hThresholdBelowBudget, mul_zero] using h.sum_galois_pairing_of_renaming_fixed q ((globally_fixed_is_closed_cone (X := h.W.M.F)).1.box c hc q' hinv) q
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ ↦ by
    rw [cone_pairing_comm]
    simp_all)).1 hsq 1 (mem_univ _)
  rw [(h.galois_filtration_mul_and_one 1 1 q).2, cone_pairing_self] at h0
  have hbox : c ⊞₂ q' = 0 := radial_norm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  refine ⟨q'.translateLevels (-m), hshift hinv, ?_, fun y ↦ ?_⟩
  · show p ⊞₂ q'.translateLevels (-m) = 0
    rw [hp_eq, translate_levels_box, cone_box_comm c, translate_levels_box, translate_levels_translate_levels, cone_box_comm q', hbox,
      neg_add_cancel, translate_levels_zero]
  · rw [hp_eq, pairing_translate_right, pairing_translate_right]
    linarith [h1 y, pairing_sum_nonpos_of_box_eq_zero hbox y]

open FlatLocus in
/-- Convolution with a renaming-invariant filtration is isometric, associates with other convolutions, and gives additive pairings against invariant test filtrations. -/
theorem box_pairing_assoc_dist_of_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (x y : h.W.M.F) :
    conePairing (x ⊞₂ y) p = conePairing x p + conePairing y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, hq, hip⟩ := h.exists_invariant_box_antipode p hp
  refine ⟨?_, ?_, dist_box_le_sum_dist hq (hip x) (hip y)⟩
  · rw [cone_pairing_comm, pairing_box_eq_add_of_flat_locus hq (hip x) (hip y), cone_pairing_comm p x, cone_pairing_comm p y]
  · simpa only [cone_box_comm (x ⊞₂ p) y, cone_box_comm y x] using (box_assoc_on_compatible_points hq (hip y) (hip x)).symm

end Ext

end ShuktaAnalysis.Field
end
end
end
