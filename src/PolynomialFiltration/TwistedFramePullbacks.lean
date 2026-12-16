module

public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import PolynomialFiltration.DivisorData
public import PolynomialFiltration.MultiplicationPullbacks
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.DivisorGeneration

/-! Computes pullbacks of twisted node frames under powers of their own linear factors and products of transverse factors. -/

@[expose] public section

noncomputable section
open Polynomial
namespace ShuktaAnalysis
open Shukta PolynomialFiltrations PolynomialFamilyGeneration

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem mem_coordinate_box_iff {J} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (coordinateProduct A).1 ↔ ∀ j, (fun _ : Unit ↦ y j) ∈ (A j).1 := by
  classical
  unfold PolynomialFiltrations.coordinateProduct
  rw [GradedMatrixCalculus.mem_iInf_subspace_iff]
  refine forall_congr' fun j ↦ ?_
  have h : generated_subspace_action M.W (fun (_ : Unit) (i : J) ↦ if i = j then (1 : K) else 0) y = fun _ : Unit ↦ y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show generated_subspace_action M.W _ y ∈ (A j).1 ↔ _
  rw [h]

open Fin in
theorem coordinate_box_pullback_mul_X (U : ℕ → M.Sub Unit) e :
    (coordinateProductFamily U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix (1 : K) 0 e) = coordinateProductFamily (fun j ↦ U (j + 1)) e := by
  have hX : linearPolynomialMulMatrix (1 : K) 0 e = polynomialMulMatrix (X ^ 1 : K[X]) e (e + 1) := by
    rw [linear_mul_matrix_eq_polynomial_mul]; simp
  ext x
  show generated_subspace_action M.W (linearPolynomialMulMatrix (1 : K) 0 e) x ∈ (coordinateProductFamily U (e + 1)).1 ↔ x ∈ (coordinateProductFamily (fun j ↦ U (j + 1)) e).1
  rw [hX, matrix_action_X_pow_one_eq_cons]
  simp only [coordinateProductFamily]
  rw [mem_coordinate_box_iff, mem_coordinate_box_iff, forall_fin_succ]
  simp only [cons_zero, cons_succ, val_zero, val_succ]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

open SubspaceSystem in
theorem twisted_frame_pullback_node_linear {g} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) e :
    (chartTransformedFamily g U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix (g 0 0) (g 0 1) e) = chartTransformedFamily g (fun j ↦ U (j + 1)) e := by
  have hF := fun n ↦ (homogeneous_substitution_det_ne_zero hg n).isUnit
  have key : linearPolynomialMulMatrix (g 0 0) (g 0 1) e * homogeneousSubstitutionMatrix g e = homogeneousSubstitutionMatrix g (e + 1) * linearPolynomialMulMatrix (1 : K) 0 e := by
    rw [linear_mul_matrix_mul_substitution hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have hDerivedComparison : (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 0 0) (g 0 1) e = linearPolynomialMulMatrix (1 : K) 0 e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
    calc (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * linearPolynomialMulMatrix (g 0 0) (g 0 1) e
        = (homogeneousSubstitutionMatrix g (e + 1))⁻¹ * (linearPolynomialMulMatrix (g 0 0) (g 0 1) e * homogeneousSubstitutionMatrix g e) * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = linearPolynomialMulMatrix (1 : K) 0 e * (homogeneousSubstitutionMatrix g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [chartTransformedFamily]
  rw [Sub.subspace_map_eq_pullback_inverse (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    Sub.subspace_map_eq_pullback_inverse (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    Sub.subspace_pullback_pullback_eq_mul, hDerivedComparison, ← Sub.subspace_pullback_pullback_eq_mul, coordinate_box_pullback_mul_X]

/-- Pulling a twisted frame back along a power of its own node factor shifts the defining coordinate subspaces by the exponent. -/
theorem twisted_frame_pullback_node_pow {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (rowLinearPolynomial g 0 ^ m) e e'') = chartTransformedFamily g (fun j ↦ U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (rowLinearPolynomial g 0 ^ m).natDegree + e ≤ e + m := by
      have := HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le g 0 m; omega
    rw [pow_succ', ← GradedMatrixCalculus.polynomial_mul_matrix_mul (rowLinearPolynomial g 0) hp (e + (m + 1)), ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
    have hl : polynomialMulMatrix (rowLinearPolynomial g 0) (e + m) (e + (m + 1)) = linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + m) :=
      (linear_mul_matrix_eq_polynomial_mul _ _ _).symm
    rw [hl]
    erw [twisted_frame_pullback_node_linear hg U (e + m)]
    rw [ih (fun j ↦ U (j + 1)) e (e + m) rfl]
    congr 1

/-- Pulling a larger twisted frame back along a power of a transverse node factor recovers the smaller frame. -/
theorem twisted_frame_pullback_other_pow {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (rowLinearPolynomial g' 0 ^ m) e e'') = chartTransformedFamily g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (rowLinearPolynomial g' 0 ^ m).natDegree + e ≤ e + m := by
      have := HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le g' 0 m; omega
    rw [pow_succ', ← GradedMatrixCalculus.polynomial_mul_matrix_mul (rowLinearPolynomial g' 0) hp (e + (m + 1)), ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul]
    have hl : polynomialMulMatrix (rowLinearPolynomial g' 0) (e + m) (e + (m + 1)) = linearPolynomialMulMatrix (g' 0 0) (g' 0 1) (e + m) :=
      (linear_mul_matrix_eq_polynomial_mul _ _ _).symm
    rw [hl]
    erw [chart_family_linear_comap_eq hg hU h (e + m)]
    exact ih e (e + m) rfl

/-- A product of powers of factors transverse to the node pulls back the larger twisted frame to the original one. -/
theorem twisted_frame_pullback_other_prod_pow {k} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (constantSetExponent : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) S
    (hS : ∀ w ∈ S, g 0 0 * constantSetExponent w 0 1 - g 0 1 * constantSetExponent w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (chartTransformedFamily g U e'').pullbackTensorValuation (polynomialMulMatrix (∏ w ∈ S, rowLinearPolynomial (constantSetExponent w) 0 ^ s w) e e'') = chartTransformedFamily g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, GradedMatrixCalculus.polynomial_mul_one_square, SubspaceSystem.Sub.subspace_pullback_one]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, rowLinearPolynomial (constantSetExponent w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := natDegree_prod_le S (fun w ↦ rowLinearPolynomial (constantSetExponent w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (rowLinearPolynomial (constantSetExponent w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ ↦ HomogeneousPolynomialMatrices.row_linear_polynomial_pow_degree_le _ 0 _
      omega
    rw [← GradedMatrixCalculus.polynomial_mul_matrix_mul _ hp e'', ← SubspaceSystem.Sub.subspace_pullback_pullback_eq_mul,
      twisted_frame_pullback_other_pow hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw ↦ hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end ShuktaAnalysis
