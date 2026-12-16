module

public import PolynomialFiltration.GeneratedPairings
public import Filtration.Partition.QuantileGeometry
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization

/-! Bounds local evaluations by finite jet profiles, telescopes origin evaluation defects, and computes ranks of sections subject to node constraints. -/

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Shukta
namespace AbcNodePairings
open PolynomialFiltrations SubspaceSystem.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem pow_dvd_linear_polynomial_pow_coeff (a b : A) n k :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem pow_dvd_binary_basis_entry (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ homogeneousSubstitutionMatrix g e i j := by
  unfold homogeneousSubstitutionMatrix rowLinearPolynomial
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_linear_polynomial_pow_coeff _ _ _ _)

theorem binary_basis_matrix_eq_zero_of_lt (h : g 0 1 = 0) {i j} (hij : i < j) : homogeneousSubstitutionMatrix g e i j = 0 := by
  have hdvd := pow_dvd_binary_basis_entry (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem triangular_binary_basis_apply (a c : A) j i :
    homogeneousSubstitutionMatrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [homogeneousSubstitutionMatrix, rowLinearPolynomial]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

/-- Truncates the rows of the binary basis change matrix for the upper triangular matrix with diagonal entries one and the given scale. -/
def truncatedTriangularBasisMatrix (a c : A) q e := trunc A q e * homogeneousSubstitutionMatrix !![1, a; 0, c] e

private theorem trunc_eq_castLE_reindex {q} h : trunc A q e = reindexMatrix A (Fin.castLE h) := by
  ext j i
  simp only [trunc, reindexMatrix, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem trunc_mul_apply_of_le {q} h {ι : Type} (t : Matrix (Fin e) ι A) j i :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc_eq_castLE_reindex h, Matrix.mul_apply, reindexMatrix]

theorem truncated_triangular_basis_apply {q : ℕ} (h : q ≤ e) (a c : A) j i :
    truncatedTriangularBasisMatrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [truncatedTriangularBasisMatrix, trunc_mul_apply_of_le h, triangular_binary_basis_apply]
  rfl

theorem cast_int_truncated_triangular_basis {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    castIntMatrix ℚ (truncatedTriangularBasisMatrix (a : ℤ) c q e) = truncatedTriangularBasisMatrix (a : ℚ) c q e := by
  ext j i
  simp [castIntMatrix, truncated_triangular_basis_apply h]

/-- The appropriate power of the transformed node coordinate divides each entry of the truncated basis product. -/
theorem node_linear_eval_pow_dvd_basis_entry {q : ℕ} (h : q ≤ e) a c j i :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncatedTriangularBasisMatrix a c q e * homogeneousSubstitutionMatrix g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [truncatedTriangularBasisMatrix, Matrix.mul_assoc, ← homogeneous_substitution_matrix_mul, trunc_mul_apply_of_le h, ← hg]
  exact pow_dvd_binary_basis_entry (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_const_product_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (coordinateProduct U).map t ≤ coordinateProduct V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff V _).2 fun k ↦ ?_
  simp only [generated_subspace_action_apply]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((mem_coordinate_product_iff U x).1 hx i))

/-- Forms the product of filtration steps at the descending coefficient levels for a specified radius and jet order. -/
def jetCoefficientProduct (z : M.F) (R e : ℕ) := coordinateProduct fun j : Fin e ↦ z.step (R - j)
def chartTransformedFamily (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (jetCoefficientProduct z R e).map (homogeneousSubstitutionMatrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem adapted_jet_one_eq_coefficient_product : chartTransformedFamily 1 z R e = jetCoefficientProduct z R e := by
  simp [chartTransformedFamily, homogeneous_substitution_matrix_one]

open Matrix in
theorem adapted_jet_le_of_proportional_rows (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    chartTransformedFamily g' z R e ≤ chartTransformedFamily g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [inv_def, adjugate_fin_two, Ring.inverse_eq_inv']
    simp [mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold chartTransformedFamily
  rw [← nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), homogeneous_substitution_matrix_mul,
    ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (matrix_map_const_product_le fun _ _ hki ↦ z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt ↦ hki (binary_basis_matrix_eq_zero_of_lt hτ hlt))) _))

theorem adapted_jet_eq_of_proportional_rows (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    chartTransformedFamily g' z R e = chartTransformedFamily g z R e :=
  le_antisymm (adapted_jet_le_of_proportional_rows hg h) (adapted_jet_le_of_proportional_rows hg' (by linear_combination -h))

open Matrix in
theorem adapted_jet_comap_basis_change (hγ : γ.det ≠ 0) : (chartTransformedFamily (g * γ) z R e).pullbackTensorValuation (homogeneousSubstitutionMatrix γ e) = chartTransformedFamily g z R e := by
  have hu := isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hγ e)
  unfold chartTransformedFamily
  rw [homogeneous_substitution_matrix_mul, ← subspace_map_map_eq_mul,
    subspace_map_eq_pullback_inverse (mul_nonsing_inv _ hu) (nonsing_inv_mul _ hu),
    subspace_pullback_pullback_eq_mul, nonsing_inv_mul _ hu, subspace_pullback_one]

theorem jet_product_eq_trunc_comap (hz : IsBoundedIntegralFiltration z R) (he : 2 * R ≤ e) :
    jetCoefficientProduct z R e = (integralStepWindow z R).pullbackTensorValuation (trunc K (2 * R) e) := by
  ext x
  rw [trunc_eq_castLE_reindex he, mem_pullback_reindex_matrix, integralStepWindow, mem_coordinate_product_iff, jetCoefficientProduct, mem_coordinate_product_iff]
  refine ⟨fun hx i ↦ by simpa using hx (i.castLE he), fun hx j ↦ ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

open Matrix in
/-- A bounded adapted jet space is the pullback of the finite step space under the triangular basis truncation. -/
theorem node_jet_eq_triangular_comap {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : IsBoundedIntegralFiltration z R) (he : 2 * R ≤ e) :
    chartTransformedFamily g z R e = (integralStepWindow z R).pullbackTensorValuation (truncatedTriangularBasisMatrix a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [mul_apply, Fin.sum_univ_two, h, mul_comm]
  have hMatrixDetNeZero : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [det_mul] using mul_ne_zero hg hγ
  rw [truncatedTriangularBasisMatrix, ← adapted_jet_comap_basis_change (g := g) hγ, adapted_jet_eq_of_proportional_rows (g := 1) (by simp) hMatrixDetNeZero (by rw [h0]; simp),
    adapted_jet_one_eq_coefficient_product, jet_product_eq_trunc_comap hz he, subspace_pullback_pullback_eq_mul]

variable {k} {D D' : DivisorFiltrationData M k}

theorem node_subspace_eq_coefficient_preimage (D : DivisorFiltrationData M k) (e : ℕ) : D.divisorConstrainedLevel e = ⨅ v, chartTransformedFamily (D.g v) (D.z v) (D.R v) e := rfl

theorem sections_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.divisorConstrainedLevel e = D.divisorConstrainedLevel e := by
  rw [node_subspace_eq_coefficient_preimage, node_subspace_eq_coefficient_preimage, hz, hR]
  exact iInf_congr fun v ↦ adapted_jet_eq_of_proportional_rows (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

open DivisorFiltrationData in
/-- Matching first node rows, filtrations, and radii preserve the off-node condition and the associated fiber filtration. -/
theorem fiber_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p} (hp : D.IsOffDivisor p) : D'.IsOffDivisor p ∧ D'.evaluationFiber p = D.evaluationFiber p := by
  have hoff : D'.IsOffDivisor p :=
    ⟨hp.1, fun v ↦ by simpa only [windowLogLinearForm, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.signedRelRank = D.signedRelRank := funext fun a ↦ by simp only [signedRelRank, totalWindowRadius, hR]
  refine ⟨hoff, ValuedFiltration.ext (funext fun a ↦ ?_)⟩
  rw [D'.divisor_evaluation_filtration_step hoff, D.divisor_evaluation_filtration_step hp, hidx, sections_eq_of_node_rows_eq hg hz hR]

open Fin in
/-- Adding the last node imposes its jet constraint by intersection with the section space of the preceding nodes. -/
theorem sections_succ_eq_inf_last (D : DivisorFiltrationData M (k + 1)) (D₀ : DivisorFiltrationData M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) e :
    D.divisorConstrainedLevel e = D₀.divisorConstrainedLevel e ⊓ chartTransformedFamily (D.g (last k)) (D.z (last k)) (D.R (last k)) e := by
  have h₀ : ∀ v, chartTransformedFamily (D₀.g v) (D₀.z v) (D₀.R v) e =
      chartTransformedFamily (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v ↦ by
    rw [hz, hR]
    exact adapted_jet_eq_of_proportional_rows (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [node_subspace_eq_coefficient_preimage, node_subspace_eq_coefficient_preimage]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v ↦ iInf_le _ _) (iInf_le _ _)) (le_iInf fun v ↦ ?_)
  induction v using lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

/-- Once the jet length reaches twice the total radius, section rank is the sum of node contributions plus the free tail rank. -/
theorem rank_sections_of_total_radius_le (D : DivisorFiltrationData M k) (he : 2 * D.totalWindowRadius ≤ e) :
    RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel e) = (e - 2 * D.totalWindowRadius) * M.totalValuation + ∑ v, ((D.z v).slopeMoment + D.R v * M.totalValuation) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.rank_divisor_level_above_width d]
  push_cast
  ring

theorem rank_integral_jet_eq_mean_add_radius (hz : IsBoundedIntegralFiltration z R) : RankedSubspaceSystem.subspaceRank (integralStepWindow z R) = z.slopeMoment + R * M.totalValuation := by
  rw [hz.degree_realization_endpoint_identity, integralStepWindow, rank_coordinate_product_eq_sum, Finset.sum_range]

end AbcNodePairings
end Shukta
