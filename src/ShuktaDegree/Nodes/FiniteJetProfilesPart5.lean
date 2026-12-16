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

private theorem coeff_linear_pow (a b : A) n k :
    ((C a * X + C b) ^ n).coeff k = b ^ (n - k) * (n.choose k * a ^ k) := by
  have h := @comp_C_mul_X_coeff A _ ((X + C b) ^ n) a k
  rwa [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow, mul_assoc] at h

/-- Truncates the rows of the binary basis change matrix for the upper triangular matrix with diagonal entries one and the given scale. -/
def truncatedTriangularBasisMatrix (a c : A) q e := trunc A q e * homogeneousSubstitutionMatrix !![1, a; 0, c] e

theorem trunc_mul_apply_of_le {q} h {ι : Type} (t : Matrix (Fin e) ι A) j i :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc, Matrix.mul_apply, -Fin.val_castLE, ← Fin.val_castLE h j, Fin.val_inj, eq_comm]

theorem truncated_triangular_basis_apply {q : ℕ} (h : q ≤ e) (a c : A) j i :
    truncatedTriangularBasisMatrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  simp [truncatedTriangularBasisMatrix, trunc_mul_apply_of_le h, homogeneousSubstitutionMatrix,
    rowLinearPolynomial, ← C_pow, -map_pow, coeff_X_add_C_pow]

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
  unfold homogeneousSubstitutionMatrix rowLinearPolynomial
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have : x.1 + x.2 = j.1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_linear_pow, mul_assoc]
  exact (pow_dvd_pow _ (by omega)).mul_right _

end Ring

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_map_const_product_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (coordinateProduct U).map t ≤ coordinateProduct V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff V _).2 fun k ↦ ?_
  simp only [generated_subspace_action_apply, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hki : t k i = 0
  · simp [hki, ← Pi.zero_def]
  · exact Submodule.smul_mem _ _ (h k i hki ((mem_coordinate_product_iff U x).1 hx i))

/-- Forms the product of filtration steps at the descending coefficient levels for a specified radius and jet order. -/
def jetCoefficientProduct (z : M.F) (R e : ℕ) := coordinateProduct fun j : Fin e ↦ z.step (R - j)
def chartTransformedFamily (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (jetCoefficientProduct z R e).map (homogeneousSubstitutionMatrix g e)

variable {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem adapted_jet_one_eq_coefficient_product : chartTransformedFamily 1 z R e = jetCoefficientProduct z R e := by
  simp [chartTransformedFamily, homogeneous_substitution_matrix_one]

private theorem jet_steps_monotone : Monotone (fun j : ℕ ↦ z.step (R - j)) :=
  fun _ _ h ↦ z.anti (by gcongr)

open GeneratedPolynomialSpaces (row_basis_product_eq_of_row_smul)

open Matrix in
/-- A bounded adapted jet space is the pullback of the finite step space under the triangular basis truncation. -/
theorem node_jet_eq_triangular_comap {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : IsBoundedIntegralFiltration z R) (he : 2 * R ≤ e) :
    chartTransformedFamily g z R e = (integralStepWindow z R).pullbackTensorValuation (truncatedTriangularBasisMatrix a c (2 * R) e) := by
  let γ := !![1, a; 0, c]
  have hd : γ.det ≠ 0 := by simpa [γ, det_fin_two_of] using hc
  have hr : (g * γ) 0 = c • (1 : Matrix (Fin 2) (Fin 2) K) 0 := by
    ext i
    fin_cases i <;> simp [γ, mul_apply, Fin.sum_univ_two, h, mul_comm]
  rw [← GradedMatrixCalculus.pullback_map_eq_of_det_ne (homogeneous_substitution_det_ne_zero hd e)
    (chartTransformedFamily g z R e), truncatedTriangularBasisMatrix, ← subspace_pullback_pullback_eq_mul]
  congr 1
  rw [chartTransformedFamily, subspace_map_map_eq_mul, ← homogeneous_substitution_matrix_mul]
  exact (row_basis_product_eq_of_row_smul (by simp) (by simpa [det_mul] using mul_ne_zero hg hd) hr jet_steps_monotone e).trans
    (adapted_jet_one_eq_coefficient_product.trans
      (PolynomialFamilyGeneration.coordinate_family_eq_comap_trunc jet_steps_monotone
        (by simpa [two_mul, sub_add_eq_sub_sub] using hz.2.1) e))

variable {k} {D D' : DivisorFiltrationData M k}

theorem sections_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.divisorConstrainedLevel e = D.divisorConstrainedLevel e := by
  simp only [DivisorFiltrationData.divisorConstrainedLevel, hz, hR]
  exact iInf_congr fun v ↦ row_basis_product_eq_of_row_smul (D.det v) (D'.det v)
    (c := 1) (by simpa using hg v) jet_steps_monotone e

open DivisorFiltrationData in
/-- Matching first node rows, filtrations, and radii preserve the off-node condition and the associated fiber filtration. -/
theorem fiber_eq_of_node_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p} (hp : D.IsOffDivisor p) : D'.IsOffDivisor p ∧ D'.evaluationFiber p = D.evaluationFiber p := by
  have hoff : D'.IsOffDivisor p :=
    ⟨hp.1, fun v ↦ by simpa only [windowLogLinearForm, hg] using hp.2 v⟩
  refine ⟨hoff, ValuedFiltration.ext (funext fun a ↦ ?_)⟩
  rw [D'.divisor_evaluation_filtration_step hoff, D.divisor_evaluation_filtration_step hp,
    show D'.signedRelRank a = D.signedRelRank a by simp only [signedRelRank, totalWindowRadius, hR],
    sections_eq_of_node_rows_eq hg hz hR]

open Fin in
/-- Adding the last node imposes its jet constraint by intersection with the section space of the preceding nodes. -/
theorem sections_succ_eq_inf_last (D : DivisorFiltrationData M (k + 1)) (D₀ : DivisorFiltrationData M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) e :
    D.divisorConstrainedLevel e = D₀.divisorConstrainedLevel e ⊓ chartTransformedFamily (D.g (last k)) (D.z (last k)) (D.R (last k)) e := by
  unfold DivisorFiltrationData.divisorConstrainedLevel
  rw [← finSuccEquivLast.symm.iInf_comp, iInf_option, inf_comm]
  simp only [finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, hz, hR]
  congr 1
  exact iInf_congr fun v ↦ (row_basis_product_eq_of_row_smul (D.det _) (D₀.det v)
    (c := 1) (by simpa using hg v) jet_steps_monotone e).symm

/-- Once the jet length reaches twice the total radius, section rank is the sum of node contributions plus the free tail rank. -/
theorem rank_sections_of_total_radius_le (D : DivisorFiltrationData M k) (he : 2 * D.totalWindowRadius ≤ e) :
    RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel e) = (e - 2 * D.totalWindowRadius) * M.totalValuation + ∑ v, ((D.z v).slopeMoment + D.R v * M.totalValuation) := by
  have h := D.rank_divisor_level_above_width (e - 2 * D.totalWindowRadius)
  rwa [Nat.sub_add_cancel he, Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat] at h

theorem rank_integral_jet_eq_mean_add_radius (hz : IsBoundedIntegralFiltration z R) : RankedSubspaceSystem.subspaceRank (integralStepWindow z R) = z.slopeMoment + R * M.totalValuation := by
  rw [hz.degree_realization_endpoint_identity, integralStepWindow, rank_coordinate_product_eq_sum, Finset.sum_range]

end AbcNodePairings
end Shukta
