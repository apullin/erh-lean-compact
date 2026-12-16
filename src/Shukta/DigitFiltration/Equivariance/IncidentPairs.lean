module

public import Shukta.DigitFiltration.Equivariance.LinearFrames

/-! Shows that a finitary automorphism carries the standard vector and covector to any normalized incident pair. -/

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
