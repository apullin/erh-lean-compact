module

public import DigitFiltration.Equivariance.LinearFrames

/-! Shows that a finitary automorphism carries the standard vector and covector to any normalized incident pair. -/

@[expose] public section

open Filter
noncomputable section
namespace Shukta.DigitFiltrations.DigitRealizationLemmas
variable {p : ℕ} [Fact p.Prime]

theorem first_two_digit_basis_add_ne_zero : e p 0 + e p 1 ≠ 0 := fun h ↦ by simpa using congrArg (coordinateCovector p 0) h
theorem coordinate_dual_add_first_two_basis : coordinateDualCovector (e p 0 + e p 1) = coordinateCovector p 0 + coordinateCovector p 1 := by
  rw [coordinate_dual_add, coordinate_dual_basis, coordinate_dual_basis]
theorem is_finite_covector_add_first_two : IsFiniteNonzeroCovector p (coordinateCovector p 0 + coordinateCovector p 1) :=
  coordinate_dual_add_first_two_basis (p := p) ▸ coordinate_dual_is_finite_of_ne_zero first_two_digit_basis_add_ne_zero
theorem coeff_vector_add_first_two_covectors : covectorCoefficientVector (coordinateCovector p 0 + coordinateCovector p 1) = e p 0 + e p 1 :=
  coordinate_dual_add_first_two_basis (p := p) ▸ coeff_vector_coordinate_dual first_two_digit_basis_add_ne_zero
theorem is_finite_covector_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ} : IsFiniteNonzeroCovector p (c • φ) ↔ IsFiniteNonzeroCovector p φ :=
  ⟨fun h ↦ inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h ↦ h.smul hc⟩
theorem covector_coeff_vector_smul {c : ZMod p} (hc : c ≠ 0) {φ} (h : IsFiniteNonzeroCovector p φ) :
    covectorCoefficientVector (c • φ) = c • covectorCoefficientVector φ := by
  rw [← coeff_vector_coordinate_dual (smul_ne_zero hc (covector_coeff_vector_ne_zero h)), coordinate_dual_smul, coordinate_dual_coeff_vector h]
theorem embed_digit_covector_smul ι (c : ZMod p) (φ : DigitCovector p) : embedDigitCovector ι (c • φ) = c • embedDigitCovector ι φ := rfl

theorem exists_coord_ne_zero_of_vector_ne_zero {v} (statusFlagWeight : v ≠ 0) : ∃ i, coordinateCovector p i v ≠ 0 :=
  not_forall.1 fun h ↦ statusFlagWeight (Finsupp.ext h)

theorem exists_apply_ne_zero_of_finite_covector {φ} (hφ : IsFiniteNonzeroCovector p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h ↦ hφ.1 (LinearMap.ext h)

/-- A finitary automorphism maps the first basis vector and covector to the given vector and its normalized incident covector. -/
theorem exists_finitary_map_incident_pair {v} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v ∧ contragredientAction g (coordinateCovector p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 1) (fun _ ↦ v) (fun _ ↦ (φ v)⁻¹ • φ)
    (fun _ ↦ hφ.smul (inv_ne_zero h)) (fun i j ↦ by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem exists_measure_of_antitone_slices ι : ∃ g : finitaryDigitAutomorphisms p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = embedDigitVector ι v) ∧
    ∀ φ ∈ [coordinateCovector p 0, coordinateCovector p 1, coordinateCovector p 0 + coordinateCovector p 1], contragredientAction g φ = embedDigitCovector ι φ := by
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame (n := 2) (fun i ↦ e p (ι i)) (fun i ↦ coordinateCovector p (ι i))
    (fun _ ↦ coordinate_covector_is_finite _) (fun i j ↦ by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (embed_coordinate_covector ι 0).symm
  have b := h1.2.trans (embed_coordinate_covector ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩



end Shukta.DigitFiltrations.DigitRealizationLemmas
