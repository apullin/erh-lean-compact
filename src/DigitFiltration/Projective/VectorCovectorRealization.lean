module

public import DigitFiltration.Equivariance.RankedActions
public import DigitFiltration.Equivariance.LinearFrames
import PolynomialFiltration.GeneratedPairings
import Filtration.Valued.OppositePairings

/-! Defines primal and dual digit realizations and proves their incidence pairings and opposite-pair identities on biorthogonal frames. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}
/-- Realizes digit vectors and covectors as filtrations respecting the group action, scaling, duality, and basis convolution laws. -/
structure ProjectiveDigitRealization (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) where
  F : DigitVector p → M.F
  H : DigitCovector p → M.F
  vector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) d, d ≠ 0 → a.actOnFiltration2 g (F d) = F (g.1 d)
  covector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) φ, IsFiniteNonzeroCovector p φ → a.actOnFiltration2 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  covector_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).slopeMoment = 0
  opposite_pairs : ValuedFiltration.IsOppositeFiltration (F (e p 0)) (H (coordinateCovector p 0))
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  basis_vector_dual_pairing_zero : conePairing (F (e p 0)) (H (coordinateCovector p 1)) = 0
  basis_dual_pairing_zero : conePairing (H (coordinateCovector p 0)) (H (coordinateCovector p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  dual_basis_shear_box : H (coordinateCovector p 0 + coordinateCovector p 1) ⊞₂ H (coordinateCovector p 1) = H (coordinateCovector p 0) ⊞₂ H (coordinateCovector p 1)
/-- Realizes the digit vectors as filtrations satisfying equivariance, scale invariance, centering, and the basic orthogonality and shear laws. -/
structure PrimalDigitRealization (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) where
  F : DigitVector p → M.F
  vector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) d, d ≠ 0 → a.actOnFiltration2 g (F d) = F (g.1 d)
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).slopeMoment = 0
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
namespace ProjectiveDigitRealization
abbrev f (X : ProjectiveDigitRealization a) i := X.F (e p i)
abbrev h (X : ProjectiveDigitRealization a) i := X.H (coordinateCovector p i)
/-- A filtration lies in the parallel set of the opposite pair at the given basis index. -/
abbrev IsParallelToDigitBasis (X : ProjectiveDigitRealization a) (i : ℕ) (z : M.F) := ValuedFiltration.IsSplitAlongFiltration (X.f i) (X.h i) z
def Eqv (X Y : ProjectiveDigitRealization a) := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
/-- The first two basis filtrations and their duals in one realization lie in the parallel set of the first standard opposite pair in the other. -/
def AreCompatibleRealizations (X Y : ProjectiveDigitRealization a) :=
  Y.IsParallelToDigitBasis 0 (X.f 0) ∧ Y.IsParallelToDigitBasis 0 (X.h 0) ∧ Y.IsParallelToDigitBasis 0 (X.f 1) ∧ Y.IsParallelToDigitBasis 0 (X.h 1)
/-- Takes half the convolution of the vector and covector filtrations associated with a projective point. -/
def projectivePointFiltration (X : ProjectiveDigitRealization a) s := (1 / 2 : ℝ≥0) • (X.F (projectiveDigitVector s) ⊞₂ X.H
    (projectiveDigitCovector s))
/-- Pairs the zeroth standard vector filtrations of two realizations. -/
abbrev basisVectorPairing (X Y : ProjectiveDigitRealization a) := conePairing (X.f 0) (Y.f 0)
def V (X : ProjectiveDigitRealization a) := X.f 0 ⊞₂ X.f 1
def V' (X : ProjectiveDigitRealization a) := X.h 0 ⊞₂ X.h 1
variable {X Y Z : ProjectiveDigitRealization a}

section FrameComparisons
open ProjectivePlanePairs
variable {u v : DigitVector p} {φ ψ : DigitCovector p}
private theorem action_on_basis_vector_filtration (X : ProjectiveDigitRealization a) g i : a.actOnFiltration2 g (X.f i) = X.F (g.1 (e p i)) :=
  X.vector_equivariant g _ (digit_basis_vector_ne_zero i)

private theorem action_on_basis_dual_filtration (X : ProjectiveDigitRealization a) g i : a.actOnFiltration2 g (X.h i) = X.H (contragredientAction g (coordinateCovector p
    i)) :=
  X.covector_equivariant g _ (coordinate_covector_is_finite i)

/-- Records how the action carries the first two standard vector and covector filtrations to the components of a specified frame. -/
private structure FrameActionData (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (g : finitaryDigitAutomorphisms p) (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  f₀ : ∀ X : ProjectiveDigitRealization a, X.F u = a.actOnFiltration2 g (X.f 0)
  f₁ : ∀ X : ProjectiveDigitRealization a, X.F v = a.actOnFiltration2 g (X.f 1)
  h₀ : ∀ X : ProjectiveDigitRealization a, X.H φ = a.actOnFiltration2 g (X.h 0)
  h₁ : ∀ X : ProjectiveDigitRealization a, X.H ψ = a.actOnFiltration2 g (X.h 1)
/-- A single group element simultaneously realizes the four entries of a biorthogonal frame in every realization. -/
private theorem exists_action_realizing_frame (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (h : IsBiorthogonalPair u v φ ψ) : ∃ g, FrameActionData a g u v φ ψ := by
  have h₁ := inv_ne_zero h.first_diagonal_eval_ne_zero
  have h₂ := inv_ne_zero h.second_diagonal_eval_ne_zero
  obtain ⟨g, hNonnegativeOrCompatible, g1, hFirstDualImage, hSecondDualImage⟩ := IsBiorthogonalPair.exists_finitary_map_normalized_pair (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.integrable_point_from_shifted_base.smul h₁, h.integrable_shifted_point_from_base.smul h₂, by simp [h.first_diagonal_eval_ne_zero], by simp [h.second_diagonal_eval_ne_zero], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.first_diagonal_eval_ne_zero]) (by simp [h.second_diagonal_eval_ne_zero])
  exact ⟨g, ⟨fun X ↦ by rw [action_on_basis_vector_filtration, hNonnegativeOrCompatible], fun X ↦ by rw [action_on_basis_vector_filtration, g1],
    fun X ↦ by rw [action_on_basis_dual_filtration, hFirstDualImage, X.covector_smul_invariant _ _ h₁], fun X ↦ by rw [action_on_basis_dual_filtration, hSecondDualImage, X.covector_smul_invariant _ _ h₂]⟩⟩

private theorem action_preserves_filtration_pairing g x y : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y :=
  isometric_hom_map_innerProd_eq _ _ x y

/-- A single group element carries the first standard vector filtration to the realization of a given nonzero vector in every realization. -/
private theorem exists_action_from_first_vector (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (hu : u ≠ 0) : ∃ g, ∀ X : ProjectiveDigitRealization a, X.F u = a.actOnFiltration2 g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_biorthogonal_pair_of_vector hu
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, hg.f₀⟩

/-- A single group element carries the first standard dual filtration to the realization of a given finite nonzero covector in every realization. -/
private theorem exists_action_from_first_covector (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (hφ : IsFiniteNonzeroCovector p φ) :
    ∃ g, ∀ X : ProjectiveDigitRealization a, X.H φ = a.actOnFiltration2 g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := exists_biorthogonal_pair_of_covector hφ
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, hg.h₀⟩

/-- One group element takes the standard vector and dual filtrations to any given pair with nonzero evaluation in every realization. -/
private theorem exists_action_from_incident_pair (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (hφ : IsFiniteNonzeroCovector p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : ProjectiveDigitRealization a, X.F u = a.actOnFiltration2 g (X.f 0) ∧ X.H φ = a.actOnFiltration2 g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := exists_biorthogonal_extension_of_eval hφ h
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  exact ⟨g, fun X ↦ ⟨hg.f₀ X, hg.h₀ X⟩⟩

end FrameComparisons
open ProjectivePlanePairs

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := exists_action_from_first_vector a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsFiniteNonzeroCovector p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := exists_action_from_first_covector a hφ
  rw [hg X, hg Y, h.2]

theorem reversed_directions_are_opposite (X : ProjectiveDigitRealization a) {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) : ValuedFiltration.IsOppositeFiltration (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := exists_action_from_incident_pair a hφ h
  rw [(hg X).1, (hg X).2]
  exact (opposite_map_filtration _ _).mpr X.opposite_pairs

theorem realization_mean_zero_and_norm (X : ProjectiveDigitRealization a) {d} (hd : d ≠ 0) : (X.F d).slopeMoment = 0 := by
  obtain ⟨g, hg⟩ := exists_action_from_first_vector a hd
  rw [hg X]
  exact (isometric_hom_map_mean_eq _ _ _).trans X.mean

theorem dual_realization_mean_zero (X : ProjectiveDigitRealization a) {φ} (hφ : IsFiniteNonzeroCovector p φ) : (X.H φ).slopeMoment = 0 := by
  obtain ⟨g, hg⟩ := exists_action_from_first_covector a hφ
  rw [hg X]
  exact (isometric_hom_map_mean_eq _ _ _).trans (by rw [X.opposite_pairs.slopeMoment, X.mean, neg_zero])

theorem vector_realization_norm_eq (X : ProjectiveDigitRealization a) {d} (hd : d ≠ 0) : radialNorm (X.F d) = radialNorm (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_action_from_first_vector a hd
  rw [hg X]
  exact rank_hom_filtration_norm _ _ _

theorem covector_realization_norm_eq (X : ProjectiveDigitRealization a) {φ} (hφ : IsFiniteNonzeroCovector p φ) : radialNorm (X.H φ) = radialNorm (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_action_from_first_covector a hφ
  rw [hg X]
  exact (rank_hom_filtration_norm _ _ _).trans X.opposite_pairs.realization_norm_eq

private theorem basis_covector_eval_self_ne_zero j : coordinateCovector p j (e p j) ≠ 0 := (is_biorthogonal_pair_basis (Nat.succ_ne_self j).symm).first_diagonal_eval_ne_zero

private theorem basis_filtrations_are_opposite (X : ProjectiveDigitRealization a) (j : ℕ) : ValuedFiltration.IsOppositeFiltration (X.f j) (X.h j) := X.reversed_directions_are_opposite (coordinate_covector_is_finite j)
    (basis_covector_eval_self_ne_zero j)

private theorem basis_same_kind_pairings_zero (X : ProjectiveDigitRealization a) {i j} (h : i ≠ j) :
    conePairing (X.F (e p i)) (X.F (e p j)) = 0 ∧ conePairing (X.H (coordinateCovector p i)) (X.H (coordinateCovector p j)) = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a (is_biorthogonal_pair_basis (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, action_preserves_filtration_pairing, action_preserves_filtration_pairing]
  exact ⟨X.basis_vector_pairing_zero, X.basis_dual_pairing_zero⟩

private theorem second_vector_first_dual_pairing_zero (X : ProjectiveDigitRealization a) : conePairing (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a (is_biorthogonal_pair_basis one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, action_preserves_filtration_pairing]
  exact X.basis_vector_dual_pairing_zero

theorem realizations_compatible_self (X : ProjectiveDigitRealization a) : AreCompatibleRealizations X X :=
  ⟨X.opposite_pairs.is_split_along_opposite_left, X.opposite_pairs.is_split_along_opposite_right,
    (X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by rw [cone_pairing_comm, X.basis_vector_pairing_zero, second_vector_first_dual_pairing_zero, add_zero]),
    (X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by rw [cone_pairing_comm, X.basis_vector_dual_pairing_zero, cone_pairing_comm, X.basis_dual_pairing_zero, add_zero])⟩

open ValuedFiltration in
/-- Compatibility places all four filtrations of a biorthogonal frame in the parallel set of its first opposite pair in the other realization. -/
private theorem AreCompatibleRealizations.frame_components_mem_parallel_set (h : AreCompatibleRealizations X Y) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) :
    IsSplitAlongFiltration (Y.F u) (Y.H φ) (X.F u) ∧ IsSplitAlongFiltration (Y.F u) (Y.H φ) (X.H φ) ∧
      IsSplitAlongFiltration (Y.F u) (Y.H φ) (X.F v) ∧ IsSplitAlongFiltration (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(isometric_hom_preserves_convolution _ _).2 h.1, (isometric_hom_preserves_convolution _ _).2 h.2.1, (isometric_hom_preserves_convolution _ _).2 h.2.2.1, (isometric_hom_preserves_convolution
    _ _).2 h.2.2.2⟩

theorem AreCompatibleRealizations.symm (h : AreCompatibleRealizations X Y) : AreCompatibleRealizations Y X := by
  have h' := h.frame_components_mem_parallel_set (is_biorthogonal_pair_basis (p := p) (one_ne_zero (α := ℕ)))
  have k := mutual_filtration_parallelism X.opposite_pairs Y.opposite_pairs h.1 h.2.1
  have k' := mutual_filtration_parallelism X.opposite_pairs (basis_filtrations_are_opposite Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem AreCompatibleRealizations.congr {X' Y'} (h : AreCompatibleRealizations X Y) (hX : Eqv X X') (hY : Eqv Y Y') : AreCompatibleRealizations X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (digit_basis_vector_ne_zero 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (coordinate_covector_is_finite 1)).symm
  rw [AreCompatibleRealizations, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, IsParallelToDigitBasis, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

/-- A compatible vector filtration is parallel to the given opposite pair when its input lies in the covector kernel or the given vector line. -/
theorem AreCompatibleRealizations.vector_parallel_of_kernel_or_line (h : AreCompatibleRealizations X Y) {d φ v} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) (statusFlagWeight : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : ValuedFiltration.IsSplitAlongFiltration (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := exists_second_covector_of_annihilation hφ hd statusFlagWeight hf
    exact (h.frame_components_mem_parallel_set fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := exists_biorthogonal_extension_of_eval hφ hd
    rw [X.vector_smul_invariant c d (by rintro rfl; exact statusFlagWeight (zero_smul _ d))]
    exact (h.frame_components_mem_parallel_set fr).1

/-- A compatible dual filtration is parallel to the opposite pair when its covector annihilates the given vector or lies on the reference dual line. -/
theorem AreCompatibleRealizations.dual_parallel_of_kernel_or_line (h : AreCompatibleRealizations X Y) {d φ ψ} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : ValuedFiltration.IsSplitAlongFiltration (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := exists_second_vector_of_annihilation hφ hd hψ hf
    exact (h.frame_components_mem_parallel_set fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := exists_biorthogonal_extension_of_eval hφ hd
    rw [X.covector_smul_invariant c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.frame_components_mem_parallel_set fr).2.1

/-- Partial convolutions along any injective enumeration of the vector or dual basis have squared norm equal to their length times the common squared norm. -/
theorem reindexed_basis_sum_norm_sq (X : ProjectiveDigitRealization a) (ι : ℕ ↪ ℕ) (n) :
    radialNorm (partialConvolution (fun i ↦ X.f (ι i)) n) ^ 2 = radialNorm (X.f 0) ^ 2 * n ∧
      radialNorm (partialConvolution (fun i ↦ X.h (ι i)) n) ^ 2 = radialNorm (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h ↦ ι.injective.ne h.ne'
  exact ⟨partial_convolution_norm_sq_orthogonal (x' := fun i ↦ X.h (ι i)) (fun i ↦ basis_filtrations_are_opposite X _) (fun i ↦ X.vector_realization_norm_eq (digit_basis_vector_ne_zero
    _))
      (fun i k hk ↦ ⟨(basis_filtrations_are_opposite X _).to_param_constraints ((realizations_compatible_self X).vector_parallel_of_kernel_or_line (coordinate_covector_is_finite _) (basis_covector_eval_self_ne_zero _) (digit_basis_vector_ne_zero
        _)
        (.inl (is_biorthogonal_pair_basis (hi hk)).eq₁)), (basis_same_kind_pairings_zero X (hi hk)).1⟩) n,
    partial_convolution_norm_sq_orthogonal (x' := fun i ↦ X.f (ι i)) (fun i ↦ (basis_filtrations_are_opposite X _).symm) (fun i ↦ X.covector_realization_norm_eq
      (coordinate_covector_is_finite _))
      (fun i k hk ↦ ⟨(basis_filtrations_are_opposite X _).symm.to_param_constraints ((realizations_compatible_self X).dual_parallel_of_kernel_or_line (coordinate_covector_is_finite _) (basis_covector_eval_self_ne_zero _)
        (coordinate_covector_is_finite _) (.inl (is_biorthogonal_pair_basis (hi hk).symm).eq₁)).symm, (basis_same_kind_pairings_zero X (hi hk)).2⟩) n⟩

/-- All four vector and dual pairings between distinct standard indices of two realizations are nonpositive. -/
private theorem off_diagonal_frame_pairings_nonpos (X Y : ProjectiveDigitRealization a) : (conePairing (X.f 1) (Y.f 0) ≤ 0 ∧ conePairing (X.f 1) (Y.h 0) ≤ 0) ∧
    conePairing (X.h 1) (Y.f 0) ≤ 0 ∧ conePairing (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ ↦ exists_action_realizing_frame a (is_biorthogonal_pair_basis (p := p) (j := succIndexEmbedding i) (Nat.succ_ne_zero i).symm)
  have b := reindexed_basis_sum_norm_sq X succIndexEmbedding
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, radialNorm (partialConvolution x n) ^ 2 = radialNorm (X.f 0) ^ 2 * n)
    (he : ∀ i, conePairing (x i) ξ = conePairing (x 0) ξ) ↦ pairing_lower_bound_nonpos_of_growth (fun n ↦ (hb n).le) (fun i ↦ (he
      i).ge)
  refine ⟨⟨go (X.f ∘ succIndexEmbedding) _ (fun n ↦ (b n).1) fun i ↦ ?_, go (X.f ∘ succIndexEmbedding) _ (fun n ↦ (b n).1) fun
    i ↦ ?_⟩,
    go (X.h ∘ succIndexEmbedding) _ (fun n ↦ (b n).2) fun i ↦ ?_, go (X.h ∘ succIndexEmbedding) _ (fun n ↦ (b n).2) fun i ↦
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ conePairing (hg.f₁ X) (hg.f₀ Y)).trans (action_preserves_filtration_pairing g _ _),
    (congrArg₂ conePairing (hg.f₁ X) (hg.h₀ Y)).trans (action_preserves_filtration_pairing g _ _),
    (congrArg₂ conePairing (hg.h₁ X) (hg.f₀ Y)).trans (action_preserves_filtration_pairing g _ _),
    (congrArg₂ conePairing (hg.h₁ X) (hg.h₀ Y)).trans (action_preserves_filtration_pairing g _ _)]

/-- Records the matching, opposite, and off-diagonal pairing formulas of two realizations on a biorthogonal frame. -/
private structure BiorthogonalFramePairings (X Y : ProjectiveDigitRealization a) (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  matchingVectorPairing : conePairing (X.F u) (Y.F u) = basisVectorPairing X Y
  first_vector_dual_pairing_eq_neg : conePairing (X.F u) (Y.H φ) = -basisVectorPairing X Y
  HF : conePairing (X.H φ) (Y.F u) = -basisVectorPairing X Y
  HH : conePairing (X.H φ) (Y.H φ) = basisVectorPairing X Y
  second_vector_first_vector_pairing_zero : conePairing (X.F v) (Y.F u) = 0
  second_vector_first_dual_cross_zero : conePairing (X.F v) (Y.H φ) = 0
  second_dual_first_vector_pairing_zero : conePairing (X.H ψ) (Y.F u) = 0
  second_dual_first_dual_pairing_zero : conePairing (X.H ψ) (Y.H φ) = 0
/-- Records the pairings associated with the vector and covector components of a frame. -/
private theorem AreCompatibleRealizations.framePairingData (h : AreCompatibleRealizations X Y) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) : BiorthogonalFramePairings X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := exists_action_realizing_frame a fr
  have hIntersectionComparison := (X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 h.symm.1
  have hComplementaryIdentity := (Y.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 h.1
  have hDerivedCompatibility := (Y.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 h.2.1
  have hFourthComparison := (Y.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 h.2.2.1
  have hAuxiliaryInequality := (Y.opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 h.2.2.2
  have n := off_diagonal_frame_pairings_nonpos X Y
  rw [cone_pairing_comm (Y.f 0), cone_pairing_comm (Y.f 0)] at hIntersectionComparison
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, action_preserves_filtration_pairing, basisVectorPairing] <;> linarith

theorem AreCompatibleRealizations.vector_pairing_eq_basis_pairing (h : AreCompatibleRealizations X Y) {d} (hd : d ≠ 0) : conePairing (X.F d) (Y.F d) = basisVectorPairing X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_biorthogonal_pair_of_vector hd
  exact (h.framePairingData fr).matchingVectorPairing

theorem AreCompatibleRealizations.dual_pairing_eq_basis_pairing (h : AreCompatibleRealizations X Y) {φ} (hφ : IsFiniteNonzeroCovector p φ) : conePairing (X.H φ) (Y.H φ) = basisVectorPairing X Y := by
  obtain ⟨u, v, ψ, fr⟩ := exists_biorthogonal_pair_of_covector hφ
  exact (h.framePairingData fr).HH

/-- The mixed pairing of compatible realizations vanishes on zero evaluation and equals the negative reference pairing otherwise. -/
theorem AreCompatibleRealizations.vector_dual_pairing_eq_if (h : AreCompatibleRealizations X Y) {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : d ≠ 0) :
    conePairing (X.F d) (Y.H φ) = if φ d = 0 then 0 else -basisVectorPairing X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := exists_pair_of_covector_annihilates hφ hd h0
    exact (h.framePairingData fr).second_vector_first_dual_cross_zero
  · obtain ⟨v, ψ, fr⟩ := exists_biorthogonal_extension_of_eval hφ h0
    exact (h.framePairingData fr).first_vector_dual_pairing_eq_neg

theorem AreCompatibleRealizations.vector_pairing_eq_zero_of_independent (h : AreCompatibleRealizations X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    conePairing (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := exists_biorthogonal_pair_of_indep huv
  exact (h.framePairingData fr.symm).second_vector_first_vector_pairing_zero

theorem AreCompatibleRealizations.dual_pairing_eq_zero_of_independent (h : AreCompatibleRealizations X Y) {φ ψ} (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : conePairing (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := exists_biorthogonal_pair_of_dual_indep hφ hψ huv
  exact (h.framePairingData fr.symm).second_dual_first_dual_pairing_zero

private theorem filtration_action_convolution g x y : a.actOnFiltration2 g (x ⊞₂ y) = a.actOnFiltration2 g x ⊞₂ a.actOnFiltration2 g y :=
  map_filtration_convolution _ _ x y

private theorem vector_shear_box_eq (X : ProjectiveDigitRealization a) {u v} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_biorthogonal_pair_of_indep h
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_finitary_map_normalized_pair h₁ h₂
  rw [← map_add, ← X.vector_equivariant g _ (by simpa [projectiveDigitVector] using projective_vector_ne_zero ((1 : ZMod p) : OnePoint (ZMod
    p))), ← action_on_basis_vector_filtration, ← action_on_basis_vector_filtration,
    ← filtration_action_convolution, ← filtration_action_convolution, X.vector_basis_shear_box]

private theorem dual_shear_box_eq (X : ProjectiveDigitRealization a) {φ ψ} (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_biorthogonal_pair_of_dual_indep hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_finitary_map_normalized_pair h₁ h₂
  have hneg (φ : DigitCovector p) : (-1 : ZMod p) • φ = -φ := neg_one_smul (ZMod p) φ
  rw [← LinearMap.add_comp, ← X.covector_equivariant g _ (by
    simpa only [projectiveDigitCovector, hneg, neg_sub, sub_neg_eq_add, add_comm] using
      (projective_covector_is_finite ((-1 : ZMod p) : OnePoint (ZMod p))).smul
        (neg_ne_zero.mpr (one_ne_zero (α := ZMod p)))),
    ← action_on_basis_dual_filtration, ← action_on_basis_dual_filtration, ← filtration_action_convolution, ← filtration_action_convolution, X.dual_basis_shear_box]

/-- The convolution of the filtrations for an independent vector pair depends only on the spanned plane. -/
theorem vector_box_eq_of_span_eq (X : ProjectiveDigitRealization a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  pairing_eq_of_span_eq (P := ⊤) (B := fun u v ↦ X.F u ⊞₂ X.F v) (fun _ _ ↦ cone_box_comm _ _)
    (fun c u v hc ↦ by simp only [X.vector_smul_invariant c u hc]) (fun _ _ _ _ h ↦ X.vector_shear_box_eq h) trivial trivial
      h hs

/-- The convolution of two independent finite covector filtrations depends only on their span. -/
theorem dual_box_eq_of_span_eq (X : ProjectiveDigitRealization a) {u v u' v'} (hu : IsFiniteNonzeroCovector p u) (statusFlagWeight : IsFiniteNonzeroCovector p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  pairing_eq_of_span_eq (P := finiteCovectorSubmodule p) (B := fun u v ↦ X.H u ⊞₂ X.H v) (fun _ _ ↦ cone_box_comm _ _)
    (fun c u v hc ↦ by simp only [X.covector_smul_invariant c u hc])
    (fun _ hu _ statusFlagWeight h ↦ X.dual_shear_box_eq ⟨fun h0 ↦ h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 ↦ h.ne_zero 1 (by simpa using h0), statusFlagWeight⟩ h) hu.2 statusFlagWeight.2 h hs

open ValuedFiltration in
/-- Convolving the two vector and dual directions of a biorthogonal frame gives an opposite pair whose parallel set contains their common parallel points. -/
private theorem frame_box_opposite_and_parallel (X : ProjectiveDigitRealization a) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) :
    IsOppositeFiltration (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, IsSplitAlongFiltration (X.F u) (X.H φ) z → IsSplitAlongFiltration (X.F
      v) (X.H ψ) z →
      IsSplitAlongFiltration (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (realizations_compatible_self X).frame_components_mem_parallel_set fr
  have o := X.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero
  have o' := X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero
  rw [cone_box_comm (X.F u), cone_box_comm (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' ↦ o.mem_parallel_set_box_opposites o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem plane_filtrations_are_opposite (X : ProjectiveDigitRealization a) : ValuedFiltration.IsOppositeFiltration X.V X.V' :=
  (frame_box_opposite_and_parallel X (is_biorthogonal_pair_basis zero_ne_one)).1

open ValuedFiltration in
/-- The constant filtration pairs to zero with both members of an opposite pair when the subspace satisfies the stated stabilization condition. -/
theorem const_pairings_zero_of_stabilized_pairs (X : ProjectiveDigitRealization a) {χ : DigitCovector p} (hχ : χ = 0 ∨ IsFiniteNonzeroCovector p χ) {S}
    (h : ∀ v ψ, χ v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) S) {v ψ} (statusFlagWeight : χ v =
      0)
    (hψ : IsFiniteNonzeroCovector p ψ) (h' : ψ v ≠ 0) : conePairing (unitStep S) (X.F v) = 0 ∧ conePairing (unitStep S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := exists_translate_dist_sq_eq_two_norm_sq hχ hψ h'
  have c : ∀ n ≥ N, conePairing (unitStep S) (X.F (e p n)) = conePairing (unitStep S) (X.F v) ∧
      conePairing (unitStep S) (X.H (coordinateCovector p n)) = -conePairing (unitStep S) (X.F v) := by
    intro n hn
    obtain ⟨hVanishesAtBasisIndex, ψ', hψ', hv', hn'⟩ := hN n hn
    have hIntersectionComparison := h _ _ hVanishesAtBasisIndex hψ' hn'
    have hComplementaryIdentity := h _ _ statusFlagWeight hψ' hv'
    have hDerivedCompatibility := h _ _ hVanishesAtBasisIndex (coordinate_covector_is_finite n) (basis_covector_eval_self_ne_zero n)
    unfold IsSplitElement at hIntersectionComparison hComplementaryIdentity hDerivedCompatibility
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i ↦ i + N, add_left_injective N⟩
  have b := reindexed_basis_sum_norm_sq X ι
  have l1 := pairing_lower_bound_nonpos_of_growth (x := X.f ∘ ι) (ξ := unitStep S) (t := conePairing (unitStep S) (X.F v))
    (fun k ↦ (b k).1.le) fun i ↦ by rw [cone_pairing_comm ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have scaled_q_le_row_capacity := pairing_lower_bound_nonpos_of_growth (x := X.h ∘ ι) (ξ := unitStep S) (t := -conePairing (unitStep S) (X.F v))
    (fun k ↦ (b k).2.le) fun i ↦ by rw [cone_pairing_comm ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ statusFlagWeight hψ h'
  unfold IsSplitElement at k
  constructor <;> linarith

theorem projective_point_filtrations_opposite (X : ProjectiveDigitRealization a) {s t} (h : s ≠ t) : ValuedFiltration.IsOppositeFiltration (X.projectivePointFiltration s) (X.projectivePointFiltration t) := by
  have fr := is_biorthogonal_pair_projective h
  have k := (realizations_compatible_self X).frame_components_mem_parallel_set fr
  have o := (X.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero).box (X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm k.2.2.2 k.2.2.1
  rw [cone_box_comm (X.H (projectiveDigitCovector s))] at o
  exact o.smul _

/-- The matched and crossed mixed frame convolutions pair to twice the reference pairing and its negative. -/
private theorem AreCompatibleRealizations.pairing_mixed_frame_box_eq (h : AreCompatibleRealizations X Y) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) :
    conePairing (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * basisVectorPairing X Y ∧ conePairing (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * basisVectorPairing X Y) := by
  have P : ∀ {x y z : M.F}, ValuedFiltration.IsOppositeFiltration x y → ValuedFiltration.IsSplitAlongFiltration y x z → FlatLocus x y z := fun o k ↦ o.to_param_constraints k.symm
  have hBasisOppositePair := (X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm
  have hSecondDualOpposite := (Y.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm
  have hFirstDualOpposite := (Y.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero).symm
  have a1 := (realizations_compatible_self X).frame_components_mem_parallel_set fr.symm
  have a2 := h.symm.frame_components_mem_parallel_set fr.symm
  have a3 := h.frame_components_mem_parallel_set fr.symm
  have hPairingSelfFormula := (realizations_compatible_self Y).frame_components_mem_parallel_set fr.symm
  have val_table_size_le_pow := h.frame_components_mem_parallel_set fr
  have two_mul_denom_lt_pow := (realizations_compatible_self Y).frame_components_mem_parallel_set fr
  have t := h.framePairingData fr
  have t' := h.framePairingData fr.symm
  rw [FlatLocus.pairing_box_translate_expand hBasisOppositePair hSecondDualOpposite (P hBasisOppositePair a1.2.2.1) (P hBasisOppositePair a2.2.2.1) (P hBasisOppositePair a2.2.1) (P hSecondDualOpposite a3.2.2.1) (P hSecondDualOpposite
    hPairingSelfFormula.2.2.1)
      (P hSecondDualOpposite a3.2.1),
    FlatLocus.pairing_box_translate_expand hBasisOppositePair hFirstDualOpposite (P hBasisOppositePair a1.2.2.1) (P hBasisOppositePair a2.1) (P hBasisOppositePair a2.2.2.2) (P hFirstDualOpposite val_table_size_le_pow.1) (P hFirstDualOpposite two_mul_denom_lt_pow.2.2.1)
      (P hFirstDualOpposite val_table_size_le_pow.2.2.2)]
  constructor <;> linarith [t.matchingVectorPairing, t.second_dual_first_vector_pairing_zero, t'.second_vector_first_dual_cross_zero, t'.HH, t'.second_vector_first_vector_pairing_zero, t'.HF, t.first_vector_dual_pairing_eq_neg, t.second_dual_first_dual_pairing_zero]

/-- Every projective point has a distinct partner whose vector and covector filtrations give the two standard plane convolutions. -/
private theorem exists_projective_point_plane_pair (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : ProjectiveDigitRealization a,
    X.V = X.F (projectiveDigitVector s) ⊞₂ X.F (projectiveDigitVector t) ∧ X.V' = X.H (projectiveDigitCovector t) ⊞₂ X.H (projectiveDigitCovector s) := by
  have i := (is_biorthogonal_pair_basis (p := p) zero_ne_one).indep_generated_of_disjoint_supports
  have i' := (is_biorthogonal_pair_basis (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X ↦
      ⟨X.vector_box_eq_of_span_eq i ((span_digit_basis_eq_projective 0).trans (by rw [Set.pair_comm])),
        (X.dual_box_eq_of_span_eq (coordinate_covector_is_finite 0) (coordinate_covector_is_finite 1) i' (span_coordinate_covectors_eq_projective 0)).trans (cone_box_comm _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X ↦
      ⟨X.vector_box_eq_of_span_eq i (span_digit_basis_eq_projective c), X.dual_box_eq_of_span_eq (coordinate_covector_is_finite 0) (coordinate_covector_is_finite 1) i' (span_coordinate_covectors_eq_projective c)⟩⟩

/-- Projective point filtrations of compatible realizations pair to half the reference pairing on the diagonal and its negative off the diagonal. -/
theorem AreCompatibleRealizations.projective_pairing_eq_if (h : AreCompatibleRealizations X Y) (s t) [Decidable (s = t)] :
    conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = if s = t then basisVectorPairing X Y / 2 else -basisVectorPairing X Y / 2 := by
  rw [projectivePointFiltration, projectivePointFiltration, cone_pairing_smul_smul]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := exists_projective_point_plane_pair (a := a) s
    rw [(h.pairing_mixed_frame_box_eq (is_biorthogonal_pair_projective ht')).1]
    push_cast
    ring
  · rw [(h.pairing_mixed_frame_box_eq (is_biorthogonal_pair_projective hst)).2]
    push_cast
    ring

/-- For two distinct points, both point filtrations lie in the parallel set of the corresponding opposite pair in a compatible realization. -/
theorem AreCompatibleRealizations.point_filtrations_mem_parallel_set (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) :
    ValuedFiltration.IsSplitAlongFiltration (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) ∧ ValuedFiltration.IsSplitAlongFiltration (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration t) := by
  classical
  have o := Y.projective_point_filtrations_opposite hst
  refine ⟨(o.is_split_along_iff_pairing_sum_zero _).2 ?_, (o.is_split_along_iff_pairing_sum_zero _).2 ?_⟩ <;> rw [h.projective_pairing_eq_if, h.projective_pairing_eq_if] <;>
    simp [hst, Ne.symm hst] <;> ring

open ValuedFiltration in
/-- The projective point filtration and both of its components lie in the parallel set defined by the other realization’s plane filtrations. -/
theorem AreCompatibleRealizations.plane_parallel_set_contains_point_data (h : AreCompatibleRealizations X Y) (s) : IsSplitAlongFiltration Y.V Y.V' (X.projectivePointFiltration s) ∧
    IsSplitAlongFiltration Y.V Y.V' (X.F (projectiveDigitVector s)) ∧ IsSplitAlongFiltration Y.V Y.V' (X.H (projectiveDigitCovector s)) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_point_plane_pair (a := a) s
  have fr := is_biorthogonal_pair_projective hst
  have k := h.frame_components_mem_parallel_set fr
  have k' := h.frame_components_mem_parallel_set fr.symm
  obtain ⟨o, ok⟩ := frame_box_opposite_and_parallel Y fr
  rw [(hV Y).1, (hV Y).2]
  have hVectorComponentCompatibility := ok _ k.1 k'.2.2.1
  have hDualComponentCompatibility := ok _ k.2.2.2 k'.2.1
  exact ⟨o.is_split_along_smul (o.is_split_along_box hVectorComponentCompatibility hDualComponentCompatibility) _, hVectorComponentCompatibility, hDualComponentCompatibility⟩

private theorem half_smul_self_box (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := smul_box_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

/-- Convolving the point filtration with half the vector or dual plane filtration recovers the corresponding point component. -/
theorem point_box_half_plane_eq_components (X : ProjectiveDigitRealization a) (s) : X.projectivePointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projectiveDigitVector s) ∧
    X.projectivePointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projectiveDigitCovector s) := by
  obtain ⟨t, hst, hV⟩ := exists_projective_point_plane_pair (a := a) s
  have fr := is_biorthogonal_pair_projective hst
  have k := (realizations_compatible_self X).frame_components_mem_parallel_set fr
  have k' := (realizations_compatible_self X).frame_components_mem_parallel_set fr.symm
  have o := X.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero
  have o' := (X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm
  rw [(hV X).1, (hV X).2, projectivePointFiltration, ← smul_box_distrib, ← smul_box_distrib,
    FlatLocus.box_translate_cancel_opposites o' (o'.to_param_constraints k'.2.2.1.symm) (o'.to_param_constraints k'.2.2.1.symm), cone_box_comm (X.F _) (X.H _),
    cone_box_comm (X.H (projectiveDigitCovector t)), FlatLocus.box_translate_cancel_opposites o (o.to_param_constraints k.2.2.2) (o.to_param_constraints k.2.2.2), half_smul_self_box,
    half_smul_self_box]
  exact ⟨rfl, rfl⟩

theorem Eqv.projectivePointFiltration (h : Eqv X Y) (s) : X.projectivePointFiltration s = Y.projectivePointFiltration s := by
  rw [ProjectiveDigitRealization.projectivePointFiltration, ProjectiveDigitRealization.projectivePointFiltration, h.F (projective_vector_ne_zero s), h.H (projective_covector_is_finite s)]

private theorem filtration_morphism_smul g (t : ℝ≥0) x : a.actOnFiltration2 g (t • x) = t • a.actOnFiltration2 g x :=
  map_filtration_smul _ _ t x

open Equiv OnePoint in
/-- The indicated coordinate swap sends the zero and infinity point filtrations to half convolutions of the displayed basis components. -/
private theorem action_swap_zero_infty_point (X : ProjectiveDigitRealization a) (m : ℕ) :
    a.actOnFiltration2 (finitaryBasisSwap p 1 (m + 1)) (X.projectivePointFiltration (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.actOnFiltration2 (finitaryBasisSwap p 1 (m + 1)) (X.projectivePointFiltration infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (finitaryBasisSwap p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [finitaryBasisSwap, finitaryPermutationAction, e, swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (finitaryBasisSwap p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [finitaryBasisSwap, finitaryPermutationAction, e]
  have t0 : contragredientAction (finitaryBasisSwap p 1 (m + 1)) (coordinateCovector p 0) = coordinateCovector p 0 := by
    ext v
    simp [finitaryBasisSwap, finitaryPermutationAction, coordinateCovector, Finsupp.single_apply, swap_apply_eq_iff,
      swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : contragredientAction (finitaryBasisSwap p 1 (m + 1)) (coordinateCovector p 1) = coordinateCovector p (m + 1) := by
    ext v
    simp [finitaryBasisSwap, finitaryPermutationAction, coordinateCovector, Finsupp.single_apply, swap_apply_eq_iff]
  have v0 : X.F (projectiveDigitVector ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [projectiveDigitVector]
  have hObjectiveNonneg : X.H (projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    have hneg (φ : DigitCovector p) : (-1 : ZMod p) • φ = -φ := neg_one_smul (ZMod p) φ
    rw [show projectiveDigitCovector ((0 : ZMod p) : OnePoint (ZMod p)) =
      (-1 : ZMod p) • coordinateCovector p 1 by simp [projectiveDigitCovector, hneg]]
    exact X.covector_smul_invariant _ _ (neg_ne_zero.mpr one_ne_zero)
  have hInftyVectorFiltration : X.F (projectiveDigitVector (infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have hCoordinateIdentification : X.H (projectiveDigitCovector (infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [projectivePointFiltration, filtration_morphism_smul, filtration_action_convolution, v0, hObjectiveNonneg, action_on_basis_vector_filtration, action_on_basis_dual_filtration, s0, t1, cone_box_comm]
  · rw [projectivePointFiltration, filtration_morphism_smul, filtration_action_convolution, hInftyVectorFiltration, hCoordinateIdentification, action_on_basis_vector_filtration, action_on_basis_dual_filtration, s1, t0]

/-- Canonical averages over distant swaps of zero and infinity point filtrations converge to half of the respective basis filtrations. -/
theorem tendsto_point_swap_averages (X : ProjectiveDigitRealization a) (n : ℕ) :
    Tendsto (inductiveMean fun l ↦ a.actOnFiltration2 (finitaryBasisSwap p 1 (l + n + 1)) (X.projectivePointFiltration (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (inductiveMean fun l ↦ a.actOnFiltration2 (finitaryBasisSwap p 1 (l + n + 1)) (X.projectivePointFiltration OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l ↦ l + n + 1, fun i j h ↦ by simpa using h⟩
  have hSideCondition : ∀ l, ι l ≠ 0 := fun l ↦ Nat.succ_ne_zero _
  simp only [action_swap_zero_infty_point]
  have b := reindexed_basis_sum_norm_sq X ι
  exact ⟨tendsto_scaled_translated_average X.opposite_pairs (fun i ↦ X.opposite_pairs.to_param_constraints ((realizations_compatible_self X).dual_parallel_of_kernel_or_line (coordinate_covector_is_finite 0)
    (basis_covector_eval_self_ne_zero 0)
      (coordinate_covector_is_finite _) (.inl (is_biorthogonal_pair_basis (hSideCondition i)).eq₁))) (fun k ↦ (b k).2) _,
    tendsto_scaled_translated_average X.opposite_pairs.symm (fun i ↦ X.opposite_pairs.symm.to_param_constraints ((realizations_compatible_self X).vector_parallel_of_kernel_or_line (coordinate_covector_is_finite
      0)
      (basis_covector_eval_self_ne_zero 0) (digit_basis_vector_ne_zero _) (.inl (is_biorthogonal_pair_basis (hSideCondition i).symm).eq₁)).symm) (fun k ↦ (b k).1) _⟩

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
