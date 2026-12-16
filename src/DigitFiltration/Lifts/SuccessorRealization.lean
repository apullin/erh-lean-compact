module

public import DigitFiltration.Lifts.AdaptedResidueBases

/-! Splits embedded successor lifts into a base term and weighted residue line and proves closure under squared-integral limits of the weights. -/

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space SuccessorBasisFiltrations LiftBasisCoordinates

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

section WeightOperations

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem IsDigitWeight.integrable_of_moment_or_weight (hγ : IsDigitWeight p γ) : Integrable (fun μ ↦ (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ ↦ by simpa using hC ⟨μ, hμ, rfl⟩)

theorem IsDigitWeight.quantile_linear_comb_normSq (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, IsDigitWeight p δ → IsDigitWeight p δ' →
      Integrable (fun μ ↦ (δ μ : ℝ) * δ' μ) m := fun h h' ↦ by
    simpa using IsDigitWeight.integrable_of_moment_or_weight hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end WeightOperations

namespace DigitFiltrationModel

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {γ γ'} (hγ : IsDigitWeight p γ)
  (hγ' : IsDigitWeight p γ')

theorem realization_zero_test_function {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [zero_smul_cone_point] using B.vector_smul_invariant (IsDigitWeight.const 1) 0 hd

include hγ hγ'

/-- The squared distance between two realizations on the same line is the integral of the squared weight difference. -/
theorem weighted_line_dist_sq_eq_l2 {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, B.vector_pairing_eq_basis_pairing hγ hγ hd, B.vector_pairing_eq_basis_pairing hγ' hγ' hd, B.vector_pairing_eq_basis_pairing hγ hγ' hd,
    IsDigitWeight.quantile_linear_comb_normSq B.measure_compl_digit_interval hγ hγ']

end DigitFiltrationModel

open Finsupp in
theorem LiftBasisCoordinates.linear_independent_sheared_basis_pair (c : ZMod p) : LinearIndependent (ZMod p)
    ![(single 0 1 + c • single 1 1 : DigitVector p), single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  have h0 := congrArg (fun f ↦ f 0) hst; have h1 := congrArg (fun f ↦ f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

open Finsupp in
/-- When one weight is pointwise smaller, shearing its line by the second basis vector preserves convolution with the second weighted line. -/
theorem DigitFiltrationModel.projective_line_box_shear_of_weight_le {M} (B : DigitFiltrationModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
    (hγ' : IsDigitWeight p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (single 0 1 + single 1 1) ⊞₂ B.F γ' (single 1 1) =
      B.F γ (single 0 1) ⊞₂ B.F γ' (single 1 1) := by
  set a : DigitVector p := single 0 1
  set b : DigitVector p := single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.subtractProfiles hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.F_add_weight_eq_box hγ hδ e1]
    exact B.F_congr_on_measure_support hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.measure_compl_digit_interval).mono
      fun μ hμ ↦ by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : IsFiniteNonzeroCovector p (coordinateCovector p 1 - coordinateCovector p 0) :=
    ⟨fun h0 ↦ by simpa [e, coordinateCovector] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm ↦ by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.flat_reindex_sumSumSumComm ![a + b, b]
    ![coordinateCovector p 0, coordinateCovector p 1 - coordinateCovector p 0] (fun α ↦ by fin_cases α <;> simp [coordinate_covector_is_finite, fin])
    fun α β ↦ by fin_cases α <;> fin_cases β <;> simp [coordinateCovector, a, b]
  obtain ⟨K', f', k', -⟩ := B.flat_reindex_sumSumSumComm ![a, b]
    ![coordinateCovector p 0, coordinateCovector p 1] (fun α ↦ by fin_cases α <;> simp [coordinate_covector_is_finite])
    fun α β ↦ by fin_cases α <;> fin_cases β <;> simp [coordinateCovector, a, b]
  rw [eq, ← f.box_assoc_on_compatible_points (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.vector_basis_shear_box hγ (by simpa [a, b] using linear_independent_sheared_basis_pair (p := p) 1),
    f'.box_assoc_on_compatible_points (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

open FlatLocus in
private theorem projectiveLineSubspace {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.FlatLocus n n' x) (hy : MetricCone.FlatLocus n n' y) (hx0 : conePairing n x = 0)
    (hy0 : conePairing n y = 0) (a b : ℝ≥0) :
    conePairing (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * conePairing n n + conePairing x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := mem_flat_locus_of_box_eq_zero h
  have hShiftedBoxCompatible := ((hn.smul a).box h hx).flat_locus_smul_directions b
  refine ⟨?_, ?_⟩
  · rw [cone_box_comm (b • n), pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero h b) (hy.flat_locus_smul_directions b) hShiftedBoxCompatible, cone_pairing_comm _ y,
      cone_pairing_comm _ (b • n), cone_box_comm (a • n),
      pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero h a) (hx.flat_locus_smul_directions a) (hy.flat_locus_smul_directions a),
      pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero h a) (hx.flat_locus_smul_directions a) ((hn.smul b).flat_locus_smul_directions a)]
    simp only [cone_pairing_smul_left, cone_pairing_smul_right]
    rw [cone_pairing_comm y n, hy0, hx0, cone_pairing_comm y x]
    ring
  · rw [cone_box_comm (b • n) y, ← box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero h b) hShiftedBoxCompatible (hy.flat_locus_smul_directions b), cone_box_comm (a • n) x,
      cone_box_comm (x ⊞₂ a • n) y, ← box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero h a) (hy.flat_locus_smul_directions a) (hx.flat_locus_smul_directions a),
      (box_smul_opposite_cancel h (hy.box h hx) a b).1, cone_box_comm (y ⊞₂ x), cone_box_comm y x]

private theorem box_assoc_of_orthogonal_opposite {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : MetricCone.FlatLocus n n' x) (hy : MetricCone.FlatLocus n n' y) (hx0 : conePairing n x = 0)
    (hy0 : conePairing n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [zero_smul_cone_point] using (projectiveLineSubspace h hx hy hx0 hy0 a 0).2

namespace SuccessorFiltrationRealization

variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {g : PrimePowerFinitaryAut p j}

def IsTableOrthogonal g y :=
  ∀ i, MetricCone.FlatLocus (O.G' (basisImage g i)) (O.erasedBasisLimit g i) y ∧ conePairing (O.G' (basisImage g i)) y = 0

omit [W.IsDense] in
theorem embedding_preserves_nnreal_smul (c : ℝ≥0) u : O.gradedTarget (c • u) = c • O.gradedTarget u := O.T.embedding_preserves_nnreal_smul c u

include h hG

section shearMatchedClosure

variable {u u' : W.M.F} (hu : u ∈ shearMatchedClosure G g) (hu' : u' ∈ shearMatchedClosure G g)

include hu hu'

theorem embedding_box_on_matched_closure : O.gradedTarget (u ⊞₂ u') = O.gradedTarget u ⊞₂ O.gradedTarget u' := (embedding_preserves_matched_geometry h hG O.T hu hu').2.1

theorem embedding_pairing_on_matched_closure : conePairing (O.gradedTarget u) (O.gradedTarget u') = conePairing u u' := (embedding_preserves_matched_geometry h hG O.T hu hu').2.2

theorem embedding_dist_eq_on_matched_closure : dist (O.gradedTarget u) (O.gradedTarget u') = dist u u' := (embedding_preserves_matched_geometry h hG O.T hu hu').1

theorem embedding_inj_on_matched_closure (e : O.gradedTarget u = O.gradedTarget u') : u = u' := by
  rw [← dist_eq_zero, ← O.embedding_dist_eq_on_matched_closure h hG hu hu', e, dist_self]

end shearMatchedClosure

omit O in
theorem up_filtration_self_pairing {L} (hL : IsLocallyUniform L) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L) = j * windowLogWidth η := by
  rw [cone_pairing_self, PrimePowerFiltration.up, hG.radial_norm_sq_eq_weighted_rank_sum h (hL.comp (equal_fiber_sizes_truncate j.le_succ))]

omit O in
theorem up_coord_eventually_shear_matched g i :
    IsEventuallyShearMatched G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (evalEvenResidueVector (basisImage g i))) := by
  simpa using (scaled_successor_and_up_shear_matched h hG g i 1).2

omit O in
theorem full_coord_eventually_shear_matched g i :
    IsEventuallyShearMatched G g (Finsupp.single i (1 : ℝ≥0)) (kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i))) := by
  simpa [assembledFiltration, finset_box_fold_singleton, (even_basis_block_is_coordinate g i).top, realizeFiltration, Real.toNNReal_of_nonpos, zero_smul_cone_point]
    using signed_model_eventually_shear_matched h hG g (Finsupp.single i 1)

theorem embedded_lift_self_pairing g i : conePairing (O.G' (basisImage g i)) (O.G' (basisImage g i)) = j * windowLogWidth η := by
  rw [cone_pairing_self, O.embedding_preserves_filtration_norm, ← cone_pairing_self, up_filtration_self_pairing h hG (transformed_even_eval_uniform g i)]

private theorem other_lifted_basis_compatible_orthogonal {g} {k i} (hk : k ≠ i) :
    MetricCone.FlatLocus (O.G' (basisImage g i)) (O.erasedBasisLimit g i) (O.G' (basisImage g k)) ∧
      conePairing (O.G' (basisImage g i)) (O.G' (basisImage g k)) = 0 := by
  obtain ⟨opposite_pairs, off⟩ := O.erased_limit_opposite_with_outside h hG g i
  obtain ⟨hSplitAlongFiltration, e⟩ := off _ ((hG.up_filtration_properties h j.le_succ).1.eqv.equivariant_other_coord_outside_block g hk.symm)
  exact ⟨(opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 hSplitAlongFiltration, e⟩

theorem weighted_line_orthogonal_to_lifted_basis g {γ} (hγ : IsDigitWeight p γ) {d} (hd : d ≠ 0) : O.IsTableOrthogonal g (O.Z.F γ d) := by
  intro i
  obtain ⟨opposite_pairs, -⟩ := O.erased_limit_opposite_with_outside h hG g i
  obtain ⟨k, e⟩ := O.weighted_line_compatible_with_erase h hG hγ g i hd
  have par : MetricCone.FlatLocus _ _ _ := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 k
  exact ⟨par, by rw [MetricCone.FlatLocus, cone_pairing_comm _ (O.erasedBasisLimit g i), e, add_zero] at par; rwa [cone_pairing_comm]⟩


theorem two_basis_shift_pairing_formula {y y'} (hy : O.IsTableOrthogonal g y) (hy' : O.IsTableOrthogonal g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (basisImage g 0) ⊞₂ b • O.G' (basisImage g 1)
    let x' := a' • O.G' (basisImage g 0) ⊞₂ b' • O.G' (basisImage g 1)
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have hOppositeFlagPair := O.lifted_basis_erased_limit_opposite h hG g 0
  have q := O.other_lifted_basis_compatible_orthogonal h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, conePairing (O.G' (basisImage g 0)) (c • O.G' (basisImage g 1)) = 0 := fun c ↦ by
    rw [cone_pairing_smul_right, q.2, mul_zero]
  have P : ∀ c {w}, MetricCone.FlatLocus (O.G' (basisImage g 0)) (O.erasedBasisLimit g 0) w → conePairing (O.G' (basisImage g 0)) w = 0 →
      MetricCone.FlatLocus (O.G' (basisImage g 0)) (O.erasedBasisLimit g 0) (c • O.G' (basisImage g 1) ⊞₂ w) ∧
        conePairing (O.G' (basisImage g 0)) (c • O.G' (basisImage g 1) ⊞₂ w) = 0 := fun c w hw hw0 ↦
    ⟨(q.1.smul c).box hOppositeFlagPair hw, by rw [FlatLocus.pairing_box_eq_add_of_flat_locus hOppositeFlagPair (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := projectiveLineSubspace hOppositeFlagPair Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := projectiveLineSubspace (O.lifted_basis_erased_limit_opposite h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := projectiveLineSubspace hOppositeFlagPair (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [box_assoc_of_orthogonal_opposite hOppositeFlagPair (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    box_assoc_of_orthogonal_opposite hOppositeFlagPair (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, cone_pairing_smul_left, cone_pairing_smul_right]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, smul_box_smul_same, box_assoc_of_orthogonal_opposite hOppositeFlagPair (q.1.smul _) ((hy 0).1.box hOppositeFlagPair (hy' 0).1) (z _)
    (by rw [FlatLocus.pairing_box_eq_add_of_flat_locus hOppositeFlagPair (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

/-- Pairings and convolutions of two orthogonally shifted copies of the first lifted basis term split into basis and shift contributions. -/
theorem box_and_pairing_single_basis_shifts {y y'} (hy : O.IsTableOrthogonal g y) (hy' : O.IsTableOrthogonal g y') (a a' : ℝ≥0) :
    conePairing (a • O.G' (basisImage g 0) ⊞₂ y) (a' • O.G' (basisImage g 0) ⊞₂ y') = a * a' * (j * windowLogWidth η) + conePairing y y' ∧
    (a • O.G' (basisImage g 0) ⊞₂ y) ⊞₂ (a' • O.G' (basisImage g 0) ⊞₂ y') =
      (a + a') • O.G' (basisImage g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.two_basis_shift_pairing_formula h hG hy hy' a 0 a' 0
  simp only [zero_smul_cone_point, box_zero_right, cone_pairing_smul_left, cone_pairing_smul_right, smul_box_smul_same,
    O.embedded_lift_self_pairing h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

/-- Convolution of two orthogonally shifted lifted basis terms separates into the basis convolution and the convolution of the shifts. -/
theorem box_reorder_two_lifted_basis_terms {y y'} (hy : O.IsTableOrthogonal g y) (hy' : O.IsTableOrthogonal g y') (a b : ℝ≥0) :
    (a • O.G' (basisImage g 0) ⊞₂ y) ⊞₂ (b • O.G' (basisImage g 1) ⊞₂ y') =
      (a • O.G' (basisImage g 0) ⊞₂ b • O.G' (basisImage g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [zero_smul_cone_point] using (O.two_basis_shift_pairing_formula h hG hy hy' a 0 0 b).2

end SuccessorFiltrationRealization

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

namespace LiftBasisCoordinates
variable [W.IsDense] {ϱ shiftLevelAlt : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
  {L : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform L)
include hγ hL
theorem real_filtration_degree_smul c : degreeDefect D η l j (c * ϱ) (c • γ) L = c • degreeDefect D η l j ϱ γ L := by
  have e : successorDigitWeight η l j (c * ϱ) (c • γ) = c • successorDigitWeight η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, successorDigitWeight]; split_ifs <;> simp [mul_add] <;> ring
  rw [degreeDefect, degreeDefect, e]; exact (weighted_digits_add_smul_pairing (successor_digit_weight_admissible hγ) (fun _ ↦ IsDigitWeight.const 0) c hL).2.1
include hγ'
theorem successor_model_add_coeffs_and_weights : degreeDefect D η l j (ϱ + shiftLevelAlt) (γ + γ') L = degreeDefect D η l j ϱ γ L ⊞₂ degreeDefect D η l j shiftLevelAlt γ' L := by
  have e : successorDigitWeight η l j (ϱ + shiftLevelAlt) (γ + γ') = successorDigitWeight η l j ϱ γ + successorDigitWeight η l j shiftLevelAlt γ' := by
    funext i μ; simp only [Pi.add_apply, successorDigitWeight]; split_ifs <;> simp [add_mul] <;> ring
  rw [degreeDefect, degreeDefect, degreeDefect, e]; exact (weighted_digits_add_smul_pairing (successor_digit_weight_admissible hγ) (successor_digit_weight_admissible hγ') 0 hL).1
theorem successor_model_dist_sq_eq_l2 (h : FlatLocus p η l) :
    dist (degreeDefect D η l j ϱ γ L) (degreeDefect D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logDigitMeasure p := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, successor_digit_pairing h hγ hγ hL, successor_digit_pairing h hγ' hγ' hL, successor_digit_pairing h hγ hγ' hL,
    ← (D.model_measure_eq evenIndexEmbedding).trans (D.digit_measure_eq_logDigitMeasure (by have := h.seven_le_prime; omega)), IsDigitWeight.quantile_linear_comb_normSq
        (D.B evenIndexEmbedding).measure_compl_digit_interval hγ hγ']
  ring
end LiftBasisCoordinates

private theorem integral_sq_sub_eq_zero_of_ae_eq {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := integral_eq_zero_of_ae (e.mono fun μ hμ ↦ by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [MetricCone X]
private theorem ultralimit_extensionality (hx : Tendsto x atTop (𝓝 a)) b :
    Tendsto (fun n ↦ conePairing (x n) b) atTop (𝓝 (conePairing a b)) := (((continuous_cone_pairing (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_box [CompleteCAT0Space X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n ↦ x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_box_le_sum_dist _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem relative_equiv_of_tendsto {K} [Field K] {M : RankedSubspaceSystem.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, IsReductionCompatible Ξ (x n)
        (y n)) : IsReductionCompatible Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n ↦ ?_) (ray_dist_nonneg _ _ _)
  linarith [ray_dist_triangle Ξ a (x n) b, ray_dist_triangle Ξ (x n) (y n) b, ray_dist_le_dist Ξ a (x n), ray_dist_le_dist Ξ
      (y n) b,
    show commonRayDistance Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform L)
private theorem first_residue_basis_ne_zero : (Finsupp.single 0 1 : DigitVector p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem nonnegative_of_equiv_successor_model (h : FlatLocus p η l) {ϱ γ} (hγ : IsDigitWeight p γ) {x : W.M.F}
    (hx : IsReductionCompatible (truncationSumFiltration W (j + 1) L) x (degreeDefect D η l j ϱ γ L)) : IsNonpositiveOnFixedPoints x := by
  have := (IsReductionCompatible.zmodBaseDigit hL (by have := h.seven_le_prime; omega) (successor_digit_weight_admissible hγ) hx).1 0
  rwa [zero_smul', box_zero_right] at this
end Helpers

namespace SuccessorFiltrationRealization
open SuccessorBasisFiltrations hiding real_filtration_degree_smul
open LiftBasisCoordinates
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem up_is_zero_weight_lift : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨IsDigitWeight.const 0, (hG.up_filtration_properties h j.le_succ).1, by simpa using (hG.up_filtration_properties h j.le_succ).2.2.1,
    fun L hL ↦ by simp [up_filtration_self_pairing h hG hL], by rw [O.Z.realization_zero_test_function first_residue_basis_ne_zero, box_zero_right, one_smul],
    fun L hL ↦ (hG.prepend_and_up_equiv_weighted h hL).2⟩
theorem successor_is_unit_weight_lift : O.Lift 1 1 (prependDigitFiltration G) := by
  exact ⟨IsDigitWeight.const 1, hG.successor_filtration_regular h, by simpa using hG.prepend_digit_le_full h,
      fun L hL ↦ by simp [(hG.prepend_pairings_and_box_nonnegative h hL).1],
    by rw [O.embed_successor_eq_up_box_line h hG (reduced_standard_basis_ne_zero 0), reduce_residue_basis_vector, one_smul], fun L hL ↦ (hG.prepend_and_up_equiv_weighted h hL).1⟩
variable {O} {ϱ shiftLevelAlt : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}
/-- At every vector with nonzero reduction, an embedded lift splits into its scaled base term and weighted residue line. -/
theorem Lift.embed_lift_eval_eq_up_box_line (hq : O.Lift ϱ γ q) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    O.gradedTarget (q (evalEvenResidueVector a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduceFinsuppModPrime a) := by
  obtain ⟨g, rfl⟩ := exists_aut_first_basis_eq_of_reduce_ne ha
  have e := fun {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) ↦ ((O.T.ultralimit_embedding_equivariant g _).trans (congrArg O.T.gradedTarget.actOnFiltration2
    ((even_basis_action_apply g _).trans (hx.equivariance_eval_even_vector g (reduced_standard_basis_ne_zero 0))))).symm
  exact (e hq.is_equivariant_replication_family.eqv).trans ((congrArg _ hq.gradedTarget).trans ((map_filtration_convolution _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((map_filtration_smul _ _ _ _).trans
    (congrArg _ (e (hG.up_filtration_properties h j.le_succ).1.eqv).symm))
    (by rw [← reduce_residue_basis_vector (j := j) 0]; exact O.realization_step_equivariant h hG hq.filtrationEntropyProfile g (reduced_standard_basis_ne_zero 0)))))
theorem Lift.lift_eventually_shear_matched (hq : O.Lift ϱ γ q) g i : IsEventuallyShearMatched G g (Finsupp.single i ϱ) (q (evalEvenResidueVector
    (basisImage g i))) := eventually_matched_single_of_pairing h hG g i hq.is_equivariant_replication_family.eqv hq.le hq.pairing_up_eq_scaled_base_mass
private theorem Lift.stepBoxUnion_mem_sublattice (hq : O.Lift ϱ γ q) : q (evalEvenResidueVector (residueBasisVector 0)) ∈ shearMatchedClosure G 1 := by
  simpa only [identity_basis_image] using (hq.lift_eventually_shear_matched h hG 1 0).stepBoxUnion_mem_sublattice
theorem Lift.cone_pairing_eq_joint_moment (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') {L} (hL : IsLocallyUniform L) :
    conePairing (q L) (q' L) = ϱ * shiftLevelAlt * (j * windowLogWidth η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logDigitMeasure p := by
  have pl := O.box_and_pairing_single_basis_shifts h hG (O.weighted_line_orthogonal_to_lifted_basis h hG 1 hq.filtrationEntropyProfile first_residue_basis_ne_zero) (O.weighted_line_orthogonal_to_lifted_basis h hG 1 hq'.filtrationEntropyProfile first_residue_basis_ne_zero) ϱ shiftLevelAlt
  simp only [identity_basis_image] at pl
  rw [Eqv.cone_pairing_eq_joint_moment hq.is_equivariant_replication_family.eqv hq'.is_equivariant_replication_family.eqv (standard_even_eval_uniform 0) hL, ← O.embedding_pairing_on_matched_closure h hG (hq.stepBoxUnion_mem_sublattice h hG) (hq'.stepBoxUnion_mem_sublattice h hG),
    hq.gradedTarget, hq'.gradedTarget, pl.1, O.Z.vector_pairing_eq_basis_pairing hq.filtrationEntropyProfile hq'.filtrationEntropyProfile first_residue_basis_ne_zero, O.slopeMeasure h hG]
theorem Lift.dist_eq_scaled_dist (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : IsLocallyUniform L) :
    dist (q L) (q' L) = dist (degreeDefect D η l j ϱ γ L) (degreeDefect D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, hq.cone_pairing_eq_joint_moment h hG hq hL, hq'.cone_pairing_eq_joint_moment h hG hq' hL,
      hq.cone_pairing_eq_joint_moment h hG hq' hL,
    successor_digit_pairing h hq.filtrationEntropyProfile hq.filtrationEntropyProfile hL, successor_digit_pairing h hq'.filtrationEntropyProfile hq'.filtrationEntropyProfile hL, successor_digit_pairing h hq.filtrationEntropyProfile hq'.filtrationEntropyProfile hL]
theorem Lift.eq_of_same_limit_data (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[logDigitMeasure p] γ') {L}
    (hL : IsLocallyUniform L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_eq_scaled_dist h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    successor_model_dist_sq_eq_l2 hq.filtrationEntropyProfile hq'.filtrationEntropyProfile hL h, integral_sq_sub_eq_zero_of_ae_eq e]
theorem Lift.toActionUnit (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsLocallyUniform L) :
    q (fun ω ↦ β * L ω) = q L := by
  have hd : zmodBaseDigit p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [lowest_digit_eq_reduction]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : PrimePowerCoordinateModule p j := (β : ZMod (p ^ (j + 1))) • residueBasisVector 0 with hExpLogEquality
  have ha : reduceFinsuppModPrime a ≠ 0 := by rw [hExpLogEquality, reduce_residue_vector_smul, reduce_residue_basis_vector]; exact smul_ne_zero hd first_residue_basis_ne_zero
  have fa : evalEvenResidueVector a = fun ω ↦ β * evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j) ω := by rw [hExpLogEquality]; exact digit_linear_form_smul (ι := evenIndexEmbedding) _ _
  obtain ⟨g, hg⟩ := exists_aut_first_basis_eq_of_reduce_ne ha
  have hLiftValueMemClosure := hg ▸ (IsEventuallyShearMatched.congr h hG (hq.lift_eventually_shear_matched h hG g 0) (by
    rw [signed_basis_first_single, signed_basis_first_single, hg, identity_basis_image, fa, partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ congrArg (β.1 * ·) e)
      fun _ _ e ↦ (Units.mul_right_inj β).1 e] : _ = assembledFiltration W evenIndexEmbedding 1 (Finsupp.single 0 ϱ))).stepBoxUnion_mem_sublattice
  obtain ⟨σ, rfl⟩ := IsLocallyUniform.conj (standard_even_eval_uniform (j := j) 0) hL
  rw [← hq.is_equivariant_replication_family.eqv σ _ (standard_even_eval_uniform 0), show (fun ω ↦ β.1 * renameDigits σ (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) ω) = renameDigits σ
      (evalEvenResidueVector a) by
    rw [fa]; rfl, ← hq.is_equivariant_replication_family.eqv σ _ (eval_even_vector_uniform_of_reduction_ne ha), O.embedding_inj_on_matched_closure h hG hLiftValueMemClosure (hq.stepBoxUnion_mem_sublattice h hG) (by
    rw [hq.embed_lift_eval_eq_up_box_line h hG ha, hq.gradedTarget, G', G', fa,
      (hG.up_filtration_properties h j.le_succ).2.2.2.1 β _ (standard_even_eval_uniform 0), hExpLogEquality, reduce_residue_vector_smul, reduce_residue_basis_vector,
          O.Z.F_smul_vector_of_ne_zero hq.filtrationEntropyProfile hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E ↦ c • q E := by
  exact ⟨hq.filtrationEntropyProfile.smul c, ⟨hq.is_equivariant_replication_family.eqv.smul c, fun E hE u hu ↦
      (cone_pairing_smul_left c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.is_equivariant_replication_family.replication_bound E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL ↦ by rw [cone_pairing_smul_left, hq.pairing_up_eq_scaled_base_mass L hL]; push_cast; ring,
    by beta_reduce; rw [O.embedding_preserves_nnreal_smul c, hq.gradedTarget, smul_box_distrib, smul_smul, O.Z.vector_smul_invariant hq.filtrationEntropyProfile c first_residue_basis_ne_zero],
    fun L hL ↦ by
      rw [LiftBasisCoordinates.real_filtration_degree_smul hq.filtrationEntropyProfile hL c]
      exact (ray_dist_smul _ _ _ c).trans (by rw [(hq.tendsto_of_approximation L hL : commonRayDistance _ _ _ = 0), mul_zero])⟩
private theorem Lift.segment_relation_box_indep_factor (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') {L} (hL : IsLocallyUniform L) :
    IsReductionCompatible (truncationSumFiltration W (j + 1) L) (q L ⊞₂ q' L) (degreeDefect D η l j (ϱ + shiftLevelAlt) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.exists_block_of_uniform
  have k := truncation_complement_properties (D := D) hL hB
  rw [successor_model_add_coeffs_and_weights hq.filtrationEntropyProfile hq'.filtrationEntropyProfile hL]
  exact (pairing_le_of_ray_equiv k.1 (k.2.2.2.1 _ (successor_digit_weight_admissible hq.filtrationEntropyProfile)) (k.2.2.2.1 _
      (successor_digit_weight_admissible hq'.filtrationEntropyProfile))
    (hq.tendsto_of_approximation L hL) (hq'.tendsto_of_approximation L hL)).2 ((successor_digit_pairing h hq.filtrationEntropyProfile hq'.filtrationEntropyProfile hL).trans
        (hq.cone_pairing_eq_joint_moment h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') : O.Lift (ϱ + shiftLevelAlt)
    (γ + γ') fun E ↦ q E ⊞₂ q' E := by
  have hN : ∀ L, IsLocallyUniform L → IsNonpositiveOnFixedPoints (q L ⊞₂ q' L) := fun L hL ↦
    nonnegative_of_equiv_successor_model hL h (hq.filtrationEntropyProfile.add hq'.filtrationEntropyProfile) (hq.segment_relation_box_indep_factor h hG hq' hL)
  have pl := O.box_and_pairing_single_basis_shifts h hG (O.weighted_line_orthogonal_to_lifted_basis h hG 1 hq.filtrationEntropyProfile first_residue_basis_ne_zero) (O.weighted_line_orthogonal_to_lifted_basis h hG 1 hq'.filtrationEntropyProfile first_residue_basis_ne_zero) ϱ shiftLevelAlt
  simp only [identity_basis_image] at pl
  refine ⟨hq.filtrationEntropyProfile.add hq'.filtrationEntropyProfile, ⟨hq.is_equivariant_replication_family.eqv.box hq'.is_equivariant_replication_family.eqv, hN⟩, fun E E' hE ↦ ?_, fun L hL ↦ ?_,
    ?_, fun L hL ↦ hq.segment_relation_box_indep_factor h hG hq' hL⟩
  · have hS : IsLocallyUniform (commonRefinement (fun ω ↦ E ω + E' ω) E') := hE.joint_uniform_add_fiberwise id
    have pr := fun {Z} (integerNodeProjectiveConv : IsLocallyUniform (commonRefinement Z E')) ↦ box_product_identities_of_indep integerNodeProjectiveConv.indep_generated_of_disjoint_supports (hq.is_equivariant_replication_family.replication_bound _ integerNodeProjectiveConv.joint_uniform_fst)
      (hq'.is_equivariant_replication_family.replication_bound _ integerNodeProjectiveConv.joint_uniform_fst) (hN _ integerNodeProjectiveConv.joint_uniform_fst) (hq.is_equivariant_replication_family.eqv.idempotent_fixes_image integerNodeProjectiveConv.joint_uniform_fst) (hq'.is_equivariant_replication_family.eqv.idempotent_fixes_image integerNodeProjectiveConv.joint_uniform_fst)
      ((partitionFiltration_equivariant.smul ϱ).idempotent_fixes_image hE.snd) ((partitionFiltration_equivariant.smul shiftLevelAlt).idempotent_fixes_image hE.snd)
    beta_reduce
    rw [← smul_box_smul_same, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.exists_block_of_uniform
    have k := truncation_complement_properties (D := D) hL hB
    have u := (pairing_le_of_ray_equiv k.1 (k.2.2.2.1 _ (successor_digit_weight_admissible (hq.filtrationEntropyProfile.add hq'.filtrationEntropyProfile)))
      (k.2.2.2.1 _ (successor_digit_weight_admissible (ϱ := 1) (IsDigitWeight.const 0)))
      (hq.segment_relation_box_indep_factor h hG hq' hL) (hG.prepend_and_up_equiv_weighted h hL).2).1.trans_eq
      (successor_digit_pairing (γ' := 0) h (hq.filtrationEntropyProfile.add hq'.filtrationEntropyProfile) (IsDigitWeight.const 0) hL)
    have lo := pairing_sum_le_pairing_box (G.up (j + 1) L) (q L) (q' L)
    rw [cone_pairing_comm (G.up _ L) (q L), cone_pairing_comm (G.up _ L) (q' L), cone_pairing_comm (G.up _ L), hq.pairing_up_eq_scaled_base_mass L hL,
      hq'.pairing_up_eq_scaled_base_mass L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.embedding_box_on_matched_closure h hG (hq.stepBoxUnion_mem_sublattice h hG) (hq'.stepBoxUnion_mem_sublattice h hG), hq.gradedTarget, hq'.gradedTarget, pl.2,
        O.Z.F_add_weight_eq_box hq.filtrationEntropyProfile hq'.filtrationEntropyProfile first_residue_basis_ne_zero]
/-- For a fixed base coefficient, admissible weights admitting lifts are closed under the stated squared integral convergence. -/
theorem exists_lift_of_weight_l2_limit {weightSequence : ℕ → ℝ → ℝ≥0} {qs : ℕ → PrimePowerFiltration W (j + 1)} (hq : ∀ n, O.Lift ϱ (weightSequence n)
    (qs n))
    (hγ : IsDigitWeight p γ) (e : Tendsto (fun n ↦ ∫ μ, ((weightSequence n μ : ℝ) - γ μ) ^ 2 ∂logDigitMeasure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : IsLocallyUniform L) ↦ tendsto_of_dist_sq_tendsto_zero e fun n ↦ successor_model_dist_sq_eq_l2 (D := D) (ϱ := ϱ)
      (j := j) (hq n).filtrationEntropyProfile hγ hL h
  have ql := fun {L} (hL : IsLocallyUniform L) ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε ↦ (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn ↦ ((hq m).dist_eq_scaled_dist h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have hLimitModelEquiv := fun {L} (hL : IsLocallyUniform L) ↦ relative_equiv_of_tendsto (ql hL) (dl hL) fun n ↦ (hq n).tendsto_of_approximation _ hL
  refine ⟨fun L ↦ limUnder atTop (qs · L), hγ, ⟨fun g E hE ↦ ?_, fun E hE ↦ nonnegative_of_equiv_successor_model hE h hγ
      (hLimitModelEquiv hE)⟩,
    fun E E' hE ↦ ?_, fun L hL ↦ ?_, ?_, fun L hL ↦ hLimitModelEquiv hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n ↦ (hq n).is_equivariant_replication_family.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_box (ql (hE.joint_uniform_add_fiberwise id).joint_uniform_fst) tendsto_const_nhds)
      ((tendsto_box (ql hE.joint_uniform_fst) tendsto_const_nhds).congr fun n ↦ ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (ultralimit_extensionality (ql hL) _)
      (tendsto_const_nhds.congr fun n ↦ ((hq n).pairing_up_eq_scaled_base_mass L hL).symm)
  · exact tendsto_nhds_unique (O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _ |>.comp (ql (standard_even_eval_uniform 0)))
      ((tendsto_box tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero e fun n ↦ by
        rw [O.Z.weighted_line_dist_sq_eq_l2 (hq n).filtrationEntropyProfile hγ first_residue_basis_ne_zero, O.slopeMeasure h hG])).congr fun n ↦ (hq n).gradedTarget.symm)
theorem Lift.totalValuation (hq : O.Lift ϱ γ q) {L} (hL : IsLocallyUniform L) :
    conePairing (kernelPartitionFiltration W L) (q L) = ϱ * (j * windowLogWidth η) + ∫ μ, (γ μ : ℝ) ∂logDigitMeasure p := by
  have top := (even_basis_block_is_coordinate (p := p) (j := j) 1 0).top (W := W)
  have hPositiveModelMemClosure := (full_coord_eventually_shear_matched h hG 1 0).stepBoxUnion_mem_sublattice
  have hNegativeModelMemClosure := (signed_model_eventually_shear_matched h hG 1 (Finsupp.single 0 (-1))).stepBoxUnion_mem_sublattice
  have mG := (up_coord_eventually_shear_matched h hG 1 0).stepBoxUnion_mem_sublattice
  have factorNormExponent := O.total_valuation_eq_one h hG hq.filtrationEntropyProfile 0 0
  rw [signed_basis_neg_single_eq_complement] at hNegativeModelMemClosure
  simp only [identity_basis_image] at top hPositiveModelMemClosure mG
  rw [← top] at hPositiveModelMemClosure
  have o := O.embedding_box_on_matched_closure h hG hNegativeModelMemClosure hPositiveModelMemClosure
  rw [coordinate_complement_box_full_eq_zero] at o
  rw [Eqv.cone_pairing_eq_joint_moment partitionFiltration_equivariant hq.is_equivariant_replication_family.eqv (standard_even_eval_uniform 0) hL, ← top, ← O.embedding_pairing_on_matched_closure h hG hPositiveModelMemClosure (hq.stepBoxUnion_mem_sublattice h hG), hq.gradedTarget,
    FlatLocus.pairing_box_eq_add_of_flat_locus ((cone_box_comm _ _).trans (o.symm.trans O.T.gradedTarget.filtration_action_zero2))
        (FlatLocus.smul ?_ ϱ) ?_, cone_pairing_smul_right,
    O.embedding_pairing_on_matched_closure h hG hPositiveModelMemClosure mG, factorNormExponent.1, if_pos rfl, top, (hG.up_filtration_properties h j.le_succ).2.2.2.2.1 _ (standard_even_eval_uniform 0),
        O.slopeMeasure h hG]
  · rw [MetricCone.FlatLocus, O.embedding_pairing_on_matched_closure h hG mG hPositiveModelMemClosure, O.embedding_pairing_on_matched_closure h hG mG hNegativeModelMemClosure, add_comm]
    exact compatible_support_pair_of_supported (((hG.up_filtration_properties h j.le_succ).1.eqv.idempotent_fixes_image (standard_even_eval_uniform 0)).on (le_of_eq
        (even_basis_block_is_coordinate 1 0).symm))
  · rw [MetricCone.FlatLocus, cone_pairing_comm, cone_pairing_comm _ (O.gradedTarget _), factorNormExponent.1, factorNormExponent.2, add_neg_cancel]
end SuccessorFiltrationRealization

end Shukta.DigitFiltrations
end
end
end
