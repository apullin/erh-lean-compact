module

public import DigitFiltration.Lifts.SuccessorRealization
public import DigitFiltration.Profiles.FiberFieldExpansion

/-! Identifies lifted projective pairs and proves shift and squared-distance formulas for compatible opposite pairs and independent residue lines. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

theorem IsLocallyUniform.uniform_joint_digit_frame {n} {L L' : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement L L')) :
    IsLocallyUniform fun ω (a : Fin 2 × Fin n) ↦ (zmodBaseDigit p a.2 ∘ ![L, L'] a.1) ω :=
  h.uniform_fin_two_tuple_of_pair.comp (equal_fiber_sizes_of_equiv ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (bijective_prime_power_digit_expansion n))).trans (Equiv.curry _ _ _).symm))
namespace SuccessorFiltrationRealization
open SuccessorBasisFiltrations LiftBasisCoordinates
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {ϱ shiftLevelAlt : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}
include h hG
open Finsupp in
private theorem Lift.shearTransform (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') (hShiftNonneg : ϱ ≤ shiftLevelAlt) (m : ℕ)
    (profile_representation : O.Z.F γ (single 0 1 + (m : ZMod p) • single 1 1) ⊞₂
        O.Z.F γ' (single 1 1) =
      O.Z.F γ (single 0 1) ⊞₂ O.Z.F γ' (single 1 1))
    {L L'} (hL : IsLocallyUniform (commonRefinement L L')) :
    q (fun ω ↦ L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have X : ∀ g,
    IsEventuallyShearMatched G g (single 0 (ϱ : ℝ) + single 1 (shiftLevelAlt : ℝ))
      (q (evalEvenResidueVector (basisImage g 0)) ⊞₂ q' (evalEvenResidueVector (basisImage g 1))) ∧
    O.gradedTarget (q (evalEvenResidueVector (basisImage g 0)) ⊞₂ q' (evalEvenResidueVector (basisImage g 1))) =
      O.gradedTarget (ϱ • G.up _ (evalEvenResidueVector (basisImage g 0)) ⊞₂ shiftLevelAlt • G.up _ (evalEvenResidueVector (basisImage g 1))) ⊞₂
        (O.Z.F γ (reduceFinsuppModPrime (basisImage g 0)) ⊞₂ O.Z.F γ' (reduceFinsuppModPrime (basisImage g 1))) := fun g ↦ by
    have m := hq.lift_eventually_shear_matched h hG g 0
    have m' := hq'.lift_eventually_shear_matched h hG g 1
    refine ⟨m.box h hG m', ?_⟩
    have d₀ := reduced_basis_image_ne_zero g 0
    have d₁ := reduced_basis_image_ne_zero g 1
    rw [O.embedding_box_on_matched_closure h hG m.stepBoxUnion_mem_sublattice m'.stepBoxUnion_mem_sublattice, hq.embed_lift_eval_eq_up_box_line h hG d₀, hq'.embed_lift_eval_eq_up_box_line h hG d₁,
      O.box_reorder_two_lifted_basis_terms h hG (O.weighted_line_orthogonal_to_lifted_basis h hG g hq.filtrationEntropyProfile d₀) (O.weighted_line_orthogonal_to_lifted_basis h hG g hq'.filtrationEntropyProfile d₁),
      O.embedding_box_on_matched_closure h hG ((up_coord_eventually_shear_matched h hG g 0).smul h hG ϱ).stepBoxUnion_mem_sublattice ((up_coord_eventually_shear_matched h hG g 1).smul h hG shiftLevelAlt).stepBoxUnion_mem_sublattice,
      O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul]
  have u₀ := even_basis_first_pair_uniform (1 : PrimePowerFinitaryAut p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.exists_rename_pair_of_same_law hL
  obtain ⟨g, g₀, g₁⟩ := exists_aut_first_two_of_reduce_indep (a := (residueBasisVector 0 + (m : ZMod (p ^ (j + 1))) • residueBasisVector 1 : PrimePowerCoordinateModule p j))
    (b := residueBasisVector 1) (by rw [reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector, reduce_residue_basis_vector]
                                    exact linear_independent_sheared_basis_pair _)
  have f₀ : evalEvenResidueVector (basisImage g 0) = fun ω ↦ evalEvenResidueVector (basisImage 1 0) ω + m • evalEvenResidueVector (basisImage 1 1) ω := by
    simp only [g₀, hom_eval_add, digit_linear_form_smul, identity_basis_image, nsmul_eq_mul]
  have f₁ : evalEvenResidueVector (basisImage g 1) = evalEvenResidueVector (basisImage 1 1) := by aesop
  change q (renameDigits σ fun ω ↦ _ + m • _) ⊞₂ _ = _
  rw [← hq.is_equivariant_replication_family.eqv σ _ (u₀.joint_uniform_add_fiberwise (m • ·)).joint_uniform_fst, ← hq'.is_equivariant_replication_family.eqv σ _ u₀.snd,
    ← hq.is_equivariant_replication_family.eqv σ _ u₀.joint_uniform_fst, ← smul_box_eq, ← smul_box_eq]
  congr 1
  have P := X g
  have P₁ := X 1
  rw [f₀, f₁] at P
  have theta : assembledFiltration W evenIndexEmbedding g (single 0 (ϱ : ℝ) + single 1 (shiftLevelAlt : ℝ)) =
      assembledFiltration W evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) (single 0 (ϱ : ℝ) + single 1 (shiftLevelAlt : ℝ)) := by
    rw [signed_basis_two_nonnegative_terms, signed_basis_two_nonnegative_terms, f₀, f₁]
    exact Le.closed_under_nsmul (partitionFiltration_equivariant.smul ϱ) (partitionFiltration_equivariant.smul shiftLevelAlt) (partitionFiltration_le_self.sub_smul_le hShiftNonneg) m u₀
  refine O.embedding_inj_on_matched_closure h hG (P.1.congr h hG theta).stepBoxUnion_mem_sublattice P₁.1.stepBoxUnion_mem_sublattice ?_
  have up := hG.up_filtration_properties h j.le_succ
  rw [P.2, P₁.2, Le.closed_under_nsmul (up.1.eqv.smul ϱ) (up.1.eqv.smul shiftLevelAlt) (up.2.1.sub_smul_le hShiftNonneg) m u₀, g₀, g₁, identity_basis_image, identity_basis_image, reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector,
    reduce_residue_basis_vector, lowest_digit_eq_reduction, map_natCast, profile_representation]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') (hShiftNonneg : ϱ ≤ shiftLevelAlt)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL ↦ by
  simpa using hq.shearTransform h hG hq' hShiftNonneg 1 (by simpa using O.Z.projective_line_box_shear_of_weight_le hq.filtrationEntropyProfile hq'.filtrationEntropyProfile hγ) hL
theorem scaled_up_is_zero_weight_lift (O : SuccessorFiltrationRealization D η l G) ϱ :
    O.Lift ϱ 0 fun E ↦ ϱ • G.up (j + 1) E := by
  simpa using (O.up_is_zero_weight_lift h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hShiftNonneg : ϱ ≤ shiftLevelAlt) {L L'} (hL : IsLocallyUniform (commonRefinement L L')) :
    q (fun ω ↦ L ω + p * L' ω) ⊞₂ shiftLevelAlt • G.up (j + 1) L' =
      q L ⊞₂ shiftLevelAlt • G.up (j + 1) L' := by
  simpa using hq.shearTransform h hG (O.scaled_up_is_zero_weight_lift h hG shiftLevelAlt) hShiftNonneg p (by simp) hL
private theorem Lift.partitionStabilizer (hq : O.Lift ϱ γ q) E₁ E₂
    a b c d (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (hb : zmodBaseDigit p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω ↦ a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω ↦ c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have up := hG.up_filtration_properties h j.le_succ
  have Z := O.scaled_up_is_zero_weight_lift h hG ϱ
  have hTestDistTendstoZero := lowest_digit_eq_reduction (p := p) (j := j)
  have hd := (is_unit_iff_lowest_digit_ne_zero _).1 hu
  rw [hTestDistTendstoZero, map_sub, map_mul, map_mul, ← hTestDistTendstoZero b, hb, zero_mul, sub_zero, ← hTestDistTendstoZero, ← hTestDistTendstoZero] at hd
  obtain ⟨u, rfl⟩ := (is_unit_iff_lowest_digit_ne_zero a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    simp_all
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (is_unit_iff_lowest_digit_ne_zero _).2 (by
    simp_all)
  have hPointwiseCompatibility := hE.joint_uniform_add_fiberwise (m • ·)
  have hW : IsLocallyUniform (commonRefinement (fun ω ↦ ↑w * E₂ ω) _) :=
    hPointwiseCompatibility.swap.shearTransform fun _ ↦ Units.mulLeft w
  have e₁ : F₁ = fun ω ↦ ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω ↦ by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω ↦ ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω ↦ by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.toActionUnit h hG u hPointwiseCompatibility.joint_uniform_fst, cone_box_comm (q _),
    Le.closed_under_nsmul (up.1.eqv.smul ϱ) hq.is_equivariant_replication_family.eqv
      (Z.mono h hG hq le_rfl fun _ _ ↦ zero_le) _ hW,
    up.2.2.2.1 w _ hE.snd, cone_box_comm (ϱ • G.up _ E₂)]
  exact hq.shearTransform h hG Z le_rfl m (by simp_all) hE
/-- A unit matrix whose reduced first row determines the given direction yields the corresponding projective lift pair. -/
theorem Lift.lift_box_eq_projective_pair (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmodBaseDigit p 0 (g 0 0) = 0
      | (s : ZMod p) => zmodBaseDigit p 0 (g 0 1) = s * zmodBaseDigit p 0 (g 0 0)) :
    q (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (windowLogLinearForm (g 1) ![E₁, E₂]) =
      indexedStep q (fun E ↦ ϱ • G.up (j + 1) E) E₁ E₂ s := by
  have hd := Matrix.det_fin_two g ▸ (Matrix.isUnit_iff_isUnit_det g).1 hg
  cases s using OnePoint.rec with
  | infty =>
    exact hq.partitionStabilizer h hG _ _ (g 0 1) _ (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1
          ring) (funext fun ω ↦ by simp [windowLogLinearForm] <;> ring) (funext fun ω ↦ by simp [windowLogLinearForm] <;> ring)
  | coe s =>
    refine hq.partitionStabilizer h hG _ _ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.joint_uniform_add_fiberwise (s.val * ·)) ?_
      (by convert hd using 1
          ring) (funext fun ω ↦ by simp [windowLogLinearForm] <;> ring) (funext fun ω ↦ by simp [windowLogLinearForm] <;> ring)
    rw [lowest_digit_eq_reduction, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← lowest_digit_eq_reduction,
      ← lowest_digit_eq_reduction]
    simp_all
end SuccessorFiltrationRealization

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveLiftEstimates

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

section ProjectiveConvolutionShifts

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

theorem fiber_congr_on_finset (h : ∀ v ∈ C, z v = z' v) : realPlaceFourierKernel p C z s = realPlaceFourierKernel p C z' s := ProjectiveDigit.fiber_congr_on_finset C s h

theorem sum_pairings_le_plane_pairing u : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (realPlaceFourierKernel p C z s) u := by
  refine le_of_eq_of_le ?_ (sum_pairing_le_projective_conv _ _ _ _ u)
  simp

end ProjectiveConvolutionShifts

/-- Two opposite pairs are compatible when the second positive term is compatible with the first pair. -/
structure CompatibleOppositePairs (n₀ n₀' n₁ n₁' : M.F) : Prop where
  first_opposite_box_eq_zero : n₀ ⊞₂ n₀' = 0
  first_pair_opposite : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.FlatLocus n₀ n₀' n₁

/-- A filtration is compatible with each of the two designated opposite pairs. -/
def IsCompatibleWithBothPairs (n₀ n₀' n₁ n₁' x : M.F) := MetricCone.FlatLocus n₀ n₀' x ∧ MetricCone.FlatLocus n₁ n₁' x

private theorem A {n n' x y : M.F} (h : n ⊞₂ n' = 0) (hx : MetricCone.FlatLocus n n' x) (hy : MetricCone.FlatLocus n n' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • n = x ⊞₂ (y ⊞₂ c • n) ∧ dist (x ⊞₂ c • n) (y ⊞₂ c • n) = dist x y :=
  ⟨FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero h c) (hx.flat_locus_smul_directions c) (hy.flat_locus_smul_directions c),
    FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero h c) (hx.flat_locus_smul_directions c) (hy.flat_locus_smul_directions c)⟩

namespace CompatibleOppositePairs

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : CompatibleOppositePairs n₀ n₀' n₁ n₁')

include T

theorem joint_opposite_compatible_box (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (x ⊞₂ y) := ⟨hx.1.box T.1 hy.1, hx.2.box T.2 hy.2⟩

theorem joint_opposite_compatible_plane_conv {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (s) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (realPlaceFourierKernel p C z s) := ⟨ProjectiveDigit.fiber_compatible_of_entries C s T.1 fun v h ↦ (hz v h).1, ProjectiveDigit.fiber_compatible_of_entries C s T.2 fun v h ↦ (hz v h).2⟩

theorem shift (hx : MetricCone.FlatLocus n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_box_distrib, cone_box_comm (c • n₀), (A T.1 hx (T.3.smul c) c).1]

theorem box_assoc_on_compatible_points (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (hx.1.box T.1 hy.1), T.shift hy.1, (A T.2 hx.2 hy.2 c).1, (A T.1 hx.1 (hy.1.box T.1 (T.3.smul c)) c).1]

theorem dist_box_le_sum_dist (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, (A T.1 (hx.1.box T.1 (T.3.smul c)) (hy.1.box T.1 (T.3.smul c)) c).2, (A T.2 hx.2 hy.2 c).2]

theorem box_interchange_of_pairing_representers (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (hx.1.box T.1 hy.1), cone_box_comm (c • n₀), cone_box_comm (c • n₁), cone_box_comm (x ⊞₂ c • n₀),
    ← (A T.1 (hy.1.box T.1 (T.3.smul c)) hx.1 c).1, cone_box_comm (y ⊞₂ c • n₁), ← (A T.2 hx.2 hy.2 c).1]

theorem line_pairing_direction_and_compat (hx : MetricCone.FlatLocus n₀ n₀' x) : conePairing x (n₀ ⊞₂ n₁) = conePairing x n₀ + conePairing x n₁ := by
  rw [cone_box_comm, FlatLocus.pairing_sum_le_pairing_box T.1 T.3 hx, add_comm]

/-- Shifting every term by the scaled convolution of two compatible opposite directions shifts the projective convolution by the same direction times the cardinality. -/
theorem plane_convolution_shift_by_two_pairs {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = realPlaceFourierKernel p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [fiber_congr_on_finset C s fun v h ↦ T.shift (hz v h).1 c,
    plane_convolution_shift T.1 (fun v h ↦ (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus T.1).2 ((hz v h).1.box T.1 (T.3.smul c))),
    plane_convolution_shift T.2 (fun v h ↦ (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus T.2).2 (hz v h).2), ← T.shift (T.joint_opposite_compatible_plane_conv hz s).1]

end CompatibleOppositePairs

theorem plane_pairing_zero_of_opposite_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) {C}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, conePairing (z v) n = 0 ∧ conePairing (z v) n' = 0) (s) : conePairing (realPlaceFourierKernel p C z s) n = 0 := by
  linarith [pairing_sum_nonpos_of_box_eq_zero hn (realPlaceFourierKernel p C z s), sum_pairings_le_plane_pairing C s n (z := z), sum_pairings_le_plane_pairing C s n' (z := z), Finset.sum_eq_zero fun v hv ↦ (h v hv).1, Finset.sum_eq_zero fun v hv ↦ (h v hv).2]

theorem isDigitWeight_zero : IsDigitWeight p 0 := IsDigitWeight.const 0

section DigitFiltrationModel

variable (B : DigitFiltrationModel p M) {d d' : DigitVector p} {a b a' b' : ℝ → ℝ≥0}

theorem realization_zero_test_function (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.vector_smul_invariant isDigitWeight_zero 0 hd


theorem dist_lifted_realization (ha : IsDigitWeight p a) (ha' : IsDigitWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g'}, IsDigitWeight p g → IsDigitWeight p g' → Integrable (fun μ ↦ (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' ↦ ProjectiveDigit.integrable_slope_product hg hg' B.measure_compl_digit_interval
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, B.vector_pairing_eq_basis_pairing _ _ hd, ha, ha']
  rw [← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · ring
  · simp_all
  fun_prop

/-- The squared distance between weighted convolutions on two independent lines is the sum of their individual squared distances. -/
theorem indep_line_box_dist_sq_add (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsDigitWeight p a) (hb : IsDigitWeight p b)
    (ha' : IsDigitWeight p a') (hb' : IsDigitWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors _ hd
  obtain ⟨K, hK, hm, -⟩ := B.flat_reindex_sumSumSumComm _ φ hφ h
  have L : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → conePairing (x ⊞₂ y) z = conePairing x z + conePairing y z := @fun x y z hx hy hz ↦ by
    rw [cone_pairing_comm, hK.add _ hx _ hy _ hz, cone_pairing_comm z, cone_pairing_comm z]
  have hx := (hm a 0 ha).1
  have hy := (hm b 1 hb).1
  have hx' := (hm a' 0 ha').1
  have hy' := (hm b' 1 hb').1
  simp at hx hy hx' hy'
  simp [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, *, hK.box, hK.add, LinearIndependent.pair_symm_iff.1 hd, B.pairing_F_F_eq_zero_of_independent] <;> ring

end DigitFiltrationModel

end Shukta.DigitFiltrations.ProjectiveLiftEstimates
end
end
