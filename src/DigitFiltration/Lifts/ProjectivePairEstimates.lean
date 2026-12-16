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
    (Equiv.ofBijective _ (bijective_prime_power_digit_expansion n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem LiftBasisCoordinates.linear_combination_fin_two {R} [CommRing R] (a : Fin 2 → R) E₁ E₂ :
    windowLogLinearForm a ![E₁, E₂] = fun ω ↦ a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [windowLogLinearForm, Fin.sum_univ_two]
namespace SuccessorFiltrationRealization
open SuccessorBasisFiltrations LiftBasisCoordinates
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {ϱ shiftLevelAlt : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}
include h hG
private theorem Lift.proj_plane_conv_norm_sq_le (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') g :
    IsEventuallyShearMatched G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (shiftLevelAlt : ℝ))
      (q (evalEvenResidueVector (basisImage g 0)) ⊞₂ q' (evalEvenResidueVector (basisImage g 1))) ∧
    O.gradedTarget (q (evalEvenResidueVector (basisImage g 0)) ⊞₂ q' (evalEvenResidueVector (basisImage g 1))) =
      O.gradedTarget (ϱ • G.up (j + 1) (evalEvenResidueVector (basisImage g 0)) ⊞₂ shiftLevelAlt • G.up (j + 1) (evalEvenResidueVector (basisImage g 1))) ⊞₂
        (O.Z.F γ (reduceFinsuppModPrime (basisImage g 0)) ⊞₂ O.Z.F γ' (reduceFinsuppModPrime (basisImage g 1))) := by
  have m := hq.lift_eventually_shear_matched h hG g 0
  have m' := hq'.lift_eventually_shear_matched h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := reduced_basis_image_ne_zero g 0
  have d₁ := reduced_basis_image_ne_zero g 1
  rw [O.embedding_box_on_matched_closure h hG m.stepBoxUnion_mem_sublattice m'.stepBoxUnion_mem_sublattice, hq.embed_lift_eval_eq_up_box_line h hG d₀, hq'.embed_lift_eval_eq_up_box_line h hG d₁,
    O.box_reorder_two_lifted_basis_terms h hG (O.weighted_line_orthogonal_to_lifted_basis h hG g hq.filtrationEntropyProfile d₀) (O.weighted_line_orthogonal_to_lifted_basis h hG g hq'.filtrationEntropyProfile d₁),
    O.embedding_box_on_matched_closure h hG ((up_coord_eventually_shear_matched h hG g 0).smul h hG ϱ).stepBoxUnion_mem_sublattice ((up_coord_eventually_shear_matched h hG g 1).smul h hG shiftLevelAlt).stepBoxUnion_mem_sublattice,
    O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul]
open Finsupp in
private theorem Lift.shearTransform (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') (hShiftNonneg : ϱ ≤ shiftLevelAlt) (m : ℕ)
    (profile_representation : O.Z.F γ (single 0 1 + (m : ZMod p) • single 1 1) ⊞₂
        O.Z.F γ' (single 1 1) =
      O.Z.F γ (single 0 1) ⊞₂ O.Z.F γ' (single 1 1))
    {L L'} (hL : IsLocallyUniform (commonRefinement L L')) :
    q (fun ω ↦ L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := even_basis_first_pair_uniform (1 : PrimePowerFinitaryAut p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.exists_rename_pair_of_same_law hL
  obtain ⟨g, g₀, g₁⟩ := exists_aut_first_two_of_reduce_indep (a := (residueBasisVector 0 + (m : ZMod (p ^ (j + 1))) • residueBasisVector 1 : PrimePowerCoordinateModule p j))
    (b := residueBasisVector 1) (by rw [reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector, reduce_residue_basis_vector]; exact linear_independent_sheared_basis_pair _)
  have f₀ : evalEvenResidueVector (basisImage g 0) = fun ω ↦ evalEvenResidueVector (basisImage 1 0) ω + m • evalEvenResidueVector (basisImage 1 1) ω := by
    funext ω
    simp only [evalEvenResidueVector, g₀, hom_eval_add, digit_linear_form_smul, identity_basis_image, nsmul_eq_mul]
  have f₁ : evalEvenResidueVector (basisImage g 1) = evalEvenResidueVector (basisImage 1 1) := by rw [g₁, identity_basis_image]
  change q (renameDigits σ fun ω ↦ evalEvenResidueVector (basisImage 1 0) ω + m • evalEvenResidueVector (basisImage 1 1) ω) ⊞₂ q' (renameDigits σ (evalEvenResidueVector (basisImage 1 1))) =
    q (renameDigits σ (evalEvenResidueVector (basisImage 1 0))) ⊞₂ q' (renameDigits σ (evalEvenResidueVector (basisImage 1 1)))
  rw [← hq.is_equivariant_replication_family.eqv σ _ (u₀.joint_uniform_add_fiberwise (m • ·)).joint_uniform_fst, ← hq'.is_equivariant_replication_family.eqv σ _ u₀.snd,
    ← hq.is_equivariant_replication_family.eqv σ _ u₀.joint_uniform_fst, ← smul_box_eq, ← smul_box_eq]
  congr 1
  have P := hq.proj_plane_conv_norm_sq_le h hG hq' g
  have P₁ := hq.proj_plane_conv_norm_sq_le h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : PrimePowerFiltration W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω ↦ evalEvenResidueVector (basisImage 1 0) ω + m • evalEvenResidueVector (basisImage 1 1) ω) ⊞₂ shiftLevelAlt • x (evalEvenResidueVector (basisImage 1 1)) =
        ϱ • x (evalEvenResidueVector (basisImage 1 0)) ⊞₂ shiftLevelAlt • x (evalEvenResidueVector (basisImage 1 1)) := fun x e l ↦
    Le.closed_under_nsmul (e.smul ϱ) (e.smul shiftLevelAlt) (l.sub_smul_le hShiftNonneg) m u₀
  have theta : assembledFiltration W evenIndexEmbedding g (single 0 (ϱ : ℝ) + single 1 (shiftLevelAlt : ℝ)) =
      assembledFiltration W evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) (single 0 (ϱ : ℝ) + single 1 (shiftLevelAlt : ℝ)) := by
    rw [signed_basis_two_nonnegative_terms, signed_basis_two_nonnegative_terms, f₀, f₁]
    exact sh _ partitionFiltration_equivariant partitionFiltration_le_self
  refine O.embedding_inj_on_matched_closure h hG (P.1.congr h hG theta).stepBoxUnion_mem_sublattice P₁.1.stepBoxUnion_mem_sublattice ?_
  have up := hG.up_filtration_properties h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, identity_basis_image, identity_basis_image, reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector,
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
  simpa [nsmul_eq_mul] using hq.shearTransform h hG (O.scaled_up_is_zero_weight_lift h hG shiftLevelAlt) hShiftNonneg p (by simp) hL
private theorem Lift.partitionStabilizer (hq : O.Lift ϱ γ q) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (hb : zmodBaseDigit p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω ↦ a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω ↦ c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.up_filtration_properties h j.le_succ
  have hTestDistTendstoZero := lowest_digit_eq_reduction (p := p) (j := j)
  have hd := (is_unit_iff_lowest_digit_ne_zero _).1 hu
  rw [hTestDistTendstoZero, map_sub, map_mul, map_mul, ← hTestDistTendstoZero b, hb, zero_mul, sub_zero, ← hTestDistTendstoZero, ← hTestDistTendstoZero] at hd
  obtain ⟨u, rfl⟩ := (is_unit_iff_lowest_digit_ne_zero a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := hTestDistTendstoZero (↑u⁻¹ * b)
    rw [map_mul, ← hTestDistTendstoZero b, hb, mul_zero] at this
    simpa [zmodBaseDigit] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (is_unit_iff_lowest_digit_ne_zero _).2 (by
    rw [hTestDistTendstoZero, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← hTestDistTendstoZero]
    exact right_ne_zero_of_mul hd)
  have hPointwiseCompatibility := hE.joint_uniform_add_fiberwise (m • ·)
  have hW : IsLocallyUniform (commonRefinement (fun ω ↦ (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω ↦ E₁ ω + m • E₂ ω) :=
    hPointwiseCompatibility.swap.shearTransform fun _ ↦ Units.mulLeft w
  have e₁ : F₁ = fun ω ↦ ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω ↦ by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω ↦ ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω ↦ by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.toActionUnit h hG u hPointwiseCompatibility.joint_uniform_fst, cone_box_comm (q fun ω ↦ E₁ ω + m • E₂ ω),
    Le.closed_under_nsmul (up.1.eqv.smul ϱ) hq.is_equivariant_replication_family.eqv
      ((O.scaled_up_is_zero_weight_lift h hG ϱ).mono h hG hq le_rfl fun _ _ ↦ zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, cone_box_comm (ϱ • G.up (j + 1) E₂)]
  exact hq.shearTransform h hG (O.scaled_up_is_zero_weight_lift h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
/-- A unit matrix whose reduced first row determines the given direction yields the corresponding projective lift pair. -/
theorem Lift.lift_box_eq_projective_pair (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmodBaseDigit p 0 (g 0 0) = 0
      | (s : ZMod p) => zmodBaseDigit p 0 (g 0 1) = s * zmodBaseDigit p 0 (g 0 0)) :
    q (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (windowLogLinearForm (g 1) ![E₁, E₂]) =
      indexedStep q (fun E ↦ ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [linear_combination_fin_two, linear_combination_fin_two]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.partitionStabilizer h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω ↦ by ring) (funext fun ω ↦ by ring)
  | coe s =>
    refine hq.partitionStabilizer h hG (fun ω ↦ E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.joint_uniform_add_fiberwise (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω ↦ by ring) (funext fun ω ↦ by ring)
    rw [lowest_digit_eq_reduction, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← lowest_digit_eq_reduction,
      ← lowest_digit_eq_reduction]
    exact sub_eq_zero.2 hs
end SuccessorFiltrationRealization

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveLiftEstimates

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

private theorem invFun_prime_field_point_apply u : Function.invFun (primePointEmbedding p : OnePoint (ZMod p) ↪ OnePoint (PrimeFieldClosure p)) (primePointEmbedding p u) = u :=
  Function.leftInverse_invFun (primePointEmbedding p).injective u


section ProjectiveConvolutionShifts

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))


theorem fiber_congr_on_finset (h : ∀ v ∈ C, z v = z' v) : realPlaceFourierKernel p C z s = realPlaceFourierKernel p C z' s := by
  unfold realPlaceFourierKernel
  exact projective_conv_congr_nodes _ _ _ _ _ fun v statusFlagWeight ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight; rw [invFun_prime_field_point_apply]; exact h u hu


theorem sum_pairings_le_plane_pairing u : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (realPlaceFourierKernel p C z s) u := by
  unfold realPlaceFourierKernel
  refine le_of_eq_of_le ?_ (sum_pairing_le_projective_conv _ _ _ _ u)
  simp only [Finset.sum_map, invFun_prime_field_point_apply]

theorem fiber_compatible_of_entries {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.FlatLocus n n' (z v)) :
    MetricCone.FlatLocus n n' (realPlaceFourierKernel p C z s) := by
  unfold realPlaceFourierKernel
  refine (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hn).1 (compatible_projective_conv _ _ _ _ hn fun v statusFlagWeight ↦ ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 statusFlagWeight
  rw [invFun_prime_field_point_apply]; exact (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hn).2 (hk u hu)

open Finset in
theorem projective_fiber_calculation {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.FlatLocus n n' (z v)) c :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ c • n) s = realPlaceFourierKernel p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold realPlaceFourierKernel
  have := projective_conv_box_smul_common p _ (fun v ↦ z (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s) hn (fun v statusFlagWeight ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_map.1 statusFlagWeight
    rw [invFun_prime_field_point_apply]; exact (ValuedFiltration.IsOppositeFiltration.is_split_along_iff_flat_locus hn).2 (hk u hu)) (fun _ ↦ c)
  simpa [sum_const, card_map, nsmul_eq_mul] using this

end ProjectiveConvolutionShifts

/-- Two opposite pairs are compatible when the second positive term is compatible with the first pair. -/
structure CompatibleOppositePairs (n₀ n₀' n₁ n₁' : M.F) : Prop where
  first_opposite_box_eq_zero : n₀ ⊞₂ n₀' = 0
  first_pair_opposite : n₁ ⊞₂ n₁' = 0
  keep : MetricCone.FlatLocus n₀ n₀' n₁

/-- A filtration is compatible with each of the two designated opposite pairs. -/
def IsCompatibleWithBothPairs (n₀ n₀' n₁ n₁' x : M.F) := MetricCone.FlatLocus n₀ n₀' x ∧ MetricCone.FlatLocus n₁ n₁' x

namespace CompatibleOppositePairs

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : CompatibleOppositePairs n₀ n₀' n₁ n₁')

include T


theorem joint_opposite_compatible_box (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨FlatLocus.box T.first_opposite_box_eq_zero hx.1 hy.1, FlatLocus.box T.first_pair_opposite hx.2 hy.2⟩

theorem joint_opposite_compatible_plane_conv {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (s) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (realPlaceFourierKernel p C z s) := ⟨fiber_compatible_of_entries C s T.first_opposite_box_eq_zero fun v statusFlagWeight ↦ (hz v statusFlagWeight).1, fiber_compatible_of_entries C s T.first_pair_opposite fun v statusFlagWeight ↦ (hz v statusFlagWeight).2⟩

theorem shift (hx : MetricCone.FlatLocus n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_box_distrib, cone_box_comm (c • n₀), (FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero T.first_opposite_box_eq_zero c) (hx.flat_locus_smul_directions c) ((T.keep.smul c).flat_locus_smul_directions c)).symm]

theorem box_assoc_on_compatible_points (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (FlatLocus.box T.first_opposite_box_eq_zero hx.1 hy.1), T.shift hy.1, FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero T.first_pair_opposite c) (hx.2.flat_locus_smul_directions c)
    (hy.2.flat_locus_smul_directions c), FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero T.first_opposite_box_eq_zero c) (hx.1.flat_locus_smul_directions c)
    ((FlatLocus.box T.first_opposite_box_eq_zero hy.1 (T.keep.smul c)).flat_locus_smul_directions c)]

theorem dist_box_le_sum_dist (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero T.first_opposite_box_eq_zero c) ((FlatLocus.box T.first_opposite_box_eq_zero hx.1 (T.keep.smul c)).flat_locus_smul_directions c)
    ((FlatLocus.box T.first_opposite_box_eq_zero hy.1 (T.keep.smul c)).flat_locus_smul_directions c), FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero T.first_pair_opposite c) (hx.2.flat_locus_smul_directions c)
    (hy.2.flat_locus_smul_directions c)]

theorem box_interchange_of_pairing_representers (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (FlatLocus.box T.first_opposite_box_eq_zero hx.1 hy.1), cone_box_comm (c • n₀) x, cone_box_comm (c • n₁) y, cone_box_comm (x ⊞₂ c • n₀),
    ← FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero T.first_opposite_box_eq_zero c) ((FlatLocus.box T.first_opposite_box_eq_zero hy.1 (T.keep.smul c)).flat_locus_smul_directions c) (hx.1.flat_locus_smul_directions c),
    cone_box_comm (y ⊞₂ c • n₁) x, ← FlatLocus.box_assoc_on_compatible_points (smul_box_eq_zero_of_box_eq_zero T.first_pair_opposite c) (hx.2.flat_locus_smul_directions c) (hy.2.flat_locus_smul_directions c)]

theorem line_pairing_direction_and_compat (hx : MetricCone.FlatLocus n₀ n₀' x) : conePairing x (n₀ ⊞₂ n₁) = conePairing x n₀ + conePairing x n₁ := by
  rw [cone_box_comm, FlatLocus.pairing_sum_le_pairing_box T.first_opposite_box_eq_zero T.keep hx, add_comm]

/-- Shifting every term by the scaled convolution of two compatible opposite directions shifts the projective convolution by the same direction times the cardinality. -/
theorem plane_convolution_shift_by_two_pairs {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = realPlaceFourierKernel p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [fiber_congr_on_finset (z' := fun v ↦ z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v statusFlagWeight ↦ T.shift (hz v statusFlagWeight).1 c]
  have h1 := projective_fiber_calculation (z := fun v ↦ z v ⊞₂ c • n₁) C s T.first_opposite_box_eq_zero
    (fun v statusFlagWeight ↦ FlatLocus.box T.first_opposite_box_eq_zero (hz v statusFlagWeight).1 (T.keep.smul c)) c
  have h2 := projective_fiber_calculation (z := z) C s T.first_pair_opposite (fun v statusFlagWeight ↦ (hz v statusFlagWeight).2) c
  rw [h1, h2, ← T.shift (T.joint_opposite_compatible_plane_conv hz s).1]

end CompatibleOppositePairs

theorem plane_pairing_zero_of_opposite_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) {C}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, conePairing (z v) n = 0 ∧ conePairing (z v) n' = 0) (s) : conePairing (realPlaceFourierKernel p C z s) n = 0 := by
  have h1 := sum_pairings_le_plane_pairing C s n (z := z)
  have h2 := sum_pairings_le_plane_pairing C s n' (z := z)
  rw [Finset.sum_eq_zero fun v statusFlagWeight ↦ (h v statusFlagWeight).1] at h1
  rw [Finset.sum_eq_zero fun v statusFlagWeight ↦ (h v statusFlagWeight).2] at h2
  have h3 := fiber_compatible_of_entries C s hn fun v statusFlagWeight ↦ (by simp [MetricCone.FlatLocus, (h v statusFlagWeight).1, (h v statusFlagWeight).2] : MetricCone.FlatLocus n n' (z v))
  unfold MetricCone.FlatLocus at h3; linarith

theorem isDigitWeight_zero : IsDigitWeight p 0 := by
  exact IsDigitWeight.const 0

theorem integrable_slope_product {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ'}
    (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') : Integrable (fun μ ↦ (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

/-- Two independent residue vectors admit admissible dual functionals that take the Kronecker delta values on the pair. -/
private theorem exists_dual_pair_for_indep_vectors {d d'} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → DigitCovector p, (∀ α, IsFiniteNonzeroCovector p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : DigitVector p →ₗ[ZMod p] DigitVector p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ ↦ Finsupp.filter_add,
      map_smul' := fun _ _ ↦ Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β ↦ (Finsupp.filter_eq_self_iff _ _).2 fun n hn ↦
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α ↦ LinearMap.exists_extend (b.coord α)
  have statusFlagWeight : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β ↦ by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α ↦ g α ∘ₗ π, fun α ↦ ⟨fun h0 ↦ ?_, ?_⟩, fun α β ↦ by simp [hπ, statusFlagWeight]⟩
  · simpa [hπ, statusFlagWeight] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section DigitFiltrationModel

variable (B : DigitFiltrationModel p M) {d d' : DigitVector p} {a b a' b' : ℝ → ℝ≥0}

theorem realization_zero_test_function (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.vector_smul_invariant isDigitWeight_zero 0 hd


theorem dist_lifted_realization (ha : IsDigitWeight p a) (ha' : IsDigitWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, IsDigitWeight p g → IsDigitWeight p g' → Integrable (fun μ ↦ (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' ↦ integrable_slope_product B.measure_compl_digit_interval hg hg'
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, B.vector_pairing_eq_basis_pairing ha ha hd, B.vector_pairing_eq_basis_pairing ha' ha' hd, B.vector_pairing_eq_basis_pairing ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

/-- The squared distance between weighted convolutions on two independent lines is the sum of their individual squared distances. -/
theorem indep_line_box_dist_sq_add (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsDigitWeight p a) (hb : IsDigitWeight p b)
    (ha' : IsDigitWeight p a') (hb' : IsDigitWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, hFunctionalVanishes⟩ := exists_dual_pair_for_indep_vectors hd
  obtain ⟨K, hK, hm, -⟩ := B.flat_reindex_sumSumSumComm ![d, d'] φ hφ hFunctionalVanishes
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → conePairing (x ⊞₂ y) z = conePairing x z + conePairing y z := @fun x y z hx hy hz ↦ by
    rw [cone_pairing_comm, hK.add _ hx _ hy _ hz, cone_pairing_comm z x, cone_pairing_comm z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := fun hx hy hz ↦ hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have hFirstDerivedBound := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at hFirstDerivedBound
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self]
  rw [e1, e2, hFirstDerivedBound]
  linarith [B.pairing_F_F_eq_zero_of_independent ha hb hd, B.pairing_F_F_eq_zero_of_independent ha hb' hd, B.pairing_F_F_eq_zero_of_independent ha' hb hd, B.pairing_F_F_eq_zero_of_independent ha' hb' hd, cone_pairing_comm (B.F b d') (B.F a d),
    cone_pairing_comm (B.F b' d') (B.F a' d), cone_pairing_comm (B.F b d') (B.F a' d), cone_pairing_comm (B.F a' d) (B.F a d), cone_pairing_comm (B.F b' d') (B.F b d')]

end DigitFiltrationModel

end Shukta.DigitFiltrations.ProjectiveLiftEstimates
end
end
