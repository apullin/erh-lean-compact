module

public import Shukta.DigitFiltration.SuccessorFiltrationLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

theorem IsLocallyUniform.uniform_joint_digit_frame {n} {L L' : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement L L')) :
    IsLocallyUniform fun ω (a : Fin 2 × Fin n) ↦ (zmodBaseDigit p a.2 ∘ ![L, L'] a.1) ω :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h.uniform_fin_two_tuple_of_pair
    ((Equiv.piCongrRight fun _ ↦ .ofBijective _ (bijective_prime_power_digit_expansion n)).trans
      (Equiv.curry ..).symm)

namespace SuccessorFiltrationRealization
open SuccessorBasisFiltrations LiftBasisCoordinates
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {ϱ shiftLevelAlt : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltration W (j + 1)}
include h hG
open Finsupp in
private theorem Lift.shearTransform (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') (hShiftNonneg : ϱ ≤ shiftLevelAlt) (m : ℕ)
    (hm : (m : ZMod p) = 0 ∨ m = 1 ∧ ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ)
    {L L'} (hL : IsLocallyUniform (commonRefinement L L')) :
    q (L + m • L') ⊞₂ q' L' = q L ⊞₂ q' L' := by
  -- Separate the lifted base and residue lines in the embedding for each basis.
  have a g := hq.lift_eventually_shear_matched h hG g 0
  have b g := hq'.lift_eventually_shear_matched h hG g 1
  have E g := O.embedding_box_on_matched_closure h hG
    (a g).stepBoxUnion_mem_sublattice (b g).stepBoxUnion_mem_sublattice
  have U g := O.embedding_box_on_matched_closure h hG
    (scaled_successor_and_up_shear_matched h hG g 0 ϱ).2.stepBoxUnion_mem_sublattice
    (scaled_successor_and_up_shear_matched h hG g 1 shiftLevelAlt).2.stepBoxUnion_mem_sublattice
  have R g := O.box_reorder_two_lifted_basis_terms h hG
    (O.weighted_line_orthogonal_to_lifted_basis h hG g hq.filtrationEntropyProfile (reduced_basis_image_ne_zero g 0))
    (O.weighted_line_orthogonal_to_lifted_basis h hG g hq'.filtrationEntropyProfile (reduced_basis_image_ne_zero g 1))
    ϱ shiftLevelAlt
  simp only [O.embedding_preserves_nnreal_smul] at U
  simp only [hq.embed_lift_eval_eq_up_box_line h hG (reduced_basis_image_ne_zero _ _),
    hq'.embed_lift_eval_eq_up_box_line h hG (reduced_basis_image_ne_zero _ _), R, G', ← U] at E

  -- Transport the inputs to the first two coordinates and shear the first one.
  have u := even_basis_first_pair_uniform (1 : PrimePowerFinitaryAut p j)
  obtain ⟨σ, rfl, rfl⟩ := u.exists_rename_pair_of_same_law hL
  obtain ⟨g, ga, gb⟩ := exists_aut_first_two_of_reduce_indep
    (a := (residueBasisVector 0 + (m : ZMod (p ^ (j + 1))) • residueBasisVector 1 : PrimePowerCoordinateModule p j))
    (b := residueBasisVector 1) (by
      simp only [reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector]
      apply linear_independent_sheared_basis_pair)
  change q (renameDigits σ fun ω ↦ _ + m • _) ⊞₂ _ = _
  rw [← hq.is_equivariant_replication_family.eqv σ _ (u.joint_uniform_add_fiberwise (m • ·)).joint_uniform_fst,
    ← hq'.is_equivariant_replication_family.eqv σ _ u.snd,
    ← hq.is_equivariant_replication_family.eqv σ _ u.joint_uniform_fst, ← smul_box_eq, ← smul_box_eq]
  congr 1

  -- The same shear fixes both the partition model and the lifted base.
  have shear {x : PrimePowerFiltration W _} (e : Eqv x) (l : Le x x) :=
    Le.closed_under_nsmul (e.smul _) (e.smul _) (l.sub_smul_le hShiftNonneg) m u
  have X g := (a g).box h hG (b g)
  have P := X g
  have Y := E g
  simp only [ga, gb, hom_eval_add, digit_linear_form_smul, ← nsmul_eq_mul] at P Y
  refine O.embedding_inj_on_matched_closure h hG (P.congr h hG (by
    rw [signed_basis_two_nonnegative_terms, signed_basis_two_nonnegative_terms, ga, gb]
    simp only [hom_eval_add, digit_linear_form_smul, ← nsmul_eq_mul]
    exact shear partitionFiltration_equivariant partitionFiltration_le_self)).stepBoxUnion_mem_sublattice
    (X 1).stepBoxUnion_mem_sublattice ?_
  have up := hG.up_filtration_properties h j.le_succ
  erw [Y, E 1, shear up.1.eqv up.2.1]
  simp only [identity_basis_image, reduce_residue_vector_add, reduce_residue_vector_smul,
    reduce_residue_basis_vector, lowest_digit_eq_reduction, map_natCast]
  rcases hm with e | ⟨e, le⟩
  · simp [e]
  simp [e, O.Z.projective_line_box_shear_of_weight_le hq.filtrationEntropyProfile hq'.filtrationEntropyProfile le]

theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift shiftLevelAlt γ' q') (hShiftNonneg : ϱ ≤ shiftLevelAlt)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL ↦ by
  simpa using! hq.shearTransform h hG hq' hShiftNonneg 1 (.inr ⟨rfl, hγ⟩) hL

theorem scaled_up_is_zero_weight_lift (O : SuccessorFiltrationRealization D η l G) ϱ :
    O.Lift ϱ 0 fun E ↦ ϱ • G.up (j + 1) E := by
  simpa using (O.up_is_zero_weight_lift h hG).smul h hG ϱ

theorem Lift.shift (hq : O.Lift ϱ γ q) (hShiftNonneg : ϱ ≤ shiftLevelAlt) {L L'} (hL : IsLocallyUniform (commonRefinement L L')) :
    q (fun ω ↦ L ω + p * L' ω) ⊞₂ shiftLevelAlt • G.up (j + 1) L' =
      q L ⊞₂ shiftLevelAlt • G.up (j + 1) L' := by
  simpa using! hq.shearTransform h hG (O.scaled_up_is_zero_weight_lift h hG shiftLevelAlt) hShiftNonneg p (by simp) hL

/-- A unit matrix whose reduced first row determines the given direction yields the corresponding projective lift pair. -/
theorem Lift.lift_box_eq_projective_pair (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmodBaseDigit p 0 (g 0 0) = 0
      | (s : ZMod p) => zmodBaseDigit p 0 (g 0 1) = s * zmodBaseDigit p 0 (g 0 0)) :
    q (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (windowLogLinearForm (g 1) ![E₁, E₂]) =
      indexedStep q (fun E ↦ ϱ • G.up (j + 1) E) E₁ E₂ s := by
  -- Eliminate the lower left entry after normalizing the first row by a unit.
  have stabilize {x y} a b c d (hE : IsLocallyUniform (commonRefinement x y)) (hb : zmodBaseDigit p 0 b = 0)
      (hu : IsUnit (a * d - b * c)) :
      q (fun ω ↦ a * x ω + b * y ω) ⊞₂ ϱ • G.up _ (fun ω ↦ c * x ω + d * y ω) =
        q x ⊞₂ ϱ • G.up _ y := by
    have Z := O.scaled_up_is_zero_weight_lift h hG ϱ
    obtain ⟨u, rfl⟩ : IsUnit a := by
      simp_all [is_unit_iff_lowest_digit_ne_zero, lowest_digit_eq_reduction]
    let m := (↑u⁻¹ * b).val
    have hm : (m : ZMod p) = 0 := by simp_all [m, lowest_digit_eq_reduction]
    obtain ⟨w, hw⟩ : IsUnit (d - c * m) := by
      simp_all [is_unit_iff_lowest_digit_ne_zero, lowest_digit_eq_reduction]
    have t := hE.joint_uniform_add_fiberwise (m • ·)
    have k := Le.closed_under_nsmul Z.is_equivariant_replication_family.eqv hq.is_equivariant_replication_family.eqv
      (Z.mono h hG hq le_rfl (by simp)) c.val (t.swap.shearTransform fun _ ↦ w.mulLeft)
    conv_rhs =>
      erw [← hq.shearTransform h hG Z le_rfl m (.inl hm) hE, cone_box_comm,
        ← Z.toActionUnit h hG w hE.snd, ← k, cone_box_comm, ← hq.toActionUnit h hG u t.joint_uniform_fst]
    simp [m, hw, mul_add, ← mul_assoc]
    ring_nf

  have hd := g.det_fin_two ▸ g.isUnit_iff_isUnit_det.1 hg
  cases s
  case' infty =>
    convert stabilize (g 0 1) _ (g 1 1) (g 1 0) hE.swap hs (by simpa using hd.neg) using 1
  case' coe s =>
    convert stabilize (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0)
      (hE.joint_uniform_add_fiberwise (s.val * ·))
      (by simp_all [lowest_digit_eq_reduction, -ZMod.castHom_apply])
      (by convert hd using 1; ring) using 1
  all_goals first | rfl | unfold windowLogLinearForm; simp; ring_nf

end SuccessorFiltrationRealization

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveLiftEstimates

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

section ProjectiveConvolutionShifts

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

theorem fiber_congr_on_finset (h : ∀ v ∈ C, z v = z' v) : realPlaceFourierKernel p C z s = realPlaceFourierKernel p C z' s := ProjectiveDigit.fiber_congr_on_finset C s h

theorem sum_pairings_le_plane_pairing u : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (realPlaceFourierKernel p C z s) u :=
  le_of_eq_of_le (by simp) (sum_pairing_le_projective_conv ..)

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

theorem joint_opposite_compatible_box (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (x ⊞₂ y) := ⟨hx.1.box T.1 hy.1, hx.2.box T.2 hy.2⟩

theorem joint_opposite_compatible_plane_conv {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (s) : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (realPlaceFourierKernel p C z s) := by
  simp only [IsCompatibleWithBothPairs, forall_and] at hz
  exact ⟨ProjectiveDigit.fiber_compatible_of_entries C s T.1 hz.1,
    ProjectiveDigit.fiber_compatible_of_entries C s T.2 hz.2⟩

theorem shift (hx : MetricCone.FlatLocus n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  simpa [smul_box_distrib, cone_box_comm] using
    box_ray_shifts_of_pairing_additive _ _ _ (hx.pairing_box_eq_add_of_flat_locus T.1 (T.3.smul c)) 0 c

theorem box_assoc_on_compatible_points (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.joint_opposite_compatible_box hx hy).1, T.shift hy.1]
  have k := box_ray_shifts_of_pairing_additive _ _ _ (hx.2.pairing_box_eq_add_of_flat_locus T.2 hy.2) 0 c
  simp at k
  symm
  simpa [k] using box_ray_shifts_of_pairing_additive _ _ _
    (hx.1.pairing_box_eq_add_of_flat_locus T.1 (hy.1.box T.1 (T.3.smul c))) 0 c

-- @[keep_shukta_api]
theorem dist_box_le_sum_dist (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add
    ((hx.1.box T.1 (T.3.smul c)).pairing_box_eq_add_of_flat_locus T.1 (hy.1.box T.1 (T.3.smul c))),
    RankedSubspaceSystem.dist_scaled_convolution_of_pairing_add (hx.2.pairing_box_eq_add_of_flat_locus T.2 hy.2)]

theorem box_interchange_of_pairing_representers (hx : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' x) (hy : IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.box_assoc_on_compatible_points hx hy, T.shift hy.1]
  have k := box_ray_shifts_of_pairing_additive _ _ _
    (hx.1.pairing_box_eq_add_of_flat_locus T.1 (hy.1.box T.1 (T.3.smul c)))
  have e := k 0 c
  simp [cone_box_comm] at e
  simpa [e, cone_box_comm] using k c 0

theorem line_pairing_direction_and_compat (hx : MetricCone.FlatLocus n₀ n₀' x) : conePairing x (n₀ ⊞₂ n₁) = conePairing x n₀ + conePairing x n₁ := by
  rw [cone_box_comm, T.3.pairing_sum_le_pairing_box T.1 hx, add_comm]

-- @[keep_shukta_api]
/-- Shifting every term by the scaled convolution of two compatible opposite directions shifts the projective convolution by the same direction times the cardinality. -/
theorem plane_convolution_shift_by_two_pairs {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, IsCompatibleWithBothPairs n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = realPlaceFourierKernel p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [fiber_congr_on_finset C s fun v h ↦ T.shift (hz v h).1 c,
    plane_convolution_shift T.1 (fun v h ↦ (is_split_along_iff_flat_locus T.1).2 ((hz v h).1.box T.1 (T.3.smul c))),
    plane_convolution_shift T.2 (fun v h ↦ (is_split_along_iff_flat_locus T.2).2 (hz v h).2),
    ← T.shift (T.joint_opposite_compatible_plane_conv hz s).1]

end CompatibleOppositePairs

theorem plane_pairing_zero_of_opposite_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) {C}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, conePairing (z v) n = 0 ∧ conePairing (z v) n' = 0) (s) : conePairing (realPlaceFourierKernel p C z s) n = 0 := by
  simp [forall_and] at h
  have k := sum_pairings_le_plane_pairing C (z := z) s
  linarith [pairing_sum_nonpos_of_box_eq_zero hn (realPlaceFourierKernel p C z s), k n, k n',
    Finset.sum_eq_zero h.1, Finset.sum_eq_zero h.2]

theorem isDigitWeight_zero : IsDigitWeight p 0 := IsDigitWeight.const 0

section DigitFiltrationModel

variable (B : DigitFiltrationModel p M) {d d' : DigitVector p} {a b a' b' : ℝ → ℝ≥0}

theorem realization_zero_test_function (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.vector_smul_invariant isDigitWeight_zero 0 hd

theorem dist_lifted_realization (ha : IsDigitWeight p a) (ha' : IsDigitWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m :=
  B.weighted_line_dist_sq_eq_l2 ha ha' hd

/-- The squared distance between weighted convolutions on two independent lines is the sum of their individual squared distances. -/
theorem indep_line_box_dist_sq_add (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsDigitWeight p a) (hb : IsDigitWeight p b)
    (ha' : IsDigitWeight p a') (hb' : IsDigitWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h⟩ := exists_finite_biorthogonal_covectors _ hd
  obtain ⟨K, hK, hm, -⟩ := B.flat_reindex_sumSumSumComm _ φ hφ h
  simp at hm
  simp (maxDischargeDepth := 4) [dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, *, hK.box, hK.add,
    cone_pairing_comm (_ ⊞₂ _), LinearIndependent.pair_symm_iff.1 hd, B.pairing_F_F_eq_zero_of_independent, cone_pairing_comm]
  ring

end DigitFiltrationModel

end Shukta.DigitFiltrations.ProjectiveLiftEstimates
end
end
