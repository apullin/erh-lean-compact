module

public import DigitFiltration.Projective.SplitComponentBounds
import DigitFiltration.Projective.StarNormBounds
public import Ultraproduct.EquivariantExtensions
import Filtration.Valued.StepComparisons
public import Filtration.Partition.EntropyInputs

/-! Defines digit product probability, local uniformity, independence, and transported coordinate blocks alongside invariant split witnesses. -/

section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ProjectiveDigitRealization EquivariantFiltrationGeometry

open EquivariantRankMorphism in
theorem push_box_smul_of_complementary {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (d : EquivariantRankMorphism a b)
    {x x' z : M.F} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x')) (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) (t : ℝ≥0) :
    d.actOnFiltration2 (z ⊞₂ t • x) = d.actOnFiltration2 z ⊞₂ t • d.actOnFiltration2 x := by
  have hk := map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h hz
  have hle : conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 (t • x)) ≤ conePairing z (t • x) := by
    rw [actOnFiltration2, actOnFiltration2, rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, hk.2.1]
  rw [actOnFiltration2, map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism hle, rank_morphism_map_smul]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
open BoundedMeasurableProfile in
/-- Packages a projective filtration and an invariant element realizing opposite table pair elements. -/
structure InvariantSplitWitness (σ : ProjectiveFiltrationModel K p) (l : ℝ≥0) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  scale_admissible : IsRegularRoundingLevel p σ.B.m l
  adjustedBasisAverage : σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage = σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0
  push_invariant_eq : σ.S.d.actOnFiltration2 u = σ.B.realizeFiltration (const l).roundingExcess (const l).roundingShortfall 0
  fixed : ∀ g, σ.S.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) u = u
  pairCompatibility : σ.X.IsParallelToDigitBasis 0 u
/-- Adds the half-scaled base h-component to an invariant element u via lattice convolution. -/
def shiftedInvariantElem {σ : ProjectiveFiltrationModel K p} (l : ℝ≥0) u :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace InvariantSplitWitness
variable {σ : ProjectiveFiltrationModel K p} {l : ℝ≥0} {Φ : ApproximateProjectiveFiltration (l • σ.X) 0} {u} (h : InvariantSplitWitness σ l Φ u)
include h
theorem push_split_u_complementary : ValuedFiltration.IsOppositeFiltration (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) (σ.S.d.actOnFiltration2 u) := by
  rw [h.adjustedBasisAverage, h.push_invariant_eq]
  exact σ.B.mixed_profile_coords_are_opposite _ _ 0

theorem scaled_X_orth_zero_u : (l • σ.X).IsParallelToDigitBasis 0 u :=
  (is_opposite_basis_filtrations σ.X 0).is_split_along_scale_pair h.pairCompatibility l

omit h in
theorem scaled_X_orth_zero_split_part (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) : (l • σ.X).IsParallelToDigitBasis 0 Φ.adjustedBasisAverage := by
  have ho := is_opposite_basis_filtrations (l • σ.X) 0
  exact ho.is_split_along_box (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1 (ho.is_split_along_smul ho.is_split_along_opposite_right _)

omit h in
private theorem push_orth_zero_of_orth_zero {z} (hz : (l • σ.X).IsParallelToDigitBasis 0 z) :
    (l • σ.X').IsParallelToDigitBasis 0 (σ.S.d.actOnFiltration2 z) := by
  have hc := σ.modelTransfer.smul l
  show ValuedFiltration.IsSplitAlongFiltration ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.actOnFiltration2 z)
  rw [hc.1, hc.2]
  exact (map_parallel_and_pairing_eq σ.S.d.toRankPreservingSubspaceMorphism hc.pairwise_split hz).1

private theorem push_base_and_shifted_inv_eq :
    σ.S.d.actOnFiltration2 Φ.b = σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.actOnFiltration2 (shiftedInvariantElem l u) = σ.S.d.actOnFiltration2 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.modelTransfer.smul l
  have hb := (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1
  have ho := is_opposite_basis_filtrations (l • σ.X') 0
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage, shiftedInvariantElem, push_box_smul_of_complementary σ.S.d hc.pairwise_split.symm hb.symm, ← hc.2,
    push_box_smul_of_complementary σ.S.d hc.pairwise_split.symm h.scaled_X_orth_zero_u.symm, ← hc.2,
    (ho.symm.smul _).box_box_opposite_cancel (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem shifted_inv_fixed_by_shift_group (g : finitaryDigitAutomorphisms p) : σ.S.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (shiftedInvariantElem l u) = shiftedInvariantElem l u := by
  rw [shiftedInvariantElem, group_act_box, EquivariantFiltrationGeometry.generated_subspace_action_smul_apply, h.fixed, shifted_action_fixes_first_dual_step]

theorem push_base_shifted_inv_complementary : ValuedFiltration.IsOppositeFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) := by
  have ho := is_opposite_basis_filtrations (l • σ.X') 0
  rw [h.push_base_and_shifted_inv_eq.1, h.push_base_and_shifted_inv_eq.2]
  exact (ho.smul _).box h.push_split_u_complementary (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero (scaled_X_orth_zero_split_part Φ)) _)
    (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero h.scaled_X_orth_zero_u) _)

theorem base_shifted_inv_complementary : ValuedFiltration.IsOppositeFiltration Φ.b (shiftedInvariantElem l u) := is_opposite_of_map_is_opposite σ.S.d.toRankPreservingSubspaceMorphism h.push_base_shifted_inv_complementary

open BoundedMeasurableProfile in
theorem push_orth_pair_table_f_one (δ : BoundedMeasurableProfile) :
    ValuedFiltration.IsSplitAlongFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) ((σ.B.filtrationEntropyProfile δ).f 1) := by
  have hP := is_opposite_basis_filtrations (σ.B.filtrationEntropyProfile δ) 1
  have kf : ∀ γ, (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 ((σ.B.filtrationEntropyProfile γ).f 0) := fun γ ↦
    (σ.B.compat_of_isDominated γ δ).vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 1) (by simp) (digit_basis_vector_ne_zero 0) (.inl (by simp))
  have hDualBasisParallel : ∀ γ, (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 ((σ.B.filtrationEntropyProfile γ).h 0) := fun γ ↦
    (σ.B.compat_of_isDominated γ δ).dual_filtration_compatible_off_index _ (by norm_num)
  have el := σ.B.profile_image_const_eqv_smul l
  have kl :=
    ((σ.exact_split_of_norm_sq_eq h.scale_admissible Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 (σ.S.d.actOnFiltration2 Φ.b) := by
    rw [h.push_base_and_shifted_inv_eq.1, ← el.1]
    exact hP.is_split_along_box kl (hP.is_split_along_smul (kf (const l)) _)
  have k₂ : (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) := by
    rw [h.push_base_and_shifted_inv_eq.2, ← el.2, h.push_invariant_eq, ProfileRepresentation.realizeFiltration]
    exact hP.is_split_along_box (hP.is_split_along_box (kf (const l).roundingExcess) (hDualBasisParallel (const l).roundingShortfall))
      (hP.is_split_along_smul (hDualBasisParallel (const l)) _)
  exact (mutual_filtration_parallelism h.push_base_shifted_inv_complementary hP k₁ k₂).1

theorem orth_pair_level_one_f_h {G : ProjectiveDigitRealization σ.S.src.a} (hc : AreCompatibleRealizations σ.X G) (hG : Φ.IsParallelCompatible G 0)
    (hu : G.IsParallelToDigitBasis 1 u) :
    ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) (G.f 1) ∧ ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) (G.h 1) := by
  have ho := is_opposite_basis_filtrations G 1
  have hScaledFiltrationFixed : G.IsParallelToDigitBasis 1 Φ.b := by
    simpa using ((ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ hG).2 (e p 0) (coordinateCovector p 0) (coordinate_covector_is_finite 0) (by simp)).1
  have hShiftedInvOrth : G.IsParallelToDigitBasis 1 (shiftedInvariantElem l u) :=
    ho.is_split_along_box hu (ho.is_split_along_smul (ho.is_split_along_smul (hc.dual_filtration_compatible_off_index G zero_ne_one) l) _)
  exact mutual_filtration_parallelism h.base_shifted_inv_complementary ho hScaledFiltrationFixed hShiftedInvOrth

theorem orth_pair_and_nonneg_shifted_inv {z : σ.S.src.M.F} (hf : conePairing z ((l • σ.X).f 0) = 0)
    (hh : conePairing z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ conePairing z Φ.adjustedBasisAverage) (h₂ : 0 ≤ conePairing z u) : ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) z ∧ 0 ≤ conePairing z (shiftedInvariantElem l u) := by
  have ho := is_opposite_basis_filtrations (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).box_box_opposite_cancel
    (ho.is_split_along_scale_pair (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1 _).symm
  have i₁ := pairing_sum_le_pairing_box z Φ.adjustedBasisAverage ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := pairing_sum_le_pairing_box z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage] at h₁ i₁
  rw [e, cone_pairing_smul_right, hf] at i₁
  rw [cone_pairing_smul_right, hh, ← shiftedInvariantElem] at i₂
  exact ⟨h.base_shifted_inv_complementary.mem_parallel_set_of_pairing_add_nonneg (by linarith), by linarith⟩

open EquivariantRankEmbedding in
/-- Identifies the pushed glued filtration with the level-one entry of the shifted valuation table. -/
theorem push_glued_H0_eq_shifted_table_f_one {T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) T)
    {c : EquivariantRankMorphism (σ.S.src.a.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) T.src.a}
    (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism Φ.b (E.i.actOnFiltration2 (shiftedInvariantElem l u)))
    (hd : ∀ x, conePairing (σ.S.d.actOnFiltration2 x) (σ.S.d.actOnFiltration2 Φ.b) ≤ conePairing x Φ.b →
      ValuedFiltration.IsSplitAlongFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) (σ.S.d.actOnFiltration2 x) →
        T.d.actOnFiltration2 (c.actOnFiltration2 x) = E.i'.actOnFiltration2 (σ.S.d.actOnFiltration2 x)) :
    T.d.actOnFiltration2 (c.actOnFiltration2 Φ.H₀ ⊞₂ E.i.actOnFiltration2 (shiftedInvariantElem l u)) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.exact_split_of_norm_sq_eq h.scale_admissible Φ
  have ho := h.push_base_shifted_inv_complementary
  have hPairOrthShifted := h.push_orth_pair_table_f_one (BoundedMeasurableProfile.const l).roundProfileUp
  have hDualComponentCompatibility := ho.is_split_along_box ho.is_split_along_opposite_left hPairOrthShifted
  rw [← hH] at hDualComponentCompatibility
  have e₁ := hd Φ.H₀ hip.le hDualComponentCompatibility
  have e₂ : T.d.actOnFiltration2 (E.i.actOnFiltration2 (shiftedInvariantElem l u)) = E.i'.actOnFiltration2 (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) := E.comm _
  have a₁ := hc.opposite_pairs.pairing_opposite_eq_neg (hc.pairwise_split Φ.H₀)
  rw [hc.cone_pairing_eq_joint_moment] at a₁
  have hle : conePairing (T.d.actOnFiltration2 (c.actOnFiltration2 Φ.H₀)) (T.d.actOnFiltration2 (E.i.actOnFiltration2 (shiftedInvariantElem l u))) ≤
      conePairing (c.actOnFiltration2 Φ.H₀) (E.i.actOnFiltration2 (shiftedInvariantElem l u)) := by
    rw [e₁, e₂, actOnFiltration2, actOnFiltration2, isometric_hom_map_innerProd_eq, ho.pairing_opposite_eq_neg hDualComponentCompatibility, hip]
    exact a₁.ge
  refine (map_box_eq_of_pairing_le T.d.toRankPreservingSubspaceMorphism hle).trans ?_
  show T.d.actOnFiltration2 _ ⊞₂ T.d.actOnFiltration2 _ = _
  rw [e₁, e₂, actOnFiltration2, actOnFiltration2, actOnFiltration2, ← map_filtration_convolution, hH, cone_box_comm (σ.S.d.actOnFiltration2 Φ.b),
    ho.box_box_opposite_cancel hPairOrthShifted]

theorem exists_ext_lifted_lines :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) T) (Q : PrimalDigitRealization T.src.a),
    (∀ v ≠ 0, T.d.actOnFiltration2 (Q.F v) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).F (embedDigitVector succIndexEmbedding v))) ∧
    (p ^ 2 + 1) * radialNorm (Q.F (e p 0)) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ Q.F (projectiveDigitVector s)) ^ 2 ∧
    (∀ G, AreCompatibleRealizations σ.X G → Φ.IsParallelCompatible G 0 → G.IsParallelToDigitBasis 1 u → Q.IsParallelCompatible ((G.transportData succIndexEmbedding).mapAlongEmbedding E.i)) ∧
    ∀ z, conePairing z ((l • σ.X).f 0) = 0 → conePairing z ((l • σ.X).h 0) = 0 → 0 ≤ conePairing z Φ.H₀ → 0 ≤ conePairing z Φ.adjustedBasisAverage →
      0 ≤ conePairing z u → 0 ≤ conePairing (E.i.actOnFiltration2 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    exists_extension_with_opposite_retract (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) Φ.b (shiftedInvariantElem l u) h.push_base_shifted_inv_complementary Φ.shifted_action_fixes_basis_average h.shifted_inv_fixed_by_shift_group
  obtain ⟨Q, hQ, -, hLineNormSqIneq, -, hApproximationCompatible⟩ := ApproximateProjectiveFiltration.exists_ext_lifted_lines Φ σ.S.src.one (σ.exact_split_of_norm_sq_eq h.scale_admissible Φ).1.le
    c hc fun g ↦ (E.i.filtration_map_commutes_with_action g _).symm.trans (congrArg E.i.actOnFiltration2 (h.shifted_inv_fixed_by_shift_group g))
  have h0 : T.d.actOnFiltration2 (Q.F (e p 0)) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) := by
    rw [hQ]
    exact h.push_glued_H0_eq_shifted_table_f_one E hc hd
  refine ⟨T, E, Q, fun v statusFlagWeight ↦ ?_, hLineNormSqIneq, fun G hCompatX hG hu ↦ ?_, fun z hf hh hH hbl hu ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_renaming_weightedCopies_move statusFlagWeight
    rw [← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), EquivariantRankMorphism.filtration_map_commutes_with_action, h0, ← EquivariantRankEmbedding.filtration_map_commutes_with_action]
    congr 1
    exact act_shifted_basis_filtration _ g 0
  · obtain ⟨G', hConfigurationTransport, hLiftedLineCompat⟩ := hApproximationCompatible G hG
    obtain ⟨k₁, k₂⟩ := h.orth_pair_level_one_f_h hCompatX hG hu
    rw [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis, IsParallelToDigitBasis, hConfigurationTransport.1, hConfigurationTransport.2,
      hci ((G.transportData succIndexEmbedding).f 0) (by rw [reindex_realization_vector_basis]; simpa using k₁),
      hci ((G.transportData succIndexEmbedding).h 0) (by rw [reindex_realization_dual_basis]; simpa using k₂)] at hLiftedLineCompat
    exact hLiftedLineCompat
  · obtain ⟨hRoundedCompatible, nz⟩ := h.orth_pair_and_nonneg_shifted_inv hf hh hbl hu
    rw [hQ, ← hci z hRoundedCompatible]
    have i₁ := pairing_sum_le_pairing_box (c.actOnFiltration2 z) (c.actOnFiltration2 Φ.H₀) (E.i.actOnFiltration2 (shiftedInvariantElem l u))
    have i₂ : conePairing z Φ.H₀ ≤ conePairing (c.actOnFiltration2 z) (c.actOnFiltration2 Φ.H₀) := pairing_le_rank_morphism_pairing c.toRankPreservingSubspaceMorphism z Φ.H₀
    have i₃ : conePairing (c.actOnFiltration2 z) (E.i.actOnFiltration2 (shiftedInvariantElem l u)) = conePairing z (shiftedInvariantElem l u) := by
      rw [hci z hRoundedCompatible]
      exact isometric_hom_map_innerProd_eq _ _ _ _
    linarith

end InvariantSplitWitness

end Shukta.DigitFiltrations.LiftedLineExtension
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}
  {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization EquivariantFiltrationGeometry
theorem nonneg_inner_of_step_nonneg {L} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} (hx : x.slopeMoment = 0)
    (h : ∀ t, 0 ≤ conePairing (ValuedFiltration.unitStep (y.step t)) x) : 0 ≤ conePairing y x := by
  rw [ValuedFiltration.pairing_eq_integral_centered_step]
  exact integral_nonneg fun t ↦ by simpa [hx] using h t
/-- Pushes a projective line configuration forward along an equivariant morphism. -/
theorem exists_push_line_config (Q : PrimalDigitRealization a) (i : EquivariantRankEmbedding a b) :
    ∃ Q' : PrimalDigitRealization b, ∀ v, Q'.F v = i.actOnFiltration2 (Q.F v) :=
  ⟨⟨fun v ↦ i.actOnFiltration2 (Q.F v), fun g d hd ↦ by rw [← i.filtration_map_commutes_with_action, Q.vector_equivariant g d hd],
    fun c d hc ↦ congrArg i.actOnFiltration2 (Q.vector_smul_invariant c d hc), (isometric_hom_map_mean_eq _ _ _).trans Q.mean,
    (isometric_hom_map_innerProd_eq _ _ _ _).trans Q.basis_vector_pairing_zero, by simp only [EquivariantRankEmbedding.actOnFiltration2, ← map_filtration_convolution, Q.vector_basis_shear_box]⟩, fun _ ↦ rfl⟩
theorem exists_group_elem_mapping_basis_zero {v} {ψ : DigitCovector p} (statusFlagWeight : coordinateCovector p 1 v = 0) (hψ : IsFiniteNonzeroCovector p ψ)
    (h : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v ∧ contragredientAction g (coordinateCovector p 0) = ψ ∧ contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : coordinateCovector p 1 u = 1 := by
    rw [map_sub, map_smul, statusFlagWeight, _root_.smul_zero, sub_zero]
    simp [e, coordinateCovector]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![v, u] ![ψ, coordinateCovector p 1]
    (Fin.forall_fin_two.2 ⟨hψ, coordinate_covector_is_finite 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, statusFlagWeight])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem orth_pair_F_H_of_stabilizer_fixed (X : ProjectiveDigitRealization a) {z}
    (hz : ∀ g, contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1 → a.actOnFiltration2 g z = z)
    (h : X.IsParallelToDigitBasis 0 z) {v ψ} (statusFlagWeight : coordinateCovector p 1 v = 0) (hψ : IsFiniteNonzeroCovector p ψ) (h' : ψ v ≠ 0) :
    ValuedFiltration.IsSplitAlongFiltration (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_group_elem_mapping_basis_zero statusFlagWeight (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.covector_smul_invariant _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.vector_equivariant g _ (digit_basis_vector_ne_zero 0),
    ← X.covector_equivariant g _ (coordinate_covector_is_finite 0), ← hz g hg]
  exact (isometric_hom_preserves_convolution (a.hom g) (a.subspaceRank g Unit)).2 h
theorem dual_stabilizer_fixes_line_one (Q : PrimalDigitRealization a) (g : finitaryDigitAutomorphisms p) (hg : contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1) :
    (a.comp (matrixDefectLogSum p)).actOnFiltration2 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [SubspaceSystemAction.filtration_action_comp, Q.vector_equivariant _ _ (digit_basis_vector_ne_zero 1), ← coeff_vector_coordinate_covector, transpose_apply_covector_coeff_vector g (coordinate_covector_is_finite 1), hg]

end Shukta.DigitFiltrations.LiftedLineExtension
end
set_option warn.classDefReducibility false
noncomputable section
namespace Shukta.DigitFiltrations

/-- The product space of digit assignments with an alphabet fixed at each coordinate. -/
abbrev DigitSampleSpace := ConfigSpace RichIndex
/-- The group of admissible permutations of the digit sample space. -/
abbrev DigitRenamingGroup := finiteRenamingGroup RichIndex
/-- The product probability measure of independent uniform digits in their respective alphabets. -/
def digitProductMeasure : Measure DigitSampleSpace :=
  Measure.infinitePi fun m ↦ (PMF.uniformOfFintype (Fin (AlphabetFamily.size m))).toMeasure
instance : IsProbabilityMeasure digitProductMeasure := by unfold digitProductMeasure; infer_instance
def uniformEventProb (A : DigitSampleSpace → Prop) := digitProductMeasure.real {ω | A ω}
open Classical in
def cylProb (I : Finset RichIndex) (A : DigitSampleSpace → Prop) :=
  SharedLabelAssignment.uniformEventProb fun x : (n : I) → Fin (AlphabetFamily.size (n : RichIndex)) ↦ A (extendFromDenseImage I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : DigitSampleSpace → Γ) := ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex)
abbrev commonRefinement (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : DigitSampleSpace → Γ × Δ := fun ω ↦ (Z ω, Z' ω)
/-- Acts on digit random variables by precomposition with the inverse sample-space permutation. -/
abbrev renameDigits (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : DigitSampleSpace → Γ := Z ∘ g.1.symm
/-- Restricts a digit assignment to the coordinates in a finite set. -/
def restrictDigitCoordinates (I : Finset RichIndex) : DigitSampleSpace → ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))) := fun ω n ↦ ω n
/-- A local random variable takes each value in its finite target with equal probability. -/
def IsLocallyUniform [Fintype Γ] (E : DigitSampleSpace → Γ) := Loc E ∧ ∀ c, uniformEventProb (fun ω ↦ E ω = c) = 1 / Fintype.card Γ
def Indep (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, uniformEventProb (fun ω ↦ Z ω = c ∧ Z' ω = z) = uniformEventProb (fun ω ↦ Z ω = c) * uniformEventProb (fun ω ↦ Z' ω = z)
/-- A family of local random variables has joint atom probabilities equal to the products of its marginal atom probabilities. -/
def IsIndependentDigitFamily {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, DigitSampleSpace → Γ α) :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, uniformEventProb (fun ω ↦ ∀ α, Z α ω = c α) = ∏ α, uniformEventProb (fun ω ↦ Z α ω = c α)
/-- Three local random variables satisfy the cross-multiplied conditional independence identity on all atoms. -/
def IsConditionallyIndependent (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) (E : DigitSampleSpace → Θ) :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, uniformEventProb (fun ω ↦ Z ω = c ∧ Z' ω = z ∧ E ω = e) * uniformEventProb (fun ω ↦ E ω = e) =
    uniformEventProb (fun ω ↦ Z ω = c ∧ E ω = e) * uniformEventProb (fun ω ↦ Z' ω = z ∧ E ω = e)
/-- Two random variables have the same probabilities for every singleton outcome. -/
def HasSameLaw (Z Z' : DigitSampleSpace → Γ) := ∀ c, uniformEventProb (fun ω ↦ Z ω = c) = uniformEventProb (fun ω ↦ Z' ω = c)
/-- The first random variable is constant on the fibers of the second. -/
def IsDeterminedBy (Z' : DigitSampleSpace → Δ) (Z : DigitSampleSpace → Γ) := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : DigitSampleSpace → Γ) := ∑ᶠ c, Real.negMulLog (uniformEventProb fun ω ↦ Z ω = c)
/-- Every fiber has cardinality equal to the domain size divided by the target size, expressed without division. -/
def HasEqualFiberSizes [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

/-- Uses the permutation for a digit's alphabet size to change its copy index. -/
def permuteDigitIndex (τ : ℕ → Equiv.Perm ℕ) (n : RichIndex) : RichIndex := (n.1, τ n.1 n.2)
/-- Reindexes digit assignments by a separate copy-index permutation for each alphabet size. -/
def digitCoordinatePermutation (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm DigitSampleSpace where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n ↦
    congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n ↦
    congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
/-- An involutive coordinate permutation carries one finite block to another and fixes indices outside their union. -/
def IsDigitBlockSwap (g : DigitRenamingGroup) (I I' : Finset RichIndex) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = digitCoordinatePermutation τ ∧ (∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n) ∧ I.image (permuteDigitIndex τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → permuteDigitIndex τ n = n

/-- Represents a finite coordinate block transported by a permutation of the digit space. -/
structure DigitBlock where
  g : DigitRenamingGroup
  I : Finset RichIndex
namespace DigitBlock
def quadraticEnergyBound (B : DigitBlock) := ConstraintTerm.move B.g.1 (coordPartition B.I)
/-- The transported equivalence relation of agreement outside a digit block. -/
def offBlockSetoid (B : DigitBlock) := ConstraintTerm.move B.g.1 (complCoordPartition B.I)
def Is {Γ : Type} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := Setoid.ker Z = B.quadraticEnergyBound
/-- A random variable is constant on the equivalence classes determined by a transported digit block. -/
def IsDeterminedOnBlock {Γ : Type} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := B.quadraticEnergyBound ≤ Setoid.ker Z
/-- A local random variable is determined by the transported coordinates outside the block. -/
def IsLocalOffBlock {Γ} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := Loc Z ∧ B.offBlockSetoid ≤ Setoid.ker Z
def move (g : DigitRenamingGroup) (B : DigitBlock) : DigitBlock := ⟨g * B.g, B.I⟩
def replicatedSupport (I : Finset RichIndex) : DigitBlock := ⟨1, I⟩
def IsSplitCodimOne (B B₁ B₂ : DigitBlock) :=
  ∃ (g : DigitRenamingGroup) (I₁ I₂ : Finset RichIndex), Disjoint I₁ I₂ ∧ B₁.quadraticEnergyBound = (mk g I₁).quadraticEnergyBound ∧ B₁.offBlockSetoid = (mk g I₁).offBlockSetoid ∧
    B₂.quadraticEnergyBound = (mk g I₂).quadraticEnergyBound ∧ B₂.offBlockSetoid = (mk g I₂).offBlockSetoid ∧
    B.quadraticEnergyBound = (mk g (I₁ ∪ I₂)).quadraticEnergyBound ∧ B.offBlockSetoid = (mk g (I₁ ∪ I₂)).offBlockSetoid
end DigitBlock

/-- Selects the coordinate for a given alphabet size and copy index. -/
def digitCoordinate (q l : ℕ) : RichIndex := (q - 2, l)
def tensorFunctional (q l : ℕ) : DigitSampleSpace → ZMod q := fun ω ↦ ((ω (digitCoordinate q l) : ℕ) : ZMod q)

end Shukta.DigitFiltrations
end
open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

namespace DigitProbabilityLemmas

/-- Consists of assignments of a digit to every coordinate in a given finite set. -/
abbrev FiniteDigitAssignments (I : Finset RichIndex) := (n : I) → Fin (AlphabetFamily.size (n : RichIndex))

theorem restrict_digits_fill_eq (I : Finset RichIndex) (x : FiniteDigitAssignments I) : restrictDigitCoordinates I (extendFromDenseImage I x) = x :=
  funext fun n ↦ by simp [restrictDigitCoordinates, extendFromDenseImage, n.2]

theorem apply_fill_restrict_of_depends_on {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) ω :
    Z (extendFromDenseImage I (restrictDigitCoordinates I ω)) = Z ω :=
  h fun i hi ↦ by simp [restrictDigitCoordinates, extendFromDenseImage, Finset.mem_coe.mp hi]

theorem depends_on_restrict_digit_coordinates (I : Finset RichIndex) : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  fun _ _ h ↦ funext fun n ↦ h n n.2

theorem local_restrict_digit_coordinates (I : Finset RichIndex) : Loc (restrictDigitCoordinates I) := ⟨I, depends_on_restrict_digit_coordinates I⟩

theorem depends_on_of_determined_by {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {S : Set RichIndex} (h : DependsOn Z S)
    (h' : IsDeterminedBy Z' Z) : DependsOn Z' S :=
  fun _ _ e ↦ h' _ _ (h e)

theorem depends_on_pair_union {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {I I' : Finset RichIndex}
    (h : DependsOn Z (I : Set RichIndex)) (h' : DependsOn Z' (I' : Set RichIndex)) :
    DependsOn (commonRefinement Z Z') ((I ∪ I' : Finset RichIndex) : Set RichIndex) :=
  fun _ _ e ↦ Prod.ext (h fun i hi ↦ e i (by simp [hi])) (h' fun i hi ↦ e i (by simp [hi]))

theorem determined_by_of_comp (Z : DigitSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (fun ω ↦ f (Z ω)) Z :=
  fun _ _ h ↦ congrArg f h

theorem exists_event_pred_of_determined {Z : DigitSampleSpace → Γ} {A : DigitSampleSpace → Prop} (h : IsDeterminedBy A Z) :
    ∃ P : Γ → Prop, A = fun ω ↦ P (Z ω) :=
  ⟨fun c ↦ ∃ ω, Z ω = c ∧ A ω, funext fun ω ↦ propext
    ⟨fun hA ↦ ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ ↦ (h ω' ω h₁).mp h₂⟩⟩

theorem rename_digits_mul (g h : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : renameDigits (g * h) Z = renameDigits g (renameDigits h Z) := rfl

theorem rename_digits_mul_inv_cancel (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : renameDigits g (renameDigits g⁻¹ Z) = Z := by
  rw [← rename_digits_mul, mul_inv_cancel]; rfl

private theorem restrict_subtype_eq_iff {p : RichIndex → Prop} {x y : DigitSampleSpace} :
    (fun n : {n // p n} ↦ x n) = (fun n : {n // p n} ↦ y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn ↦ congrFun h ⟨n, hn⟩, fun h ↦ funext fun n ↦ h n n.2⟩

theorem depends_on_rename_of_renaming {g : DigitRenamingGroup} {I} (hg : Renaming g.1 I) {Z : DigitSampleSpace → Γ}
    (h : DependsOn Z (I : Set RichIndex)) : DependsOn (renameDigits g Z) (I : Set RichIndex) :=
  fun x y hxy ↦ h (restrict_subtype_eq_iff.1 (hg.renaming_inv.2 x y (restrict_subtype_eq_iff.2 hxy)))

theorem tight_of_eventual_support_bound {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ Renaming g.1 I :=
  let ⟨J, shift_scale_tendsto_atTop⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, shift_scale_tendsto_atTop.mono (by simp), hK.mono (by simp)⟩

theorem exists_common_finite_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ DependsOn Z' (I : Set RichIndex) :=
  let ⟨J, shift_scale_tendsto_atTop⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, shift_scale_tendsto_atTop.mono (by simp), hK.mono (by simp)⟩

theorem measurable_restrict_digit_coordinates (I : Finset RichIndex) : Measurable (restrictDigitCoordinates I) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

theorem restrict_digits_uniform_atom (I : Finset RichIndex) (x : FiniteDigitAssignments I) :
    (digitProductMeasure.map (restrictDigitCoordinates I)).real {x} = 1 / Fintype.card (FiniteDigitAssignments I) := by
  rw [show digitProductMeasure.map (restrictDigitCoordinates I) = Measure.pi fun n : I ↦
    (PMF.uniformOfFintype (Fin (AlphabetFamily.size (n : RichIndex)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem finite_uniform_prob_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) p :
    SharedLabelAssignment.uniformEventProb (fun x ↦ p (e x)) = SharedLabelAssignment.uniformEventProb p := by
  classical simp [SharedLabelAssignment.uniformEventProb, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem uniform_event_prob_nonneg (A : DigitSampleSpace → Prop) : 0 ≤ uniformEventProb A := measureReal_nonneg

theorem finite_entropy_formula (A : DigitSampleSpace → Prop) : uniformEventProb A ≤ 1 := measureReal_le_one

theorem fin_prob_congr {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : uniformEventProb A = uniformEventProb B :=
  congrArg uniformEventProb (funext fun ω ↦ propext (h ω))

theorem digit_prob_eq_one_of_forall {A : DigitSampleSpace → Prop} (h : ∀ ω, A ω) : uniformEventProb A = 1 := by simp [uniformEventProb, h]

theorem digit_prob_eq_zero_of_false {A : DigitSampleSpace → Prop} (h : ∀ ω, ¬ A ω) : uniformEventProb A = 0 := by simp [uniformEventProb, h]

end DigitProbabilityLemmas

theorem depends_on_iff_kernel_support {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} :
    DependsOn Z (I : Set RichIndex) ↔ ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I :=
  ⟨fun h _ _ e ↦ h fun i hi ↦ congrFun e ⟨i, hi⟩, fun h _ _ e ↦ h (funext fun n ↦ e n n.2)⟩

theorem Loc.local_of_determined_by {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, DigitProbabilityLemmas.depends_on_of_determined_by hI h'⟩

theorem Loc.comp {Z : DigitSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.local_of_determined_by (DigitProbabilityLemmas.determined_by_of_comp Z f)

theorem Loc.commonRefinement {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : Loc (commonRefinement Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', DigitProbabilityLemmas.depends_on_pair_union hI hI'⟩

open Finset in
theorem Loc.indexedSubspaceProduct {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α ↦ Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨univ.biUnion I, fun x y e ↦ funext fun α ↦ hI α fun i hi ↦
    e i (mem_biUnion.2 ⟨α, mem_univ α, hi⟩)⟩

open Set in
theorem Loc.finite_range_of_finite_dependence {Z : DigitSampleSpace → Γ} (h : Loc Z) : (range Z).Finite :=
  let ⟨I, hI⟩ := h
  (finite_range fun x : DigitProbabilityLemmas.FiniteDigitAssignments I ↦ Z (extendFromDenseImage I x)).subset
    (range_subset_iff.2 fun ω ↦ ⟨restrictDigitCoordinates I ω, DigitProbabilityLemmas.apply_fill_restrict_of_depends_on hI ω⟩)

theorem ker_rename_digits (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : Setoid.ker (renameDigits g Z) = ConstraintTerm.move g.1 (Setoid.ker Z) := rfl

theorem ker_restrict_digit_coordinates (I : Finset RichIndex) : Setoid.ker (restrictDigitCoordinates I) = coordPartition I := rfl

open Setoid in
theorem rename_digits_eq_iff_mem_stabilizer {g : DigitRenamingGroup} {Z : DigitSampleSpace → Γ} : renameDigits g Z = Z ↔ g ∈ partitionStabilizer (ker Z) :=
  ⟨fun h ω ↦ ker_def.2 <| Eq.symm <| by simpa [renameDigits] using congrFun h (g.1 ω),
    fun h ↦ funext fun ω ↦ by simpa [renameDigits] using (ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.renameDigits {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) : Loc (renameDigits g Z) :=
  (DigitProbabilityLemmas.tight_of_eventual_support_bound h g).imp fun _ h ↦ DigitProbabilityLemmas.depends_on_rename_of_renaming h.2 h.1

open DigitProbabilityLemmas in
theorem event_prob_eq_finite_coordinate_prob {A : DigitSampleSpace → Prop} {I : Finset RichIndex} (h : DependsOn A (I : Set RichIndex)) :
    uniformEventProb A = cylProb I A := by
  classical rw [uniformEventProb, cylProb, SharedLabelAssignment.uniformEventProb, show {ω | A ω} = restrictDigitCoordinates I ⁻¹' ↑({x | A (extendFromDenseImage I x)} : Finset _)
    by ext ω; simp [apply_fill_restrict_of_depends_on h ω],
    ← map_measureReal_apply (measurable_restrict_digit_coordinates I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [restrict_digits_uniform_atom, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem digit_event_prob_rename (g : DigitRenamingGroup) {A : DigitSampleSpace → Prop} (h : Loc A) : uniformEventProb (renameDigits g A) = uniformEventProb A := by
  open DigitProbabilityLemmas in
  obtain ⟨I, hAI, hg⟩ := tight_of_eventual_support_bound h g
  let e : FiniteDigitAssignments I → FiniteDigitAssignments I := fun x ↦ renameDigits g (restrictDigitCoordinates I) (extendFromDenseImage I x)
  have he : Function.Surjective e := fun y ↦ ⟨restrictDigitCoordinates I ((g : Equiv.Perm DigitSampleSpace) (extendFromDenseImage I y)), by
    change renameDigits g (restrictDigitCoordinates I) (extendFromDenseImage I (restrictDigitCoordinates I _)) = y
    rw [apply_fill_restrict_of_depends_on (depends_on_rename_of_renaming hg (depends_on_restrict_digit_coordinates I))]; simp [renameDigits, restrict_digits_fill_eq]⟩
  rw [event_prob_eq_finite_coordinate_prob (depends_on_rename_of_renaming hg hAI), event_prob_eq_finite_coordinate_prob hAI, cylProb, cylProb, ← finite_uniform_prob_equiv
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y ↦ A (extendFromDenseImage I y)]
  exact congrArg _ (funext fun x ↦ (apply_fill_restrict_of_depends_on hAI _).symm)

namespace DigitProbabilityLemmas

theorem measurable_set_of_local_event {A} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_restrict_digit_coordinates I (Set.toFinite {x | A (extendFromDenseImage I x)}).measurableSet
  exact Set.ext fun ω ↦ by simp [apply_fill_restrict_of_depends_on hI ω]

theorem uniform_event_prob_pos_of_mem {A : DigitSampleSpace → Prop} (h : Loc A) {ω : DigitSampleSpace} (hω : A ω) : 0 < uniformEventProb A := by
  obtain ⟨I, hI⟩ := h
  rw [event_prob_eq_finite_coordinate_prob hI, cylProb, SharedLabelAssignment.uniformEventProb]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨restrictDigitCoordinates I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨restrictDigitCoordinates I ω, by simp [apply_fill_restrict_of_depends_on hI ω, hω]⟩

theorem sum_joint_atom_prob_eq_event {Z : DigitSampleSpace → Γ} {A : DigitSampleSpace → Prop} (integerNodeProjectiveConv : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, uniformEventProb (fun ω ↦ Z ω = c ∧ A ω) = uniformEventProb A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω ↦ by simpa using hs ω
  simp only [uniformEventProb]
  rw [hU, measureReal_biUnion_finset _ fun c _ ↦
    measurable_set_of_local_event (A := fun ω ↦ Z ω = c ∧ A ω) ((integerNodeProjectiveConv.commonRefinement hA).comp fun p ↦ p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd ↦ Set.disjoint_left.mpr fun ω h h' ↦ hcd (h.1.symm.trans h'.1)

open Classical Finset in
theorem uniform_event_prob_comp_equiv {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    uniformEventProb (fun ω ↦ P (Z ω)) = ∑ c ∈ s.filter P, uniformEventProb fun ω ↦ Z ω = c := by
  rw [← sum_joint_atom_prob_eq_event integerNodeProjectiveConv (A := fun ω ↦ P (Z ω)) (integerNodeProjectiveConv.comp P) (s := s.filter P)
    fun ω h ↦ mem_filter.mpr ⟨hs ω, h⟩]
  refine sum_congr rfl fun c hc ↦ fin_prob_congr fun ω ↦ ?_
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ (mem_filter.mp hc).2⟩⟩

theorem exists_finset_cover_of_local {Z} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range_of_finite_dependence.toFinset, fun ω ↦ by simp⟩

theorem sum_fiber_dens_eq_one {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, uniformEventProb (fun ω ↦ Z ω = c) = 1 := by
  simpa [digit_prob_eq_one_of_forall] using
    sum_joint_atom_prob_eq_event integerNodeProjectiveConv (A := fun _ ↦ True) (integerNodeProjectiveConv.comp fun _ ↦ True) fun ω _ ↦ hs ω

theorem event_prob_of_locally_uniform [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) P :
    uniformEventProb (fun ω ↦ P (E ω)) = SharedLabelAssignment.uniformEventProb P := by
  rw [uniform_event_prob_comp_equiv h.1 P fun _ ↦ Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, SharedLabelAssignment.uniformEventProb, mul_one_div]

open ProbabilityTheory Set in
theorem prob_inter_eq_mul_of_disjoint_support {A A' : DigitSampleSpace → Prop} {I I' : Finset RichIndex}
    (h : DependsOn A (I : Set RichIndex)) (h' : DependsOn A' (I' : Set RichIndex)) (hd : Disjoint I I') :
    uniformEventProb (fun ω ↦ A ω ∧ A' ω) = uniformEventProb A * uniformEventProb A' := by
  have hind : IndepFun (restrictDigitCoordinates I) (restrictDigitCoordinates I') digitProductMeasure := by
    have : iIndepFun (fun n (ω : DigitSampleSpace) ↦ id (ω n)) digitProductMeasure := by
      unfold digitProductMeasure; exact iIndepFun_infinitePi fun _ ↦ measurable_id
    exact this.indepFun_finset I I' hd fun n ↦ measurable_pi_apply n
  have hpre {B : DigitSampleSpace → Prop} {J : Finset RichIndex} (hB : DependsOn B (J : Set RichIndex)) :
      {ω | B ω} = restrictDigitCoordinates J ⁻¹' {x | B (extendFromDenseImage J x)} := by
    ext ω; simp [apply_fill_restrict_of_depends_on hB ω]
  simp only [uniformEventProb, Measure.real, ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (toFinite _).measurableSet
    (toFinite _).measurableSet, ENNReal.toReal_mul]

end DigitProbabilityLemmas

end Shukta.DigitFiltrations
end
end
@[expose] public section

open MeasureTheory

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

open DigitProbabilityLemmas in
theorem locally_uniform_restrict_digits (I : Finset RichIndex) : IsLocallyUniform (restrictDigitCoordinates I) := ⟨local_restrict_digit_coordinates I, fun c ↦ by
  rw [← restrict_digits_uniform_atom I c, map_measureReal_apply
    (measurable_restrict_digit_coordinates I) (measurableSet_singleton c)]; rfl⟩

theorem IsLocallyUniform.renameDigits [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (g : DigitRenamingGroup) : IsLocallyUniform (renameDigits g E) :=
  ⟨Loc.renameDigits h.1 g, fun c ↦ h.2 c ▸ digit_event_prob_rename g (Loc.comp h.1 (· = c))⟩

open Fintype in
theorem IsLocallyUniform.comp [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) {f : Γ → Δ} (hf : HasEqualFiberSizes f) :
    IsLocallyUniform (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c ↦ ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * card Δ = card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary DigitSampleSpace)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, DigitProbabilityLemmas.uniform_event_prob_comp_equiv h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, card_subtype] at hc ⊢
  field_simp; linarith

theorem equal_fiber_sizes_of_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : HasEqualFiberSizes e := fun c ↦ by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

open Finset in
theorem equal_fiber_sizes_of_surjective_add_hom [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : HasEqualFiberSizes f := fun c ↦ by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_univ (α := Γ),
    card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    sum_congr rfl fun d _ ↦ AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace DigitProbabilityLemmas

theorem locally_uniform_comp_equiv [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (e : Γ ≃ Δ) :
    IsLocallyUniform fun ω ↦ e (E ω) := IsLocallyUniform.comp h (equal_fiber_sizes_of_equiv e)

open Finset in
theorem event_prob_mul_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    uniformEventProb (fun ω ↦ P (Z ω) ∧ Q (Z' ω)) = uniformEventProb (fun ω ↦ P (Z ω)) * uniformEventProb fun ω ↦ Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (exists_finset_cover_of_local h.1) (exists_finset_cover_of_local h.2.1)
  change (uniformEventProb fun ω ↦ P (commonRefinement Z Z' ω).1 ∧ Q (commonRefinement Z Z' ω).2) = _
  rw [uniform_event_prob_comp_equiv (Loc.commonRefinement h.1 h.2.1) (fun x ↦ P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω ↦ mem_product.2 ⟨hs ω, ht ω⟩), uniform_event_prob_comp_equiv h.1 P hs, uniform_event_prob_comp_equiv h.2.1 Q ht,
    sum_mul_sum, ← sum_product']
  refine sum_congr (by ext; simp [and_and_and_comm]) fun x _ ↦ ?_
  rw [← h.2.2]; exact fin_prob_congr fun ω ↦ Prod.ext_iff

theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ h ↦ h

theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  fun _ _ h ↦ congrArg Prod.fst h

theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  fun _ _ h ↦ congrArg Prod.snd h

theorem locally_uniform_fst_of_pair [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform E := IsLocallyUniform.comp h (f := Prod.fst) fun c ↦ by
  rw [Nat.card_congr (⟨fun a ↦ a.1.2, fun d ↦ ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ ↦ rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem locally_uniform_snd_of_pair [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform E' := locally_uniform_fst_of_pair (E' := E) (locally_uniform_comp_equiv h (Equiv.prodComm Γ Δ))

end DigitProbabilityLemmas

open Fintype DigitProbabilityLemmas in
/-- The paired variable is uniform exactly when its two components are uniform and independent. -/
theorem locally_uniform_pair_iff [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} :
    IsLocallyUniform (commonRefinement E E') ↔ IsLocallyUniform E ∧ IsLocallyUniform E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / card (Γ × Δ) = 1 / card Γ * (1 / card Δ) := by
    rw [card_prod, Nat.cast_mul, one_div_mul_one_div]
  have hJointAtomProb (c : Γ) (z : Δ) : (uniformEventProb fun ω ↦ commonRefinement E E' ω = (c, z)) =
      uniformEventProb fun ω ↦ E ω = c ∧ E' ω = z := fin_prob_congr fun _ ↦ Prod.ext_iff
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, _, _, hind⟩ ↦ ⟨Loc.commonRefinement h₁.1 h₂.1, fun a ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (locally_uniform_fst_of_pair h) (locally_uniform_snd_of_pair h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z ↦ by rw [← hJointAtomProb, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [hJointAtomProb, hind a.1 a.2, h₁.2, h₂.2, hcard]

open Finset DigitProbabilityLemmas in
/-- A finite tuple is uniform exactly when each component is uniform and the family is independent. -/
theorem locally_uniform_pi_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, DigitSampleSpace → Γ α} : IsLocallyUniform (fun ω α ↦ E α ω) ↔ (∀ α, IsLocallyUniform (E α)) ∧ IsIndependentDigitFamily E := by
  have hJointAtomProb (c : (α : σ) → Γ α) : (uniformEventProb fun ω ↦ (fun α ↦ E α ω) = c) =
      uniformEventProb fun ω ↦ ∀ α, E α ω = c α := fin_prob_congr fun _ ↦ funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, prod_div_distrib, prod_const_one]
  refine ⟨fun h ↦ ?_, fun ⟨hE, _, hind⟩ ↦ ⟨Loc.indexedSubspaceProduct fun α ↦ (hE α).1, fun c ↦ ?_⟩⟩
  · have hE := fun α ↦
      locally_uniform_fst_of_pair (E' := fun ω (j : {j // j ≠ α}) ↦ E j ω)
        (locally_uniform_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α ↦ (hE α).1, fun c ↦ ?_⟩
    rw [← hJointAtomProb, h.2 c, hcard]
    exact prod_congr rfl fun α _ ↦ ((hE α).2 (c α)).symm
  · rw [hJointAtomProb, hind c, hcard]
    exact prod_congr rfl fun α _ ↦ (hE α).2 (c α)

theorem Indep.symm {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c ↦ by rw [DigitProbabilityLemmas.fin_prob_congr fun _ ↦ and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.renameDigits {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (g : DigitRenamingGroup) :
    Indep (renameDigits g Z) (renameDigits g Z') :=
  ⟨Loc.renameDigits h.1 g, Loc.renameDigits h.2.1 g, fun c z ↦ (digit_event_prob_rename g (Loc.comp (Loc.commonRefinement h.1 h.2.1) fun a ↦
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (digit_event_prob_rename g (Loc.comp h.1 (· = c))).symm (digit_event_prob_rename g (Loc.comp h.2.1 (· = z))).symm))⟩

open DigitProbabilityLemmas in
theorem Indep.mono {Γ' Δ' : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Γ'} {Y' : DigitSampleSpace → Δ'}
    (h : Indep Z Z') (hY : IsDeterminedBy Y Z) (hY' : IsDeterminedBy Y' Z') : Indep Y Y' := by
  refine ⟨Loc.local_of_determined_by h.1 hY, Loc.local_of_determined_by h.2.1 hY', fun c z ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_event_pred_of_determined (A := (Y · = c)) fun ω ω' hω ↦
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := exists_event_pred_of_determined (A := (Y' · = z)) fun ω ω' hω ↦
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← event_prob_mul_of_indep h P Q]
  exact fin_prob_congr fun ω ↦ by rw [congrFun hP ω, congrFun hQ ω]

open DigitProbabilityLemmas in
theorem indep_of_disjoint_coordinate_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {I I' : Finset RichIndex}
    (h : DependsOn Z (I : Set RichIndex)) (h' : DependsOn Z' (I' : Set RichIndex)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z ↦ prob_inter_eq_mul_of_disjoint_support
    (depends_on_of_determined_by h (determined_by_of_comp Z (· = c)))
    (depends_on_of_determined_by h' (determined_by_of_comp Z' (· = z))) hd⟩

open DigitProbabilityLemmas in
theorem Indep.box_assoc_on_compatible_points {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z₃ : DigitSampleSpace → Θ} (h : Indep Z₁ (commonRefinement Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (commonRefinement Z₁ Z₂) Z₃ ∧ Indep Z₂ (commonRefinement Z₁ Z₃) := by
  have e₁ := fun a b c ↦ h.2.2 a (b, c)
  have e₂ := (Indep.mono h (determined_by_refl Z₁) (determined_by_pair_left Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (determined_by_refl Z₁) (determined_by_pair_right Z₂ Z₃)).2.2
  simp only [commonRefinement, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.commonRefinement h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c ↦ ?_⟩,
    ⟨h'.1, Loc.commonRefinement h.1 h'.2.1, fun b ⟨a, c⟩ ↦ ?_⟩⟩ <;>
    simp only [commonRefinement, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact fin_prob_congr fun _ ↦ and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact fin_prob_congr fun _ ↦ and_left_comm

open DigitProbabilityLemmas in
theorem Indep.shearTransform [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : IsLocallyUniform (fun ω ↦ e (Z ω) (E ω)) ∧ Indep (fun ω ↦ e (Z ω) (E ω)) Z := by
  have hF := Loc.comp (Loc.commonRefinement hE.1 h.2.1) fun p ↦ e p.2 p.1
  have meet : ∀ c z, (uniformEventProb fun ω ↦ e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * uniformEventProb fun ω ↦ Z ω = z := fun c z ↦ by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact fin_prob_congr fun ω ↦ and_congr_left fun hz ↦ by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local h.2.1
  have unitIntervalMeasure : ∀ c, (uniformEventProb fun ω ↦ e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c ↦ by
    rw [← sum_joint_atom_prob_eq_event (A := fun ω ↦ e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ ↦ hs ω, Finset.sum_congr rfl fun z _ ↦ (fin_prob_congr fun _ ↦
        and_comm).trans (meet c z), ← Finset.mul_sum, sum_fiber_dens_eq_one h.2.1 hs, mul_one]
  exact ⟨⟨hF, unitIntervalMeasure⟩, hF, h.2.1, fun c z ↦ by rw [meet c z, unitIntervalMeasure]⟩

namespace DigitProbabilityLemmas

/-- For local events on pairwise disjoint coordinate sets, the probability of their finite conjunction is the product of their probabilities. -/
private theorem prob_forall_eq_prod_of_disjoint {σ : Type} {A : σ → DigitSampleSpace → Prop} {I : σ → Finset RichIndex}
    (h : ∀ α, DependsOn (A α) (I α : Set RichIndex)) (hd : Pairwise fun α β ↦ Disjoint (I α) (I β))
    (s : Finset σ) : uniformEventProb (fun ω ↦ ∀ α ∈ s, A α ω) = ∏ α ∈ s, uniformEventProb (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using digit_prob_eq_one_of_forall (A := fun _ ↦ True) fun _ ↦ trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω ↦ ∀ α ∈ s, A α ω) ((s.biUnion I : Finset RichIndex) : Set RichIndex) :=
      fun x y hxy ↦ propext (forall₂_congr fun α hα ↦ Iff.of_eq ((h α) fun i hi ↦
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← prob_inter_eq_mul_of_disjoint_support (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb ↦ hd fun e ↦ ha (e ▸ hb))]
    exact fin_prob_congr fun ω ↦ by simp

theorem independent_family_of_disjoint_support {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α}
    {I : σ → Finset RichIndex} (h : ∀ α, DependsOn (Z α) (I α : Set RichIndex))
    (hd : Pairwise fun α β ↦ Disjoint (I α) (I β)) : IsIndependentDigitFamily Z :=
  ⟨fun α ↦ ⟨I α, h α⟩, fun c ↦ (fin_prob_congr fun _ ↦ by simp).trans (prob_forall_eq_prod_of_disjoint
    (A := fun α ω ↦ Z α ω = c α) (fun α ↦ depends_on_of_determined_by (h α) (determined_by_of_comp (Z α) (· = c α)))
    hd _)⟩

theorem same_law_rename_digits {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) : HasSameLaw (renameDigits g Z) Z :=
  fun c ↦ digit_event_prob_rename g (Loc.comp h (· = c))

theorem same_law_of_locally_uniform [Fintype Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (h' : IsLocallyUniform E') :
    HasSameLaw E E' := fun c ↦ (h.2 c).trans (h'.2 c).symm

theorem same_law_pair_of_indep {Z Y : DigitSampleSpace → Γ} {Z' Y' : DigitSampleSpace → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : HasSameLaw Z Y) (l' : HasSameLaw Z' Y') : HasSameLaw (commonRefinement Z Z') (commonRefinement Y Y') := fun ⟨a, b⟩ ↦ by
  simp only [commonRefinement, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end DigitProbabilityLemmas

end Shukta.DigitFiltrations
open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

namespace DigitProbabilityLemmas

theorem prob_comp_eq_finite_uniform_prob {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex))
    (P : Γ → Prop) : uniformEventProb (fun ω ↦ P (Z ω)) = SharedLabelAssignment.uniformEventProb fun x : FiniteDigitAssignments I ↦ P (Z (extendFromDenseImage I x)) :=
  event_prob_eq_finite_coordinate_prob fun _ _ hxy ↦ by simp only [h hxy]

theorem entropy_eq_finite_coordinate_entropy {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) :
    H Z = SharedLabelAssignment.H fun x : FiniteDigitAssignments I ↦ Z (extendFromDenseImage I x) := by
  classical
  unfold H SharedLabelAssignment.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (prob_comp_eq_finite_uniform_prob h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [SharedLabelAssignment.uniformEventProb])

theorem depends_on_pair_same_set {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {S : Set RichIndex} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (commonRefinement Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end DigitProbabilityLemmas

open DigitProbabilityLemmas

theorem entropy_eq_kernel_partition_entropy {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) :
    H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [entropy_eq_finite_coordinate_entropy h, partitionEntropy_eq_quotient_entropy]
  exact SharedLabelAssignment.entropy_eq_of_same_fibers fun _ _ ↦ Quotient.eq

theorem entropy_pair_decomposition (Z : DigitSampleSpace → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (uniform_event_prob_nonneg _) (finite_entropy_formula _)

theorem IsLocallyUniform.H [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [entropy_eq_finite_coordinate_entropy hI]
  exact SharedLabelAssignment.entropy_eq_log_card_of_uniform fun a ↦ (prob_comp_eq_finite_uniform_prob hI (· = a)).symm.trans (hu a)

theorem entropy_le_of_fiber_imp {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_coordinate_entropy hI, entropy_eq_finite_coordinate_entropy fun x y hxy ↦ h' x y (hI hxy)]
  exact SharedLabelAssignment.entropy_le_of_fiber_refinement fun _ _ hxy ↦ h' _ _ hxy

private theorem exists_joint_entropy_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset RichIndex, DependsOn Z (K : Set RichIndex) ∧ DependsOn Z' (K : Set RichIndex) :=
  let ⟨I, hI⟩ := integerNodeProjectiveConv; let ⟨J, shift_scale_tendsto_atTop⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), shift_scale_tendsto_atTop.mono (by simp)⟩

theorem entropy_pair_le_add {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    H (commonRefinement Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h h'
  rw [entropy_eq_finite_coordinate_entropy (depends_on_pair_same_set hK hK'), entropy_eq_finite_coordinate_entropy hK, entropy_eq_finite_coordinate_entropy hK']
  exact SharedLabelAssignment.entropy_pair_le_add _ _

theorem Indep.H {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') : H (commonRefinement Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h.1 h.2.1
  have hP := depends_on_pair_same_set hK hK'
  rw [entropy_eq_finite_coordinate_entropy hP, entropy_eq_finite_coordinate_entropy hK, entropy_eq_finite_coordinate_entropy hK']
  refine SharedLabelAssignment.entropy_pair_eq_add_of_independent fun a b ↦ ?_
  rw [← prob_comp_eq_finite_uniform_prob hK (· = a), ← prob_comp_eq_finite_uniform_prob hK' (· = b), ← h.2.2 a b]
  exact (prob_comp_eq_finite_uniform_prob hP fun p ↦ p.1 = a ∧ p.2 = b).symm

open Set Real Finset SharedLabelAssignment in
/-- Bounds conditional entropy by the binary entropy of disagreement and the disagreement probability times the logarithm of the range bound. -/
theorem joint_sub_entropy_le_error_bound {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N}
    (hN : (range Z).ncard ≤ N) : H (commonRefinement Z Z') - H Z' ≤
      binEntropy (uniformEventProb fun ω ↦ Z ω ≠ Z' ω) + (uniformEventProb fun ω ↦ Z ω ≠ Z' ω) * log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h h'
  set s : Finset Γ := univ.image fun x ↦ Z (extendFromDenseImage K x)
  have hR :=
    (range_subset_iff.2 fun x ↦ mem_range_self _).antisymm
      (range_subset_iff.2 fun ω ↦ ⟨restrictDigitCoordinates K ω, apply_fill_restrict_of_depends_on hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← ncard_coe_finset, coe_image, coe_univ, image_univ, hR]
  have log_node_abs_le_sq : log s.card ≤ log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, log_natCast_nonneg]
    · exact log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := cond_entropy_le_fano_of_range_subset (fun x ↦ Z (extendFromDenseImage K x)) (fun x ↦ Z' (extendFromDenseImage K x)) id s
    fun x ↦ mem_image_of_mem _ (mem_univ x)
  have hP := depends_on_pair_same_set hK hK'
  simp only [conditionalEntropy, id] at hF
  rw [entropy_eq_finite_coordinate_entropy hP, entropy_eq_finite_coordinate_entropy hK', prob_comp_eq_finite_uniform_prob hP fun p ↦ p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq
    (uniform_event_prob_nonneg fun x ↦ Z (extendFromDenseImage K x) ≠ Z' (extendFromDenseImage K x))]

/-- Bounds the entropy by the binary error entropy and the probability of missing a fixed value times the logarithmic target size. -/
theorem entropy_le_of_prob_ne_constant [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (uniformEventProb fun ω ↦ Z ω ≠ c₀) +
      (uniformEventProb fun ω ↦ Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := SharedLabelAssignment.fanoBound (fun x ↦ Z (extendFromDenseImage K x)) (fun _ ↦ ()) fun _ ↦ c₀
  have h0 := SharedLabelAssignment.entropy_le_log_fintype_card fun _ : FiniteDigitAssignments K ↦ ()
  simp [SharedLabelAssignment.conditionalEntropy] at hF h0
  rw [entropy_eq_finite_coordinate_entropy hK, prob_comp_eq_finite_uniform_prob hK fun c ↦ c ≠ c₀]
  linarith [SharedLabelAssignment.entropy_le_of_fiber_refinement (Y := fun x ↦ Z (extendFromDenseImage K x)) (Z := fun x ↦ (Z (extendFromDenseImage K x), ()))
    fun _ _ ↦ congrArg Prod.fst]

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex))
    (h' : DependsOn Z' (I : Set RichIndex))
    (hl : HasSameLaw Z Z') : ∃ g : DigitRenamingGroup, Renaming g.1 I ∧ renameDigits g Z = Z' := by
  classical
  obtain ⟨g, hg, hRenamedVariableEq⟩ :=
    exists_renaming_of_fiber_card_eq I Z Z' (depends_on_iff_kernel_support.1 h) (depends_on_iff_kernel_support.1 h') fun c ↦ by
    have h := (DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob h (· = c)).symm.trans
      ((hl c).trans (DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob h' (· = c)))
    rw [SharedLabelAssignment.uniformEventProb, SharedLabelAssignment.uniformEventProb, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω ↦ (hRenamedVariableEq _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : HasSameLaw Z Z') :
    ∃ g : DigitRenamingGroup, renameDigits g Z = Z' :=
  (DigitProbabilityLemmas.exists_common_finite_support h h').elim fun _ ⟨hI, hI'⟩ ↦
    (conj hI hI' hl).imp fun _ ↦ And.right

namespace DigitProbabilityLemmas

/-- Local pairs with the same joint law admit a common renaming taking each component to its counterpart. -/
theorem exists_rename_pair_of_same_law {Z Y : DigitSampleSpace → Γ} {Z' Y' : DigitSampleSpace → Δ} (h : Loc (commonRefinement Z Z')) (h' : Loc (commonRefinement Y Y'))
    (hl : HasSameLaw (commonRefinement Z Z') (commonRefinement Y Y')) : ∃ g : DigitRenamingGroup, renameDigits g Z = Y ∧ renameDigits g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg ↦ ⟨funext fun ω ↦ congrArg Prod.fst (congrFun hg ω),
    funext fun ω ↦ congrArg Prod.snd (congrFun hg ω)⟩


end DigitProbabilityLemmas


open DigitProbabilityLemmas in
/-- An independent uniform variable can be permuted by a bijection chosen by a second variable using a renaming that fixes the second variable. -/
theorem exists_rename_by_dependent_equiv [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : DigitRenamingGroup, renameDigits g E = (fun ω ↦ e (Z ω) (E ω)) ∧ renameDigits g Z = Z :=
  let ⟨hPointwiseCompatibility, hTransformedIndependent⟩ := Indep.shearTransform hE h e
  exists_rename_pair_of_same_law (Loc.commonRefinement h.1 h.2.1) (Loc.commonRefinement hTransformedIndependent.1 hTransformedIndependent.2.1)
    (same_law_pair_of_indep h hTransformedIndependent (same_law_of_locally_uniform hE hPointwiseCompatibility) fun _ ↦ rfl)

theorem Renaming.rename_eq_of_disjoint_support {g : DigitRenamingGroup} {I J : Finset RichIndex} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z (J : Set RichIndex)) : renameDigits g Z = Z :=
  funext fun ω ↦ integerNodeProjectiveConv fun n hn ↦
    congrFun (h.renaming_inv.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace DigitProbabilityLemmas

theorem digit_coordinate_permutation_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : DigitSampleSpace) n :
    (digitCoordinatePermutation τ).symm ω n = ω (permuteDigitIndex τ n) := rfl

open Equiv in
theorem coordinate_permutation_symm_eq_self {τ : ℕ → Perm ℕ} (inv : ∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n) :
    (digitCoordinatePermutation τ).symm = digitCoordinatePermutation τ := by
  refine ext fun ω ↦ funext fun n ↦ ?_
  rw [digit_coordinate_permutation_symm_apply]
  exact congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m)))
    ((symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : RichIndex))).symm).symm

theorem renaming_of_coordinate_involution {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n)
    {S : Finset RichIndex} (fix : ∀ n ∉ S, permuteDigitIndex τ n = n) : Renaming (digitCoordinatePermutation τ) S := by
  rw [← coordinate_permutation_symm_eq_self inv]
  refine ⟨fun ω ↦ ?_, fun ω ω' h ↦ ?_⟩
  · unfold complCoordPartition
    rw [Setoid.ker_def]
    funext n
    rw [digit_coordinate_permutation_symm_apply]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold coordPartition at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem := by_contra fun hm ↦ hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [digit_coordinate_permutation_symm_apply, digit_coordinate_permutation_symm_apply]
    exact congrFun h ⟨_, hmem⟩

end DigitProbabilityLemmas

private theorem profileQuantile_bounded_on_Ioc (I : Finset RichIndex) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : RichIndex ↦ n.2) + 1, Nat.succ_pos _,
    fun _ hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := fun n : RichIndex ↦ n.2) hn)⟩

/-- Swaps selected copy indices with their shifted copies within each alphabet and fixes all other indices. -/
private noncomputable def swapCopyIndex (I : Finset RichIndex) d k m :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

open Finset in
private theorem exists_shifted_digit_block_swap (I : Finset RichIndex) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : DigitRenamingGroup, IsDigitBlockSwap g I (I.image (fun n : RichIndex ↦ (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (swapCopyIndex I d k) := fun k m ↦ by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h ↦ absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [swapCopyIndex, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [swapCopyIndex, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k ↦ (inv k).toPerm _
  have hτ : ∀ n : RichIndex, permuteDigitIndex τ (permuteDigitIndex τ n) = n := fun n ↦ Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : RichIndex ↦ (n.1, n.2 + d)) → permuteDigitIndex τ n = n :=
    fun n h1 h2 ↦ Prod.ext rfl <| show swapCopyIndex I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ ↦
      h2 (mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [swapCopyIndex, show ((n.1, n.2) : RichIndex) ∉ I from h1, h3, ite_false]
  refine ⟨⟨digitCoordinatePermutation τ, ⟨_, DigitProbabilityLemmas.renaming_of_coordinate_involution hτ fun n hn ↦
    (notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    image_congr fun n hn ↦ Prod.ext rfl ?_, hoff⟩
  show swapCopyIndex I d n.1 n.2 = n.2 + d
  simp only [swapCopyIndex, show ((n.1, n.2) : RichIndex) ∈ I from hn, ite_true]

theorem IsDigitBlockSwap.renaming {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h : IsDigitBlockSwap g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ DigitProbabilityLemmas.renaming_of_coordinate_involution hτ fun n hn ↦
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    DigitProbabilityLemmas.coordinate_permutation_symm_eq_self hτ]

open Finset in
/-- A finite block can be swapped with a copy disjoint from the original block and any prescribed finite set. -/
theorem exists_fresh_digit_block_swap (I J : Finset RichIndex) :
    ∃ (g : DigitRenamingGroup) (I' : Finset RichIndex), Disjoint I' (I ∪ J) ∧ IsDigitBlockSwap g I I' := by
  obtain ⟨N, -, hlt⟩ := profileQuantile_bounded_on_Ioc (I ∪ J)
  obtain ⟨g, hg⟩ := exists_shifted_digit_block_swap I (d := N) fun n hn ↦ hlt n (mem_union_left _ hn)
  refine ⟨g, _, disjoint_left.2 fun n hn hn' ↦ ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

open Finset in
theorem IsDigitBlockSwap.depends_on_swap_union {g : DigitRenamingGroup} {I I' J : Finset RichIndex} (h : IsDigitBlockSwap g I I') (shift_scale_tendsto_atTop : Disjoint J (I ∪ I'))
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z ((J ∪ I : Finset RichIndex) : Set RichIndex)) :
    DependsOn (renameDigits g Z) ((J ∪ I' : Finset RichIndex) : Set RichIndex) := by
  obtain ⟨τ, hg, -, hImageSetIdentity, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine integerNodeProjectiveConv fun n hn ↦ ?_
  rw [DigitProbabilityLemmas.digit_coordinate_permutation_symm_apply, DigitProbabilityLemmas.digit_coordinate_permutation_symm_apply]
  refine hω _ ?_
  rcases mem_union.1 hn with hn | hn
  · rw [(notMem_union.1 (disjoint_left.1 shift_scale_tendsto_atTop hn)).elim (hoff n)]
    exact mem_union_left _ hn
  · exact mem_union_right _ (hImageSetIdentity ▸ mem_image_of_mem _ hn)

private theorem depends_on_digit_block_swap {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h : IsDigitBlockSwap g I I')
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z ↑I) : DependsOn (renameDigits g Z) ↑I' := by
  simpa using IsDigitBlockSwap.depends_on_swap_union h (J := ∅) (by simp) (by simpa using integerNodeProjectiveConv)

theorem DigitProbabilityLemmas.exists_rename_to_disjoint_support {Z : DigitSampleSpace → Γ} (h : Loc Z) J :
    ∃ (g : DigitRenamingGroup) (I' : Finset RichIndex), Disjoint J I' ∧ DependsOn (renameDigits g Z) (I' : Set RichIndex) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_fresh_digit_block_swap I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    depends_on_digit_block_swap hg hI⟩

open Finset in
/-- Realizes independent variables by a common renaming with pairwise disjoint coordinate supports. -/
theorem IsIndependentDigitFamily.exists_disjoint_support_realization {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α}
    (h : IsIndependentDigitFamily Z) : ∃ (g : DigitRenamingGroup) (I : σ → Finset RichIndex), Pairwise (fun α β ↦ Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (renameDigits g (Z α)) (I α : Set RichIndex) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := profileQuantile_bounded_on_Ioc (univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset RichIndex := fun α ↦
    (univ.biUnion K).image fun n : RichIndex ↦ (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α ↦ exists_shifted_digit_block_swap (univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn ↦
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have hRenamedCoordinateSupport := fun α ↦ depends_on_digit_block_swap (hg' α)
    ((hK α).mono (coe_subset.2 (subset_biUnion_of_mem K (mem_univ α))))
  have hdisj : Pairwise fun α β ↦ Disjoint (I α) (I β) := fun α β hSideCondition ↦
    disjoint_left.2 fun x hα hβ ↦ hSideCondition (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hα
      obtain ⟨m, hm, he⟩ := mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := DigitProbabilityLemmas.independent_family_of_disjoint_support hRenamedCoordinateSupport hdisj
  have hJointLawPreserved : HasSameLaw (fun ω α ↦ Z α ω) (fun ω α ↦ renameDigits (g' α) (Z α) ω) := fun c ↦ by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α ↦ DigitProbabilityLemmas.same_law_rename_digits (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.indexedSubspaceProduct h.1) (Loc.indexedSubspaceProduct hindep.1) hJointLawPreserved
  exact ⟨g, I, hdisj, fun α ↦
    (funext fun ω ↦ congrFun (congrFun hg ω) α : renameDigits g (Z α) = renameDigits (g' α) (Z α)) ▸ hRenamedCoordinateSupport α⟩

end Shukta.DigitFiltrations
end
end
end
