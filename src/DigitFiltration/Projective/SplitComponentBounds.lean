module

public import DigitFiltration.Projective.PlaneNormLimits
public import DigitFiltration.Profiles.RoundingEnergy
public import DigitFiltration.Profiles.ExactEnergySplitting
public import DigitFiltration.Projective.StarNormBounds

/-! Introduces projective model extensions and bounds energy second differences and pairings with the split component. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section
variable [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
structure ProjectiveFiltrationModel (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : EquivariantRankArrow K (finitaryDigitAutomorphisms p)
  X : ProjectiveDigitRealization S.src.a
  X' : ProjectiveDigitRealization S.tgt.a
  modelTransfer : S.d.RelatesRealizations X X'
  B : ProfileRepresentation X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.preserves_extremality {S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext S T) {X : ProjectiveDigitRealization S.src.a}
    {X'} (h : S.d.RelatesRealizations X X') : T.d.RelatesRealizations (X.mapAlongEmbedding E.i) (X'.mapAlongEmbedding E.i') :=
  ⟨(congrArg E.i'.actOnFiltration2 h.1).trans (E.comm _).symm, (congrArg E.i'.actOnFiltration2 h.2).trans (E.comm _).symm⟩

namespace ProjectiveFiltrationModel
open ConfigurationSpectrum
variable (σ : ProjectiveFiltrationModel K p)
@[reducible] def push {T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext σ.S T) : ProjectiveFiltrationModel K p :=
  ⟨T, σ.X.mapAlongEmbedding E.i, σ.X'.mapAlongEmbedding E.i', E.preserves_extremality σ.modelTransfer, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual_isDominated : ProjectiveFiltrationModel K p :=
  ⟨σ.S.transportData (matrixDefectLogSum p), σ.X.dual_isDominated, σ.X'.dual_isDominated, σ.modelTransfer.dual_isDominated, σ.B.dual_isDominated σ.S.tgt.one⟩
structure HasValuationTableEntry (Y : ProjectiveDigitRealization σ.S.src.a) (γ : BoundedMeasurableProfile (p := p)) : Prop where
  compat : AreCompatibleRealizations σ.X Y
  modelTransfer : σ.S.d.RelatesRealizations Y (σ.B.filtrationEntropyProfile γ)
theorem hasValuationTableEntry_const_smul l : σ.HasValuationTableEntry (l • σ.X) (.const l) where
  compat := compatible_smul_right σ.X.realizations_compatible_self l
  modelTransfer := (σ.modelTransfer.smul l).congr ⟨rfl, rfl⟩
    (configuration_eqv_symm (σ.B.profile_image_const_eqv_smul l))

theorem HasValuationTableEntry.push {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).HasValuationTableEntry (Y.mapAlongEmbedding E.i) γ :=
  ⟨(map_embedding_compatible_iff E.i).2 h.compat, σ.B.profile_map_apply σ.S.tgt.one E.i' γ ▸ E.preserves_extremality h.modelTransfer⟩

theorem HasValuationTableEntry.dual_isDominated {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) : σ.dual_isDominated.HasValuationTableEntry Y.dual_isDominated γ :=
  ⟨h.compat.dual_isDominated, σ.B.dual_profile_apply σ.S.tgt.one γ ▸ h.modelTransfer.dual_isDominated⟩

theorem energy_sq_eq_weight_integral {Y γ} (h : σ.HasValuationTableEntry Y γ) (Φ : ApproximateProjectiveFiltration Y 0)
    (hK : integratedDegreeDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.profileRoundingEnergy σ.B.m :=
  ProfilePairingBounds.energy_sq_eq_weight_integral Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer σ.B hK h.modelTransfer

theorem exact_split_of_norm_sq_eq {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) :
    let γ : BoundedMeasurableProfile (p := p) := .const l
    radialNorm Φ.adjustedBasisAverage ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.actOnFiltration2 Φ.H₀ = σ.S.d.actOnFiltration2 Φ.b ⊞₂ (σ.B.filtrationEntropyProfile γ.roundProfileUp).f 1 ∧
      conePairing (σ.S.d.actOnFiltration2 Φ.H₀) (σ.S.d.actOnFiltration2 Φ.b) = conePairing Φ.H₀ Φ.b ∧
      σ.S.d.actOnFiltration2 Φ.sig = σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ σ.B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis i (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ∧
        conePairing (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ((σ.B.filtrationEntropyProfile δ).f i) = 0 := by
  have hK : Φ.IsParallelCompatible σ.X 0 := by
    intro i hi
    refine nonpos_of_mul_nonpos_right ?_ (NNReal.coe_pos.2 hl.1)
    simpa only [integratedDegreeDefect, smul_realization_vector_apply, smul_realization_covector_apply,
      cone_pairing_smul_right, ← mul_add, ← mul_neg] using Φ.pairCompatibility i hi
  have table := (σ.hasValuationTableEntry_const_smul l).modelTransfer
  obtain ⟨normLe, normEq⟩ := ProfilePairingBounds.const_shifted_entry_norm_sq_bounds Φ σ.S.src.one σ.S.tgt.one
    σ.modelTransfer σ.B (hK 2 le_rfl) hl table
  exact ProjectiveFiltrationSplitting.exact_split_of_norm_sq_eq Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer hK table normLe normEq

end ProjectiveFiltrationModel
end

namespace ProjectiveFiltrationSplitting
open EquivariantFiltrationGeometry

variable [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Y G W Y₁ Y₂ : ProjectiveDigitRealization a} {Φ : ApproximateProjectiveFiltration Y 0}
theorem exists_approx_filt_eq_sig_of_eq {ε} (h : Y₁ = Y₂) (Φ : ApproximateProjectiveFiltration Y₁ ε) :
    ∃ Ψ : ApproximateProjectiveFiltration Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.adjustedBasisAverage = Φ.adjustedBasisAverage :=
  h ▸ ⟨Φ, rfl, rfl⟩
open ValuedFiltration in
theorem orth_pair_H0_of_aligned_steps {n n' : M.F} (h : IsOppositeFiltration n n') (hn : Y.IsParallelToDigitBasis 0 n) (hn' : Y.IsParallelToDigitBasis 0 n')
    (hs : ∀ s, IsSplitAlongFiltration n n' (Y.F (projectiveDigitVector s))) (h₁ : Φ.HasApproximatePairingLowerBound 0 n) (h₂ : Φ.HasApproximatePairingLowerBound 0 n') :
    IsSplitAlongFiltration n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ ↦ (h.is_split_along_iff_pairing_sum_zero _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.mem_parallel_set_of_pairing_add_nonneg (by linarith [h₁ hn, h₂ hn'])
theorem orth_level_two_H0_of_compat (hc : AreCompatibleRealizations G Y) (h₁ : Φ.HasApproximatePairingLowerBound 0 (G.f 2)) (h₂ : Φ.HasApproximatePairingLowerBound 0 (G.h 2)) :
    G.IsParallelToDigitBasis 2 Φ.H₀ :=
  orth_pair_H0_of_aligned_steps (is_opposite_basis_filtrations G 2) (compat_orth_f_all_levels hc 0 2) (compat_orth_h_all_levels hc 0 2)
    (fun s ↦ hc.symm.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 2) (by simp) (projective_vector_ne_zero s)
      (.inl (by cases s <;> simp [projectiveDigitVector]))) h₁ h₂
theorem span_pair_compatible_of_two_coords (hc : AreCompatibleRealizations G Y) (h₁ : Φ.HasApproximatePairingLowerBound 0 G.V) (h₂ : Φ.HasApproximatePairingLowerBound 0 G.V') :
    ValuedFiltration.IsSplitAlongFiltration G.V G.V' Φ.H₀ :=
  orth_pair_H0_of_aligned_steps G.plane_filtrations_are_opposite (Y.opposite_pairs.is_split_along_box hc.1 hc.2.2.1)
    (Y.opposite_pairs.is_split_along_box hc.2.1 hc.2.2.2)
    (fun s ↦ (hc.symm.plane_parallel_set_contains_point_data s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem orth_level_one_of_zero_and_V {z} (h₀ : G.IsParallelToDigitBasis 0 z) (hV : ValuedFiltration.IsSplitAlongFiltration G.V G.V' z) :
    G.IsParallelToDigitBasis 1 z := by
  apply (is_opposite_basis_filtrations G 1).mem_parallel_set_of_pairing_add_nonneg
  rw [ProjectivePlaneEnergy.second_basis_eq_first_dual_box_direction,
    ProjectivePlaneEnergy.second_dual_eq_first_box_opp_direction]
  linarith [(G.plane_filtrations_are_opposite.is_split_along_iff_pairing_sum_zero z).1 hV,
    (G.opposite_pairs.is_split_along_iff_pairing_sum_zero z).1 h₀,
    pairing_sum_le_pairing_box z (G.h 0) G.V, pairing_sum_le_pairing_box z (G.f 0) G.V']
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_defect_nonpos_of_orth {i : ℕ} {z} (h : G.IsParallelToDigitBasis i z) :
    integratedDegreeDefect (G.f i) (G.h i) z ≤ 0 :=
  neg_nonpos.2 (((is_opposite_basis_filtrations G i).is_split_along_iff_pairing_sum_zero z).1 h).ge
/-- Bounds the second difference of squared energies by the pairing defect and base norm squared. -/
theorem second_diff_energy_le_defect [IsAlgClosed K] (hM : M.totalValuation = 1) (h₁ : IsRealizationBox Y W Y₁)
    (h₂ : IsRealizationBox W Y₂ Y) (v₁ : Φ.ConstraintTerm 0 Y₁) (v₂ : Φ.ConstraintTerm 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * integratedDegreeDefect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * radialNorm (W.f 0)) ^ 2 := by
  have o := Y.opposite_pairs
  have ow := W.opposite_pairs
  have hc := h₁.1.symm
  have bound {Z w} (e : Z.f 0 = Y.f 0 ⊞₂ w) hw
      (v : Φ.ConstraintTerm 0 Z) := v (e ▸ o.is_split_along_box o.is_split_along_opposite_left hw)
  have plus := bound h₁.2.1 hc.1 v₁
  have minus := bound h₂.box_complement_eq.1 hc.2.1 v₂
  simp only [h₁.2.1, h₂.box_complement_eq.1, cone_box_comm (Y.f 0), o.box_box_opposite_cancel hc.1,
    o.box_box_opposite_cancel hc.2.1, vector_line_norm_sq_eq_star_add hM, radial_norm_sq_box,
    cone_pairing_comm _ (Y.f 0), ow.pairing_opposite_eq_neg h₁.1.1, ow.realization_norm_eq, zero_mul, add_zero] at plus minus
  unfold integratedDegreeDefect
  nlinarith
/-- Deduces c ≤ 0 from a small-parameter bound u ε ≤ -ε c + ε² D with u ε / ε → 0. -/
theorem nonpos_of_sublinear_upper_bound {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε ↦ u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  refine neg_nonneg.mp (le_of_tendsto_of_tendsto (g := fun ε : ℝ≥0 ↦ (ε : ℝ) * D - c) hu ?_ ?_)
  · simpa using (((NNReal.continuous_coe.tendsto 0).mul_const D).sub_const c).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin, h] with ε hε he
    rw [div_le_iff₀ (NNReal.coe_pos.2 hε)]
    nlinarith only [he]

end ProjectiveFiltrationSplitting
namespace LiftedLineExtension
open EquivariantFiltrationGeometry

variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

open ValuedFiltration in
theorem step_orth_F_and_H_of_coord_zero (X : ProjectiveDigitRealization a) {A}
    (hA : ∀ v ψ, coordinateCovector p 2 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) A)
    {v} (statusFlagWeight : v ≠ 0) (h : coordinateCovector p 2 v = 0) :
    conePairing (unitStep A) (X.F v) = 0 ∧ conePairing (unitStep A) (X.H (coordinateDualCovector v)) = 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 statusFlagWeight
  have hj2 : (2 : ℕ) ≠ j := by rintro rfl; exact hj h
  have pairs {u ψ} :=
    X.const_pairings_zero_of_stabilized_pairs (.inr (coordinate_covector_is_finite 2)) hA (v := u) (ψ := ψ)
  exact ⟨(pairs h (coordinate_covector_is_finite j) hj).1,
    (pairs (u := e p j) (by simp [hj2]) (coordinate_dual_is_finite_of_ne_zero statusFlagWeight)
      (by rwa [coordinate_dual_apply_comm, coordinate_dual_basis])).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a₂}
  (Φ : ApproximateProjectiveFiltration X 0)
variable {i : EquivariantRankEmbedding a a₂} (hΦ : Φ.IsDiscriminantCoprimePrime i) {z : M.F} (h₀ : conePairing (i.actOnFiltration2 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordinateCovector p 2 v = 0 → conePairing (i.actOnFiltration2 z) (X.F v) = 0)
include hΦ h₀ hz
theorem nonneg_inner_H_basis_of_orth {n} (hn : n ≠ 1) : 0 ≤ conePairing (i.actOnFiltration2 z) (Φ.H (e p n)) := by
  let s := finitaryBasisSwap p 0 n
  let g := reindexFinitaryAutomorphism p succIndexEmbedding s
  let w := i.actOnFiltration2 (a.actOnFiltration2 g⁻¹ z)
  have pair x : conePairing w x = conePairing (i.actOnFiltration2 z) (a₂.actOnFiltration2 g x) := by
    dsimp only [w]
    rw [i.filtration_map_commutes_with_action, ← inner_group_act_eq a₂ g, ← a₂.filtration_action_mul2,
      mul_inv_cancel, a₂.filtration_action_one2]
  have pos := hΦ.1 _ (X.opposite_pairs.mem_parallel_set_of_pairing_add_nonneg (by
    rw [pair, pair, shifted_action_fixes_first_vector_step, shifted_action_fixes_first_dual_step,
      hz _ (digit_basis_vector_ne_zero 0) (by simp), h₀, add_zero]))
  have shiftOne : g.1 (e p 1) = e p (n + 1) := by
    simpa [s] using reindex_finitary_apply_embed succIndexEmbedding s (e p 0)
  rw [Finset.sum_eq_zero fun t _ ↦ by
    rw [cone_pairing_comm, pair, X.vector_equivariant _ _ (projective_vector_ne_zero t)]
    apply hz _ ((LinearEquiv.map_ne_zero_iff _).2 (projective_vector_ne_zero t))
    dsimp only [g] at shiftOne ⊢
    cases t <;>
      simp [projectiveDigitVector, shiftOne, reindex_finitary_fixes_basis_off_range _ _ zero_not_mem_shift_range,
        show (2 : ℕ) ≠ n + 1 by omega],
    cone_pairing_comm, pair, Φ.covector_equivariant s _ (digit_basis_vector_ne_zero 0)] at pos
  simpa [s] using pos
/-- The inner product of an orthogonal element with the split component of a zero-error filtration is nonnegative. -/
theorem nonneg_inner_split_part_of_orth : 0 ≤ conePairing (i.actOnFiltration2 z) Φ.adjustedBasisAverage := by
  unfold ApproximateProjectiveFiltration.adjustedBasisAverage
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_smul_right, h₀, mul_zero, add_zero, cone_pairing_comm]
  exact Φ.is_convergent_basis_average.le_pairing_sequence_center ((eventually_gt_atTop 1).mono fun n hn ↦
    cone_pairing_comm (i.actOnFiltration2 z) _ ▸ nonneg_inner_H_basis_of_orth Φ hΦ h₀ hz hn.ne')

end LiftedLineExtension
end Shukta.DigitFiltrations
end
end
