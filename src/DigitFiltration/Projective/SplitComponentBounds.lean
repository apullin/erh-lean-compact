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
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open ProjectiveDigitRealization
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
variable (σ : ProjectiveFiltrationModel K p)
@[reducible] def push {T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext σ.S T) : ProjectiveFiltrationModel K p :=
  ⟨T, σ.X.mapAlongEmbedding E.i, σ.X'.mapAlongEmbedding E.i', E.preserves_extremality σ.modelTransfer, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual_isDominated : ProjectiveFiltrationModel K p :=
  ⟨σ.S.transportData (matrixDefectLogSum p), σ.X.dual_isDominated, σ.X'.dual_isDominated, σ.modelTransfer.dual_isDominated, σ.B.dual_isDominated σ.S.tgt.one⟩
structure HasValuationTableEntry (Y : ProjectiveDigitRealization σ.S.src.a) (γ : BoundedMeasurableProfile (p := p)) : Prop where
  compat : AreCompatibleRealizations σ.X Y
  modelTransfer : σ.S.d.RelatesRealizations Y (σ.B.filtrationEntropyProfile γ)
theorem hasValuationTableEntry_const_smul l : σ.HasValuationTableEntry (l • σ.X) (.const l) where
  compat := by simpa only [digit_realization_one_smul] using σ.X.realizations_compatible_self.smul 1 l
  modelTransfer := ⟨(σ.B.profile_image_const_eqv_smul l).1.trans (by simp [σ.modelTransfer.1]; exact (rank_morphism_map_smul _ l _).symm),
    (σ.B.profile_image_const_eqv_smul l).2.trans (by simp [σ.modelTransfer.2]; exact (rank_morphism_map_smul _ l _).symm)⟩

theorem HasValuationTableEntry.push {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).HasValuationTableEntry (Y.mapAlongEmbedding E.i) γ :=
  ⟨(map_embedding_compatible_iff E.i).2 h.compat, σ.B.profile_map_apply σ.S.tgt.one E.i' γ ▸ E.preserves_extremality h.modelTransfer⟩

theorem HasValuationTableEntry.dual_isDominated {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) : σ.dual_isDominated.HasValuationTableEntry Y.dual_isDominated γ :=
  ⟨h.compat.dual_isDominated, σ.B.dual_profile_apply σ.S.tgt.one γ ▸ h.modelTransfer.dual_isDominated⟩

private theorem pairCompatibility {l : ℝ≥0} (hl : 0 < l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) : Φ.IsParallelCompatible σ.X 0 := by
  intro i hi
  have k := Φ.pairCompatibility i hi
  simp only [integratedDegreeDefect, smul_realization_vector_apply, smul_realization_covector_apply, cone_pairing_smul_right] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem energy_sq_eq_weight_integral {Y γ} (h : σ.HasValuationTableEntry Y γ) (Φ : ApproximateProjectiveFiltration Y 0)
    (hK : integratedDegreeDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.profileRoundingEnergy σ.B.m :=
  ProfilePairingBounds.energy_sq_eq_weight_integral Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer σ.B hK h.modelTransfer

theorem const_shifted_entry_norm_sq_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) :
    let P := σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp
    radialNorm (P.f 1) ^ 2 ≤ conePairing (σ.S.d.actOnFiltration2 Φ.H₀) (P.f 1) ∧
      radialNorm (P.f 1) ^ 2 =
        (p + 1) ^ 2 * radialNorm ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  ProfilePairingBounds.const_shifted_entry_norm_sq_bounds Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer σ.B (σ.pairCompatibility hl.1 Φ 2 le_rfl) hl
    (σ.hasValuationTableEntry_const_smul l).modelTransfer

theorem exact_split_of_norm_sq_eq {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) :
    let γ : BoundedMeasurableProfile (p := p) := .const l
    radialNorm Φ.adjustedBasisAverage ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.actOnFiltration2 Φ.H₀ = σ.S.d.actOnFiltration2 Φ.b ⊞₂ (σ.B.filtrationEntropyProfile γ.roundProfileUp).f 1 ∧
      conePairing (σ.S.d.actOnFiltration2 Φ.H₀) (σ.S.d.actOnFiltration2 Φ.b) = conePairing Φ.H₀ Φ.b ∧
      σ.S.d.actOnFiltration2 Φ.sig = σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ σ.B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis i (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ∧
        conePairing (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ((σ.B.filtrationEntropyProfile δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.const_shifted_entry_norm_sq_bounds hl Φ
  ProjectiveFiltrationSplitting.exact_split_of_norm_sq_eq Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer (σ.pairCompatibility hl.1 Φ) (σ.hasValuationTableEntry_const_smul l).modelTransfer h₁ h₂

end ProjectiveFiltrationModel

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
open MetricCone CompleteCAT0Space ProjectiveDigitRealization EquivariantFiltrationGeometry

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Y G W Y₁ Y₂ : ProjectiveDigitRealization a} {Φ : ApproximateProjectiveFiltration Y 0}
theorem exists_approx_filt_eq_sig_of_eq {ε} (h : Y₁ = Y₂) (Φ : ApproximateProjectiveFiltration Y₁ ε) :
    ∃ Ψ : ApproximateProjectiveFiltration Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.adjustedBasisAverage = Φ.adjustedBasisAverage := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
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
  orth_pair_H0_of_aligned_steps G.plane_filtrations_are_opposite ((is_opposite_basis_filtrations Y 0).is_split_along_box (compat_orth_f_all_levels hc 0 0) (compat_orth_f_all_levels hc 0 1))
    ((is_opposite_basis_filtrations Y 0).is_split_along_box (compat_orth_h_all_levels hc 0 0) (compat_orth_h_all_levels hc 0 1))
    (fun s ↦ (hc.symm.plane_parallel_set_contains_point_data s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem orth_level_one_of_zero_and_V {z} (h₀ : G.IsParallelToDigitBasis 0 z) (hV : ValuedFiltration.IsSplitAlongFiltration G.V G.V' z) :
    G.IsParallelToDigitBasis 1 z := by
  have o := is_opposite_basis_filtrations G 0
  have k := G.realizations_compatible_self
  have := (G.plane_filtrations_are_opposite.is_split_along_iff_pairing_sum_zero z).1 hV
  rw [V, V', cone_box_comm (G.f 0), cone_box_comm (G.h 0), o.pairing_sum_le_pairing_box k.2.2.1 h₀,
    o.symm.pairing_sum_le_pairing_box k.2.2.2.symm h₀.symm] at this
  exact ((is_opposite_basis_filtrations G 1).is_split_along_iff_pairing_sum_zero z).2 (by linarith [(o.is_split_along_iff_pairing_sum_zero z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_defect_nonpos_of_orth {i : ℕ} {z} (h : G.IsParallelToDigitBasis i z) :
    integratedDegreeDefect (G.f i) (G.h i) z ≤ 0 := by
  rw [integratedDegreeDefect, ((is_opposite_basis_filtrations G i).is_split_along_iff_pairing_sum_zero z).1 h, neg_zero]
/-- Bounds the second difference of squared energies by the pairing defect and base norm squared. -/
theorem second_diff_energy_le_defect [IsAlgClosed K] (hM : M.totalValuation = 1) (h₁ : IsRealizationBox Y W Y₁)
    (h₂ : IsRealizationBox W Y₂ Y) (v₁ : Φ.ConstraintTerm 0 Y₁) (v₂ : Φ.ConstraintTerm 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * integratedDegreeDefect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * radialNorm (W.f 0)) ^ 2 := by
  have o := is_opposite_basis_filtrations Y 0
  have kf := compat_orth_f_all_levels h₁.1.symm 0 0
  have hDualBasisParallel := compat_orth_h_all_levels h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.is_split_along_box o.is_split_along_opposite_left kf)
  have a₂ := v₂ (by rw [h₂.box_complement_eq.1]; exact o.is_split_along_box o.is_split_along_opposite_left hDualBasisParallel)
  rw [h₁.2.1, cone_box_comm (Y.f 0), o.box_box_opposite_cancel kf] at a₁
  rw [h₂.box_complement_eq.1, cone_box_comm (Y.f 0), o.box_box_opposite_cancel hDualBasisParallel, (is_opposite_basis_filtrations W 0).realization_norm_eq] at a₂
  have n₁ := h₁.2.1 ▸ radial_norm_sq_box (Y.f 0) (W.f 0)
  have n₂ := h₂.box_complement_eq.1 ▸ radial_norm_sq_box (Y.f 0) (W.h 0)
  rw [(is_opposite_basis_filtrations W 0).pairing_opposite_eq_neg (compat_orth_f_all_levels h₁.1 0 0), (is_opposite_basis_filtrations W 0).realization_norm_eq] at n₂
  simp only [vector_line_norm_sq_eq_star_add hM, zero_mul, add_zero] at a₁ a₂
  rw [integratedDegreeDefect, cone_pairing_comm Φ.H₀, cone_pairing_comm Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * radialNorm (W.f 0))]
/-- Deduces c ≤ 0 from a small-parameter bound u ε ≤ -ε c + ε² D with u ε / ε → 0. -/
theorem nonpos_of_sublinear_upper_bound {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε ↦ u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization EquivariantFiltrationGeometry

theorem coord_two_shift_line_eq_zero {n} (hn : n ≠ 1) s :
    coordinateCovector p 2 ((reindexFinitaryAutomorphism p succIndexEmbedding (finitaryBasisSwap p 0 n)).1 (projectiveDigitVector s)) = 0 := by
  have h₁ : (reindexFinitaryAutomorphism p succIndexEmbedding (finitaryBasisSwap p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using reindex_finitary_apply_embed succIndexEmbedding (finitaryBasisSwap p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [projectiveDigitVector, h₁, reindex_finitary_fixes_basis_off_range succIndexEmbedding _ zero_not_mem_shift_range, show (2 : ℕ) ≠ n + 1 by omega]

theorem exists_basis_dual_ne_zero_of_coord_two {v} (statusFlagWeight : v ≠ 0) (h : coordinateCovector p 2 v = 0) :
    ∃ j, coordinateCovector p 2 (e p j) = 0 ∧ coordinateDualCovector v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 statusFlagWeight
  refine ⟨j, ?_, by rwa [coordinate_dual_apply_comm, coordinate_dual_basis]⟩
  rw [coordinate_covector_apply_basis, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

open ValuedFiltration in
theorem step_orth_F_and_H_of_coord_zero (X : ProjectiveDigitRealization a) {A}
    (hA : ∀ v ψ, coordinateCovector p 2 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) A)
    {v} (statusFlagWeight : v ≠ 0) (h : coordinateCovector p 2 v = 0) :
    conePairing (unitStep A) (X.F v) = 0 ∧ conePairing (unitStep A) (X.H (coordinateDualCovector v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := exists_basis_dual_ne_zero_of_coord_two statusFlagWeight h
  have hCoordDualNeZero : coordinateCovector p j v ≠ 0 := by rwa [coordinate_dual_apply_comm, coordinate_dual_basis] at hj
  exact ⟨(X.const_pairings_zero_of_stabilized_pairs (.inr (coordinate_covector_is_finite 2)) hA h (coordinate_covector_is_finite j) hCoordDualNeZero).1,
    (X.const_pairings_zero_of_stabilized_pairs (.inr (coordinate_covector_is_finite 2)) hA hj2 (coordinate_dual_is_finite_of_ne_zero statusFlagWeight) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a₂}
  (Φ : ApproximateProjectiveFiltration X 0)
variable {i : EquivariantRankEmbedding a a₂} (hΦ : Φ.IsDiscriminantCoprimePrime i) {z : M.F} (h₀ : conePairing (i.actOnFiltration2 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordinateCovector p 2 v = 0 → conePairing (i.actOnFiltration2 z) (X.F v) = 0)
include hΦ h₀ hz
theorem nonneg_inner_H_basis_of_orth {n} (hn : n ≠ 1) : 0 ≤ conePairing (i.actOnFiltration2 z) (Φ.H (e p n)) := by
  set g := reindexFinitaryAutomorphism p succIndexEmbedding (finitaryBasisSwap p 0 n)
  have back : a₂.actOnFiltration2 g (i.actOnFiltration2 (a.actOnFiltration2 g⁻¹ z)) = i.actOnFiltration2 z := by
    rw [i.filtration_map_commutes_with_action, ← SubspaceSystemAction.filtration_action_mul2, mul_inv_cancel, SubspaceSystemAction.filtration_action_one2]
  have hActInnerEq : ∀ v ≠ 0, conePairing (i.actOnFiltration2 (a.actOnFiltration2 g⁻¹ z)) (X.F v) = conePairing (i.actOnFiltration2 z) (X.F (g.1 v)) :=
    fun v statusFlagWeight ↦ by rw [← back, ← X.vector_equivariant _ _ statusFlagWeight, inner_group_act_eq]
  have hf := hActInnerEq _ (digit_basis_vector_ne_zero 0)
  rw [reindex_finitary_fixes_basis_off_range succIndexEmbedding _ zero_not_mem_shift_range, hz _ (digit_basis_vector_ne_zero 0) (by simp)] at hf
  have hh : conePairing (i.actOnFiltration2 (a.actOnFiltration2 g⁻¹ z)) (X.h 0) = 0 := by rw [← inner_group_act_eq a₂ g, back, shifted_action_fixes_first_dual_step, h₀]
  have pos := hΦ.1 _ ((is_opposite_basis_filtrations X 0).mem_parallel_set_of_pairing_add_nonneg (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ ↦ by
    rw [cone_pairing_comm, hActInnerEq _ (projective_vector_ne_zero s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (projective_vector_ne_zero s)) (coord_two_shift_line_eq_zero hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← act_swap_basis_vector, ← Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero 0), ← back, inner_group_act_eq, cone_pairing_comm]
  simpa using pos
/-- The inner product of an orthogonal element with the split component of a zero-error filtration is nonnegative. -/
theorem nonneg_inner_split_part_of_orth : 0 ≤ conePairing (i.actOnFiltration2 z) Φ.adjustedBasisAverage := by
  have hb : 0 ≤ conePairing Φ.b (i.actOnFiltration2 z) := Φ.is_convergent_basis_average.le_pairing_sequence_center ((eventually_gt_atTop 1).mono fun n hn ↦
    cone_pairing_comm (i.actOnFiltration2 z) _ ▸ nonneg_inner_H_basis_of_orth Φ hΦ h₀ hz hn.ne')
  have := pairing_sum_le_pairing_box (i.actOnFiltration2 z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [cone_pairing_smul_right, h₀, mul_zero, cone_pairing_comm (i.actOnFiltration2 z)] at this
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage]
  linarith

end Shukta.DigitFiltrations.LiftedLineExtension
end
end
