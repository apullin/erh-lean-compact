module

public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Equivariance.PrimePowerActions
import Filtration.Partition.EntropyInputs

/-! Transports supported realizations from the canonical coordinate embedding to arbitrary initial-coordinate embeddings by finitary basis permutations. -/

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitReplication

open MetricCone

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all := Function.Embedding.refl ℕ

def reindexSubspace (g : finitaryDigitAutomorphisms p) := asymptoticSlope p all g

theorem canonical_action_linear_digit (g : finitaryDigitAutomorphisms p) (d : DigitVector p) : renameDigits (reindexSubspace g) (constraintProjection p all d) = constraintProjection p all (g.1 d) :=
  finitary_rename_digit_linear_form all hp.out.two_le g d


theorem initial_support_preserved_by_block_action {g : finitaryDigitAutomorphisms p} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (R := ZMod p) g i) {d}
    (h : HasInitialDigitSupport p i d) : HasInitialDigitSupport p i (g.1 d) := SpecialFiberModel.initial_support_preserved_by_action hg h

structure PreservesCellSteps (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

open Equiv in
theorem PreservesCellSteps.nonempty_of_construction i u u' : Nonempty (PreservesCellSteps i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ ↦ rfl, fun m hm ↦ absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm ↦ ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Perm.mul_apply, hn, swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine swap_apply_of_ne_of_ne (fun he ↦ hm.ne ?_) (fun he ↦ hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact swap_apply_left _ _

/-- This promotes a finite permutation of the coordinate indices to a finitary linear automorphism. -/
def PreservesCellSteps.basisPermutationAction (c : PreservesCellSteps i u u') (p : ℕ) [Fact p.Prime] : finitaryDigitAutomorphisms p := finitaryPermutationAction c.σ c.fin

open Finsupp in
private theorem PreservesCellSteps.basis_permutation_apply_eq_mapDomain (c : PreservesCellSteps i u u') (v : DigitVector p) :
    (c.basisPermutationAction p).1 v = mapDomain c.σ v := by
  simp [PreservesCellSteps.basisPermutationAction, finitaryPermutationAction, domLCongr_apply, equivMapDomain_eq_mapDomain]

theorem PreservesCellSteps.basis_permutation_apply (c : PreservesCellSteps i u u') (n : ℕ) : (c.basisPermutationAction p).1 (e p n) = e p (c.σ n) := by
  rw [c.basis_permutation_apply_eq_mapDomain]
  exact Finsupp.mapDomain_single

open Finsupp in
theorem PreservesCellSteps.basis_permutation_transport_vector (c : PreservesCellSteps i u u') {d} (h : HasInitialDigitSupport p i d) : (c.basisPermutationAction p).1
    (embedDigitVector u d) = embedDigitVector u' d := by
  rw [c.basis_permutation_apply_eq_mapDomain]
  simp only [embedDigitVector, lmapDomain_apply]
  rw [← mapDomain_comp]
  exact mapDomain_congr fun m hm ↦ c.eq m (Finset.mem_range.1 (h hm))

private theorem embedded_dual_apply_embedded_basis v φ m : embedDigitCovector v φ (e p (v m)) = φ (e p m) := by
  simpa [embedDigitVector, e] using embed_covector_apply_embed_vector v φ (e p m)

theorem embedded_dual_zero_of_outside_prefix {φ : DigitCovector p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n}
    (hn : ∀ m < i, u m ≠ n) :
    embedDigitCovector u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [embedded_dual_apply_embedded_basis]; exact h m (not_lt.1 fun hm ↦ hn m hm rfl)
  · exact embedded_dual_zero_outside_range φ hr

open Equiv in
theorem PreservesCellSteps.basis_permutation_transport_dual (c : PreservesCellSteps i u u') {φ : DigitCovector p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    contragredientAction (c.basisPermutationAction p) (embedDigitCovector u φ) = embedDigitCovector u' φ := by
  refine Finsupp.basisSingleOne.ext fun n ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, contragredientAction, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.basisPermutationAction p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.basis_permutation_apply, apply_symm_apply]; rfl
  rw [hs]
  show embedDigitCovector u φ (e p (c.σ.symm n)) = embedDigitCovector u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, symm_apply_apply, embedded_dual_apply_embedded_basis, c.eq m hm, embedded_dual_apply_embedded_basis]
  · push Not at hr
    rw [embedded_dual_zero_of_outside_prefix h fun m hm he ↦ hr m hm (by rw [← c.eq m hm, he, apply_symm_apply]),
      embedded_dual_zero_of_outside_prefix h hr]

omit hp in
theorem coordinate_index_injective : Function.Injective (digitCoordinate p) := by
  intro a b hab
  simpa [digitCoordinate] using congrArg Prod.snd hab

theorem coordinate_agreement_iff_digit_agreement (S : Finset ℕ) (ω ω' : DigitSampleSpace) :
    coordPartition (S.image (digitCoordinate p)) ω ω' ↔ ∀ l ∈ S, tensorFunctional p l ω = tensorFunctional p l ω' := by
  rw [HasSpliceSupportBounds.coordPartition_iff, Finset.forall_mem_image]
  exact forall₂_congr fun l _ ↦ SpecialFiberModel.modular_digit_eq_iff_coordinate_eq.symm

private theorem PreservesCellSteps.permutation_action_coordinate_digit (c : PreservesCellSteps i u u') l (ω : DigitSampleSpace) :
    tensorFunctional p l ((reindexSubspace (c.basisPermutationAction p)).1.symm ω) = tensorFunctional p (c.σ l) ω := by
  have hf := congrFun (canonical_action_linear_digit (c.basisPermutationAction p) (e p l)) ω
  rw [c.basis_permutation_apply] at hf
  simpa [renameDigits, e, digit_linear_form_single_one] using hf

theorem PreservesCellSteps.renaming_fixes_coord_and_compl (c : PreservesCellSteps i u u') (S : Finset ℕ) :
    (coordPartition (S.image (digitCoordinate p))).move (reindexSubspace (c.basisPermutationAction p)).1 = coordPartition ((S.image c.σ).image (digitCoordinate p)) := by
  ext ω ω'
  rw [HasSpliceSupportBounds.partition_move_iff, coordinate_agreement_iff_digit_agreement, coordinate_agreement_iff_digit_agreement, Finset.forall_mem_image]
  simp only [c.permutation_action_coordinate_digit (p := p)]

open Finset HasSpliceSupportBounds SpecialFiberModel in
theorem PreservesCellSteps.rename_off_block_setoid_eq (c : PreservesCellSteps i u u') (S : Finset ℕ) :
    (complCoordPartition (S.image (digitCoordinate p))).move (reindexSubspace (c.basisPermutationAction p)).1 = complCoordPartition ((S.image c.σ).image (digitCoordinate p)) := by
  obtain ⟨N, hN⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (c.basisPermutationAction p)).exists
  have hT : ∀ (ω : DigitSampleSpace) n, (∀ l ∈ range N, digitCoordinate p l ≠ n) → (reindexSubspace (c.basisPermutationAction p)).1.symm ω n = ω n :=
    fun ω n hn ↦ by
      have hx := complCoordPartition_iff.1 ((finitary_renaming_on_prefix_support all hp.out.two_le hN).1 ((reindexSubspace (c.basisPermutationAction p)).1.symm ω)) n
        (by simp only [prefixDigitCoordinates, mem_image, not_exists, not_and]; exact fun l hl ↦ hn l hl)
      simpa [reindexSubspace] using hx.symm
  ext ω ω'
  rw [partition_move_iff, complCoordPartition_iff, complCoordPartition_iff]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, digitCoordinate p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.permutation_action_coordinate_digit (p := p) (c.σ.symm l) ω
    have e₂ := c.permutation_action_coordinate_digit (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← modular_digit_eq_iff_coordinate_eq, ← e₁, ← e₂, modular_digit_eq_iff_coordinate_eq]
    refine hw _ fun hm ↦ hn (mem_image.2
        ⟨l, mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, hImageIndexEq⟩ := mem_image.1 hm
    rwa [← coordinate_index_injective hImageIndexEq]
  · push Not at hr
    rw [← hT ω n fun l _ ↦ hr l, ← hT ω' n fun l _ ↦ hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← modular_digit_eq_iff_coordinate_eq, c.permutation_action_coordinate_digit (p := p), c.permutation_action_coordinate_digit (p := p), modular_digit_eq_iff_coordinate_eq]
    refine hw _ fun hm ↦ hn ?_
    obtain ⟨x, hx, hxe⟩ := mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [c.σ.injective (coordinate_index_injective hxe)] at hy
    exact mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ ↦ hr l, hT ω' n fun l _ ↦ hr l]
    exact hw n (by simp [hr])

open Finset in
theorem PreservesCellSteps.move (c : PreservesCellSteps i u u') : (coordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = coordPartition
    (prefixDigitCoordinates p u' i) ∧
    (complCoordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = complCoordPartition (prefixDigitCoordinates p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, prefixDigitCoordinates p v i = ((range i).image v).image (digitCoordinate p) := fun v ↦ by
    rw [image_image]; rfl
  have hσ : ((range i).image u).image c.σ = (range i).image u' := by
    rw [image_image]
    exact image_congr fun m hm ↦ c.eq m (mem_range.1 (mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.renaming_fixes_coord_and_compl (p := p) _, c.rename_off_block_setoid_eq (p := p) _⟩

open Set in
omit hp in
theorem initial_coordinate_supports_disjoint (h : Disjoint (range u) (range u')) : Disjoint (prefixDigitCoordinates p u i)
    (prefixDigitCoordinates p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact disjoint_left.1 h ⟨m, rfl⟩ ⟨m', coordinate_index_injective he⟩

theorem uniform_linear_digit_of_ne_zero ι {d : DigitVector p} (hd : d ≠ 0) : IsLocallyUniform (constraintProjection p ι d) := by
  exact SpecialFiberModel.uniform_linear_digit_of_ne_zero hd

theorem initial_kernel_dependsOn_initial_coords ι (φ : DigitCovector p) : DependsOn (initialKernelEvaluation ι i φ)
    (prefixDigitCoordinates p ι i : Set RichIndex) := by
  intro ω ω' hw
  funext d
  show constraintProjection p ι d.1 ω = constraintProjection p ι d.1 ω'
  refine SpecialFiberModel.linear_digit_eq_of_agree_on_support fun l hl ↦ ?_
  rw [SpecialFiberModel.modular_digit_eq_iff_coordinate_eq]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem coord_inf_complCoord_eq_bot (I : Finset RichIndex) : coordPartition I ⊓ complCoordPartition I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw ↦ ?_
  rw [Setoid.inf_iff_and, HasSpliceSupportBounds.coordPartition_iff, HasSpliceSupportBounds.complCoordPartition_iff] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem inf_complCoord_sup_coord_eq {Y : ConstraintTerm RichIndex} {I}
    (hY : ConstraintTerm.IsFinitelySupportedSubspace Y I) : Y ⊓ complCoordPartition I ⊔ coordPartition I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw ↦ ?_
  let samplePoint : ConfigSpace RichIndex := fun n ↦ if n ∈ I then ω' n else ω n
  have h₁ : coordPartition I samplePoint ω' := HasSpliceSupportBounds.coordPartition_iff.2 fun n hn ↦ by simp [samplePoint, hn]
  have h₃ : (Y ⊓ complCoordPartition I) ω samplePoint := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), HasSpliceSupportBounds.complCoordPartition_iff.2 fun n hn ↦ by simp [samplePoint, hn]⟩
  exact (Y ⊓ complCoordPartition I ⊔ coordPartition I).iseqv.trans (le_sup_left (b := coordPartition I) h₃)
      (le_sup_right (a := Y ⊓ complCoordPartition I) h₁)

open IndexedPartitionFiltration in
private theorem lift_truncated_partition_eq_partition {Y : ConstraintTerm RichIndex} {I} (hY : ConstraintTerm.IsFinitelySupportedSubspace Y I) :
    lift ((1 : NNReal) : ℝ) I (negUnitStepFiltration Y I) = F Y := by
  funext t
  simp only [lift, truncateToFinset, negUnitStepFiltration, F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, coord_inf_complCoord_eq_bot]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, inf_complCoord_sup_coord_eq hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

open IndexedPartitionFiltration in
theorem realization_truncate_eq_box_complement {K} [Field K] {W : FilteredSubspaceSystem K} {Y} {I} (h : Y.IsFinitelySupportedSubspace I) :
    W.F (.negUnitStepFiltration Y I) = W.F (.F Y) ⊞₂ digitSupportComplement W I := by
  have hx := isSupported_negUnitStep h
  have hl := W.lift 1 I _ hx
  rw [lift_truncated_partition_eq_partition h, one_smul] at hl
  have hk : ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) (W.F (negUnitStepFiltration Y I)) := fun a ↦
    generated_step_compatible_support_pair (RankedSubspaceSystem.generated_mem_generated_closure (SubspaceSystem.IsGeneratedSubspace.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, cone_box_comm (W.F (F (coordPartition I)))]
  exact ((partition_and_support_complement_opposite I).box_box_opposite_cancel hk).symm

variable {W : PrimeFiberFilteredSystem p} (D : SingleDigitFiltrationSystem W)

theorem F_one_eq_base_image {d} (hd : d ≠ 0) : (D.B all).F 1 d = kernelPartitionFiltration W (constraintProjection p all d) := by
  rw [D.link all 1 d SpecialFiberModel.isDigitWeight_one hd, D.one _ (SpecialFiberModel.uniform_linear_digit_of_ne_zero hd)]

theorem smul_model_F_one_vector_action g {d} (hd : d ≠ 0) : reindexSubspace g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [F_one_eq_base_image D hd, F_one_eq_base_image D hgd, smul_partitionFiltration _ (SpecialFiberModel.linear_digit_variable_local d), canonical_action_linear_digit]

open Finsupp in
private theorem dual_tail_preserved_of_block_action {g : finitaryDigitAutomorphisms p} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (R := ZMod p) g i) {d} (hd : HasInitialDigitSupport p i d) :
    HasInitialDigitSupport p i (g.1.symm d) := by
  let M := supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : DigitVector p, v ∈ M ↔ HasInitialDigitSupport p i v := fun v ↦ by
      rw [mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v statusFlagWeight ↦ (hM _).2 (initial_support_preserved_by_block_action hg ((hM v).1 statusFlagWeight))
  obtain ⟨⟨w, hw⟩, hfw⟩ := ((LinearMap.injective_iff_surjective (f := f)).1 fun a b hab ↦
    Subtype.ext (g.1.injective (congrArg Subtype.val hab))) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

open LinearEquiv in
theorem smul_model_H_one_dual_action (g : finitaryDigitAutomorphisms p) {φ} (hφ : IsFiniteNonzeroCovector p φ) :
    reindexSubspace g • (D.B all).H 1 φ = (D.B all).H 1 (contragredientAction g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g))
  have hg := (hi i le_rfl).2
  have hFunctionalVanishingPrefix := fun l hl ↦ (hi l hl).1
  have hDualActionApply : ∀ v, contragredientAction g φ v = φ (g.1.symm v) := fun _ ↦ rfl
  have hMovedDualTailZero : ∀ l, i ≤ l → contragredientAction g φ (e p l) = 0 := fun l hl ↦ by
    have he : g.1.symm (e p l) = e p l := by rw [symm_apply_eq]; exact (hg.1 l hl).symm
    rw [hDualActionApply, he]; exact hFunctionalVanishingPrefix l hl
  have hNodeConstraintPullback : ∀ (ω : DigitSampleSpace) (d : DigitVector p), constraintProjection p all d ((reindexSubspace g).1.symm ω) = constraintProjection p all (g.1 d) ω :=
    fun ω d ↦ congrFun (canonical_action_linear_digit g d) ω
  rw [D.H_one_eq_initial_kernel_box_complement all φ i hFunctionalVanishingPrefix hφ.1, D.H_one_eq_initial_kernel_box_complement all (contragredientAction g φ) i hMovedDualTailZero (hφ.contragredientAction g).1, smul_box_eq,
    SpecialFiberModel.smul_complement_of_supported_renaming (g := reindexSubspace g) (finitary_renaming_on_prefix_support all hp.out.two_le hg), smul_partitionFiltration _
        ⟨_, initial_kernel_dependsOn_initial_coords all φ⟩]
  congr 1
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' hw ↦ ?_) (fun ω ω' hw ↦ ?_) <;> funext d
  · have hd : HasInitialDigitSupport p i (g.1 d) ∧ contragredientAction g φ (g.1 d) = 0 :=
      ⟨initial_support_preserved_by_block_action hg d.2.1, by rw [hDualActionApply, symm_apply_apply]; exact d.2.2⟩
    show constraintProjection p _ d.1 _ = constraintProjection p _ d.1 _
    rw [hNodeConstraintPullback, hNodeConstraintPullback]
    exact congrFun hw ⟨_, hd⟩
  · have hd : HasInitialDigitSupport p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨dual_tail_preserved_of_block_action hg d.2.1, by rw [← hDualActionApply]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [renameDigits, Function.comp_apply, initialKernelEvaluation, hNodeConstraintPullback, apply_symm_apply] at hw'
    exact hw'

/-- The family has a supported realization at the canonical embedding and is transported by the finite permutations matching initial coordinates. -/
structure HasInitialEmbeddingTransport (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  discretized_realization_degree_bound : ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : PreservesCellSteps i u u'), reindexSubspace (c.basisPermutationAction p) • y u = y u'

/-- A transport-compatible family has supported realizations at every embedding of the initial coordinates. -/
theorem HasInitialEmbeddingTransport.exists_supported_realization_at_embedding {y : (ℕ ↪ ℕ) → W.M.F} (h : HasInitialEmbeddingTransport i y) u :
    ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.discretized_realization_degree_bound
  obtain ⟨c⟩ := PreservesCellSteps.nonempty_of_construction i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨IndexedPartitionFiltration.move (reindexSubspace (c.basisPermutationAction p)).1 x, hx.move hf ho, ?_⟩
  rw [← smul_realization_eq_realization_move _ ⟨_, hx⟩, hxy, h.carry]

open Finset Finsupp in
theorem eventually_F_one_has_embedding_transport {d : DigitVector p} (hd : d ≠ 0) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦ (D.B all).F 1
    (embedDigitVector u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : HasInitialDigitSupport p i d := fun l hl ↦ mem_range.2 ((le_sup (f := id) hl).trans_lt hi)
  have hUniformUpperOrConvexity : ∀ u : ℕ ↪ ℕ, embedDigitVector u d ≠ 0 := fun u h0 ↦
    hd (mapDomain_injective u.injective (h0.trans mapDomain_zero.symm))
  refine ⟨⟨IndexedPartitionFiltration.F (Setoid.ker (constraintProjection p all d)), IndexedPartitionFiltration.isSupported_stepFiltration fun ω ω' hw ↦ ?_, ?_⟩,
      fun u u' c ↦ ?_⟩
  · exact SpecialFiberModel.linear_digit_eq_of_agree_on_support fun l hl ↦
      SpecialFiberModel.modular_digit_eq_iff_coordinate_eq.2 (HasSpliceSupportBounds.coordPartition_iff.1 hw _ (mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show embedDigitVector all d = d from mapDomain_id, F_one_eq_base_image D hd]; rfl
  · rw [smul_model_F_one_vector_action D _ (hUniformUpperOrConvexity u), c.basis_permutation_transport_vector hdi]

theorem eventually_H_one_has_embedding_transport {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦
    (D.B all).H 1 (embedDigitCovector u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have hFunctionalVanishingPrefix := fun l hl ↦ hN l (hi.trans hl)
  have hDeterminedOnWitnessBlock : ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker (initialKernelEvaluation all i φ)) (prefixDigitCoordinates p all i) :=
    fun ω ω' hw ↦ initial_kernel_dependsOn_initial_coords all φ fun n hn ↦ HasSpliceSupportBounds.coordPartition_iff.1 hw n hn
  have branchPlace := Finsupp.basisSingleOne.ext fun n ↦ by
    simp only [Finsupp.coe_basisSingleOne]; exact embedded_dual_apply_embedded_basis all φ n
  refine ⟨⟨IndexedPartitionFiltration.negUnitStepFiltration (Setoid.ker (initialKernelEvaluation all i φ)) (prefixDigitCoordinates p all i), IndexedPartitionFiltration.isSupported_negUnitStep hDeterminedOnWitnessBlock, ?_⟩,
      fun u u' c ↦ ?_⟩
  · rw [branchPlace, D.H_one_eq_initial_kernel_box_complement all φ i hFunctionalVanishingPrefix hφ.1]
    exact realization_truncate_eq_box_complement hDeterminedOnWitnessBlock
  · rw [smul_model_H_one_dual_action D _ (hφ.embedDigitCovector u), c.basis_permutation_transport_dual hFunctionalVanishingPrefix]

end Shukta.DigitFiltrations.DigitReplication
