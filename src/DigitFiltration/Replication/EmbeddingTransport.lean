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

open MetricCone HasSpliceSupportBounds IndexedPartitionFiltration finitaryLinearAutomorphismGroup

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all := Function.Embedding.refl ℕ

def reindexSubspace (g : finitaryDigitAutomorphisms p) := asymptoticSlope p all g

theorem canonical_action_linear_digit (g : finitaryDigitAutomorphisms p) d :
    renameDigits (reindexSubspace g) (constraintProjection p all d) = constraintProjection p all (g.1 d) :=
  finitary_rename_digit_linear_form all hp.out.two_le g d

structure PreservesCellSteps (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

open Equiv in
theorem PreservesCellSteps.nonempty_of_construction i u u' : Nonempty (PreservesCellSteps i u u') := by
  induction i with
  | zero => exact ⟨⟨1, .of_forall fun _ ↦ rfl, by simp⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm ↦ ?_⟩⟩
    · filter_upwards [c.fin, eventually_swap_apply_eq_self (c.σ (u i)) (u' i)] with n hn hs
      simpa [Perm.mul_apply, hn] using hs
    rw [Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      apply swap_apply_of_ne_of_ne
      · exact fun h ↦ hm.ne (u.injective (c.σ.injective ((c.eq m hm).trans h)))
      · exact fun h ↦ hm.ne (u'.injective h)
    simp

/-- This promotes a finite permutation of the coordinate indices to a finitary linear automorphism. -/
def PreservesCellSteps.basisPermutationAction (c : PreservesCellSteps i u u') (p : ℕ) [Fact p.Prime] : finitaryDigitAutomorphisms p := finitaryPermutationAction c.σ c.fin

open Finsupp in
theorem PreservesCellSteps.basis_permutation_transport_vector (c : PreservesCellSteps i u u') {d} (h : HasInitialDigitSupport p i d) : (c.basisPermutationAction p).1
    (embedDigitVector u d) = embedDigitVector u' d := by
  simp [basisPermutationAction, finitaryPermutationAction, equivMapDomain_eq_mapDomain, embedDigitVector,
    ← mapDomain_comp]
  exact mapDomain_congr fun m hm ↦ c.eq m (Finset.mem_range.1 (h hm))

open Finsupp in
theorem PreservesCellSteps.basis_permutation_transport_dual (c : PreservesCellSteps i u u') {φ : DigitCovector p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    contragredientAction (c.basisPermutationAction p) (embedDigitCovector u φ) = embedDigitCovector u' φ := by
  let d := onFinset (Finset.range i) (fun l ↦ φ (e p l)) fun l hl ↦
    Finset.mem_range.2 (lt_of_not_ge fun hi ↦ hl (h l hi))
  have he : coordinateDualCovector d = φ := Finsupp.basisSingleOne.ext fun n ↦ by
    simp [coordinateDualCovector, d, e]
  have hd : HasInitialDigitSupport p i d := support_onFinset_subset
  rw [← he, ← coordinate_dual_embed, ← coordinate_dual_embed, ← c.basis_permutation_transport_vector hd]
  refine LinearMap.ext fun v ↦ ?_
  simp [basisPermutationAction, finitaryPermutationAction, coordinateDualCovector, domCongr_apply]
  rfl

omit hp in
theorem coordinate_index_injective : Function.Injective (digitCoordinate p) :=
  fun _ _ h ↦ congrArg Prod.snd h

open Finset in
theorem PreservesCellSteps.move (c : PreservesCellSteps i u u') : (coordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = coordPartition
    (prefixDigitCoordinates p u' i) ∧
    (complCoordPartition (prefixDigitCoordinates p u i)).move (reindexSubspace (c.basisPermutationAction p)).1 = complCoordPartition (prefixDigitCoordinates p u' i) := by
  classical
  let E := Equiv.ofInjective (digitCoordinate p) coordinate_index_injective
  let σ := c.σ.extendDomain E
  have hs (l : ℕ) : σ (digitCoordinate p l) = digitCoordinate p (c.σ l) :=
    Equiv.Perm.extendDomain_apply_image c.σ E l
  have hI : (prefixDigitCoordinates p u i).image σ = prefixDigitCoordinates p u' i := by
    rw [prefixDigitCoordinates, image_image, prefixDigitCoordinates]
    exact image_congr fun l hl ↦ by rw [Function.comp_apply, hs, c.eq l (mem_range.1 (mem_coe.1 hl))]
  obtain ⟨N, hN⟩ := (eventually_has_finite_support_bound (c.basisPermutationAction p)).exists
  have hR := (finitary_renaming_on_prefix_support all hp.out.two_le hN).renaming_inv
  let r := (reindexSubspace (c.basisPermutationAction p)).1.symm
  have h (ω ω' : DigitSampleSpace) n : r ω n = r ω' n ↔ ω (σ n) = ω' (σ n) := by
    by_cases hn : n ∈ Set.range (digitCoordinate p)
    · obtain ⟨l, rfl⟩ := hn
      have hσ (ω : DigitSampleSpace) : tensorFunctional p l (r ω) = tensorFunctional p (c.σ l) ω := by
        have he := congrFun (canonical_action_linear_digit (c.basisPermutationAction p) (e p l)) ω
        rw [basisPermutationAction, finitary_permutation_apply_basis] at he
        simpa [r, basisPermutationAction, e, digit_linear_form_single_one] using he
      rw [hs, ← SpecialFiberModel.modular_digit_eq_iff_coordinate_eq]
      simp only [hσ, SpecialFiberModel.modular_digit_eq_iff_coordinate_eq]
    have hf (ω) : r ω n = ω n :=
      complCoordPartition_iff.1 (hR.1 ω) n (by grind [prefixDigitCoordinates])
    rw [hf, hf, Equiv.Perm.extendDomain_apply_not_subtype c.σ E hn]
  dsimp only [r] at h
  rw [← hI]
  constructor <;> ext ω ω' <;> rw [partition_move_iff]
  · simp only [coordPartition_iff, forall_mem_image, h]
  · simp only [complCoordPartition_iff, h, ← σ.forall_congr_right
      (q := fun n ↦ n ∉ (prefixDigitCoordinates p u i).image σ → ω n = ω' n),
      σ.injective.mem_finset_image]

open Set in
omit hp in
theorem initial_coordinate_supports_disjoint (h : Disjoint (range u) (range u')) : Disjoint (prefixDigitCoordinates p u i)
    (prefixDigitCoordinates p u' i) := by
  simp only [prefixDigitCoordinates, ← Finset.disjoint_coe, Finset.coe_image, ← image_image]
  rw [disjoint_image_iff coordinate_index_injective]
  exact h.mono (image_subset_range _ _) (image_subset_range _ _)

theorem uniform_linear_digit_of_ne_zero ι {d : DigitVector p} (hd : d ≠ 0) : IsLocallyUniform (constraintProjection p ι d) := SpecialFiberModel.uniform_linear_digit_of_ne_zero hd

theorem initial_kernel_dependsOn_initial_coords ι (φ : DigitCovector p) : DependsOn (initialKernelEvaluation ι i φ)
    (prefixDigitCoordinates p ι i : Set RichIndex) :=
  fun _ _ h ↦ funext fun d ↦ digit_linear_form_depends_on_prefix ι d.2.1 h

open PartitionSupport in
theorem realization_truncate_eq_box_complement {K} [Field K] {W : FilteredSubspaceSystem K} {Y} {I} (h : Y.IsFinitelySupportedSubspace I) :
    W.F (.negUnitStepFiltration Y I) = W.F (.F Y) ⊞₂ digitSupportComplement W I := by
  have hx := isSupported_negUnitStep h
  have hl := W.lift 1 I _ hx
  have he : (negUnitStepFiltration Y I).lift 1 I = F Y := by
    funext t
    simp only [lift, truncateToFinset, negUnitStepFiltration, F, sub_le_iff_le_add]
    split_ifs <;> simp_all [coord_inf_complCoord_eq_bot, inf_complCoord_sup_coord_eq] <;> linarith
  rw [NNReal.coe_one, he, one_smul] at hl
  rw [hl, cone_box_comm (W.F (F (coordPartition I)))]
  exact ((partition_and_support_complement_opposite I).box_box_opposite_cancel fun a ↦
    generated_step_compatible_support_pair (RankedSubspaceSystem.generated_mem_generated_closure (.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))).symm

variable {W : PrimeFiberFilteredSystem p} (D : SingleDigitFiltrationSystem W)

theorem F_one_eq_base_image {d} (hd : d ≠ 0) : (D.B all).F 1 d = kernelPartitionFiltration W (constraintProjection p all d) := by
  rw [D.link all 1 d SpecialFiberModel.isDigitWeight_one hd, D.one _ (SpecialFiberModel.uniform_linear_digit_of_ne_zero hd)]

theorem smul_model_F_one_vector_action g {d} (hd : d ≠ 0) : reindexSubspace g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  rw [F_one_eq_base_image D hd, F_one_eq_base_image D (g.1.map_ne_zero_iff.2 hd),
    smul_partitionFiltration _ (SpecialFiberModel.linear_digit_variable_local d), canonical_action_linear_digit]

open LinearEquiv SpecialFiberModel DigitFrameOperations in
theorem smul_model_H_one_dual_action (g : finitaryDigitAutomorphisms p) {φ} (hφ : IsFiniteNonzeroCovector p φ) :
    reindexSubspace g • (D.B all).H 1 φ = (D.B all).H 1 (contragredientAction g φ) := by
  obtain ⟨i, hi, hg⟩ := ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_has_finite_support_bound g)).exists
  have hg' := inv_aut_supported_in_range hg
  have hact d ω := congrFun (canonical_action_linear_digit g d) ω
  simp only [Function.comp_apply] at hact
  have H := D.H_one_eq_initial_kernel_box_complement all
  rw [H φ i hi hφ.1, H _ i (fun l hl ↦ (congrArg φ (hg'.1 l hl)).trans (hi l hl))
      (hφ.contragredientAction g).1, smul_box_eq,
    smul_complement_of_supported_renaming (g := reindexSubspace g) (finitary_renaming_on_prefix_support all hp.out.two_le hg),
    smul_partitionFiltration _ ⟨_, initial_kernel_dependsOn_initial_coords all φ⟩]
  congr 1
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' hw ↦ ?_) (fun ω ω' hw ↦ ?_) <;> funext d
  · simpa only [initialKernelEvaluation, Function.comp_apply, hact] using
      congrFun hw ⟨g.1 d.1, initial_support_preserved_by_action hg d.2.1, by simpa using d.2.2⟩
  · simpa only [initialKernelEvaluation, Function.comp_apply, hact, apply_symm_apply] using
      congrFun hw ⟨g.1.symm d.1, initial_support_preserved_by_action hg' d.2.1, d.2.2⟩

/-- The family has a supported realization at the canonical embedding and is transported by the finite permutations matching initial coordinates. -/
structure HasInitialEmbeddingTransport (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  discretized_realization_degree_bound : ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : PreservesCellSteps i u u'), reindexSubspace (c.basisPermutationAction p) • y u = y u'

/-- A transport-compatible family has supported realizations at every embedding of the initial coordinates. -/
theorem HasInitialEmbeddingTransport.exists_supported_realization_at_embedding {y : (ℕ ↪ ℕ) → W.M.F} (h : HasInitialEmbeddingTransport i y) u :
    ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (prefixDigitCoordinates p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.discretized_realization_degree_bound
  obtain ⟨c⟩ := PreservesCellSteps.nonempty_of_construction i all u
  refine ⟨_, hx.move c.move.1 c.move.2, ?_⟩
  rw [← smul_realization_eq_realization_move _ ⟨_, hx⟩, hxy, h.carry]

open Finset Finsupp in
theorem eventually_F_one_has_embedding_transport {d : DigitVector p} (hd : d ≠ 0) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦ (D.B all).F 1
    (embedDigitVector u d) := by
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop d.support)] with i hdi
  refine ⟨⟨_, isSupported_stepFiltration (depends_on_iff_kernel_support.1
    (digit_linear_form_depends_on_prefix all hdi)), ?_⟩, fun u u' c ↦ ?_⟩
  · rw [show embedDigitVector all d = d from mapDomain_id]
    exact (F_one_eq_base_image D hd).symm
  · rw [smul_model_F_one_vector_action D _ (reindex_vector_ne_zero hd), c.basis_permutation_transport_vector hdi]

theorem eventually_H_one_has_embedding_transport {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) : ∀ᶠ i in atTop, HasInitialEmbeddingTransport i fun u ↦
    (D.B all).H 1 (embedDigitCovector u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i ht
  have hs := depends_on_iff_kernel_support.1 (initial_kernel_dependsOn_initial_coords (i := i) all φ)
  have he : embedDigitCovector all φ = φ := LinearMap.ext fun v ↦ by
    simpa only [show embedDigitVector all v = v from Finsupp.mapDomain_id] using
      embed_covector_apply_embed_vector all φ v
  refine ⟨⟨_, isSupported_negUnitStep hs, ?_⟩, fun u u' c ↦ ?_⟩
  · rw [he, D.H_one_eq_initial_kernel_box_complement all φ i ht hφ.1]
    exact realization_truncate_eq_box_complement hs
  · rw [smul_model_H_one_dual_action D _ (hφ.embedDigitCovector u), c.basis_permutation_transport_dual ht]

end Shukta.DigitFiltrations.DigitReplication
