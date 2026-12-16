module

public import DigitFiltration.Probability.SampleSpaces
import Filtration.Partition.EntropyInputs

/-! Constructs independent uniform variables and conditional samplers on fresh digit blocks and aligns uniform realizations by renaming. -/

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

private theorem modular_digit_coordinate_size {q} (hq : 2 ≤ q) k : AlphabetFamily.size (digitCoordinate q k) = q :=
  Nat.sub_add_cancel hq

namespace DigitProbabilityLemmas

theorem realizes_base_block_iff_ker_eq {J} {E : DigitSampleSpace → Γ} :
    (DigitBlock.replicatedSupport J).Is E ↔ Setoid.ker E = coordPartition J := Iff.rfl

theorem depends_on_of_realizes_base_block {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E) : DependsOn E
    (J : Set RichIndex) :=
  depends_on_iff_kernel_support.2 ((realizes_base_block_iff_ker_eq.1 h).ge)

open Fintype in
theorem uniform_of_realizes_block_of_card [Fintype Γ] {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E)
    (card : card (FiniteDigitAssignments J) = card Γ) : IsLocallyUniform E := by
  let f := E ∘ extendFromDenseImage J
  have hf : Function.Injective f := fun x y e ↦ by
    change Setoid.ker E _ _ at e
    rw [realizes_base_block_iff_ker_eq.1 h, ← ker_restrict_digit_coordinates] at e
    simpa only [Setoid.ker_def, restrict_digits_fill_eq] using e
  let e := Equiv.ofBijective f ((bijective_iff_injective_and_card f).2 ⟨hf, card⟩)
  exact (funext (apply_fill_restrict_of_depends_on (depends_on_of_realizes_base_block h))) ▸
    locally_uniform_comp_equiv (locally_uniform_restrict_digits J) e

theorem card_single_digit_assignments {q} (hq : 2 ≤ q) l : Fintype.card (FiniteDigitAssignments {digitCoordinate q l}) = q := by
  simp [modular_digit_coordinate_size hq]

end DigitProbabilityLemmas

open DigitProbabilityLemmas Finset in
/-- Every nonempty finite target has a uniform local realization on a block disjoint from any prescribed finite set. -/
theorem exists_fresh_uniform_block (Γ : Type) [Fintype Γ] [Nonempty Γ] I :
    ∃ (E : DigitSampleSpace → Γ) (J : Finset RichIndex), Disjoint I J ∧ IsLocallyUniform E ∧ (DigitBlock.replicatedSupport J).Is E := by
  have hq := Fintype.card_pos (α := Γ)
  obtain ⟨J, hIJ, hcard⟩ : ∃ J, Disjoint I J ∧ Fintype.card (FiniteDigitAssignments J) = Fintype.card Γ := by
    rcases Nat.lt_or_ge (Fintype.card Γ) 2 with h | h
    · exact ⟨∅, by simp, by simp; omega⟩
    · exact ⟨{digitCoordinate _ ((I.image Prod.snd).sup id + 1)}, disjoint_singleton_right.2 fun hm ↦
        Nat.not_succ_le_self _ (le_sup (f := id) (mem_image_of_mem Prod.snd hm)),
        card_single_digit_assignments h _⟩
  let e : FiniteDigitAssignments J ≃ Γ := Fintype.equivOfCardEq hcard
  exact ⟨_, J, hIJ, locally_uniform_comp_equiv (locally_uniform_restrict_digits J) e,
    Setoid.ext fun _ _ ↦ e.injective.eq_iff⟩

/-- Every nonempty finite target admits a uniform local variable independent of a prescribed local variable. -/
theorem exists_uniform_indep_of_local Γ [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Δ} (h : Loc Z) :
    ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  exact (exists_fresh_uniform_block Γ I).imp fun _ ⟨_, hIJ, hu, hB⟩ ↦
    ⟨hu, indep_of_disjoint_coordinate_support (DigitProbabilityLemmas.depends_on_of_realizes_base_block hB) hI hIJ.symm⟩

open DigitProbabilityLemmas Set in
theorem IsConditionallyIndependent.exists_renaming_of_fiber_card_eq {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h : IsConditionallyIndependent Z Z' E)
    (hE : IsDeterminedBy E Z)
    {I : Finset RichIndex} (hI : DependsOn Z (I : Set RichIndex)) : ∃ (g : DigitRenamingGroup) (I₁ : Finset RichIndex),
        Disjoint I I₁ ∧
      renameDigits g Z = Z ∧ IsDeterminedBy (renameDigits g Z') (commonRefinement E (restrictDigitCoordinates I₁)) := by
  classical
  obtain ⟨hZ, hZ', hLocE, hind⟩ := h
  have := hLocE.finite_range_of_finite_dependence.fintype
  obtain ⟨K, dZ', dE⟩ := exists_common_finite_support hZ' hLocE
  let f := E ∘ extendFromDenseImage K
  let v := Z' ∘ extendFromDenseImage K
  -- A uniform tuple provides one uniform draw from each fiber.
  have hf : ∀ e : range E, Nonempty {x // f x = e.1} :=
    fun ⟨_, ω, he⟩ ↦ ⟨⟨restrictDigitCoordinates K ω, (apply_fill_restrict_of_depends_on dE ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, hB⟩ := exists_fresh_uniform_block (∀ e : range E, {x // f x = e.1}) I
  let φ (e : range E) (ω : DigitSampleSpace) := v (T ω e).1
  let atSample (ω : DigitSampleSpace) : range E := ⟨E ω, ω, rfl⟩
  let Y ω := φ (atSample ω) ω
  have dφ e : DependsOn (φ e) (J : Set RichIndex) :=
    fun _ _ h ↦ congrArg (fun t ↦ v (t e).1) (depends_on_of_realizes_base_block hB h)
  have hφ (e : range E) z :
      uniformEventProb (fun ω ↦ φ e ω = z) * uniformEventProb (fun ω ↦ E ω = e) =
        uniformEventProb fun ω ↦ Z' ω = z ∧ E ω = e := by
    rw [event_prob_of_locally_uniform ((locally_uniform_pi_iff (E := fun e ω ↦ T ω e)).1 hT |>.1 e)
      (fun x ↦ v x.1 = z), prob_comp_eq_finite_uniform_prob dE (· = e.1),
      prob_comp_eq_finite_uniform_prob (depends_on_pair_same_set dZ' dE) (fun c ↦ c.1 = z ∧ c.2 = e.1)]
    have := hf e
    simp only [SharedLabelAssignment.uniformEventProb, ← Fintype.card_subtype]
    rw [Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ f x = e.1)
      (fun x ↦ v x = z)).trans (Equiv.subtypeEquivRight fun _ ↦ and_comm))]
    field_simp
    exact mul_comm ..
  have hY : IsDeterminedBy Y (commonRefinement E (restrictDigitCoordinates J)) := fun ω ω' h ↦
    (congrArg (φ · ω) (Subtype.ext (congrArg Prod.fst h) : atSample ω = atSample ω')).trans
      (depends_on_iff_kernel_support.1 (dφ _) (congrArg Prod.snd h))
  refine (exists_rename_pair_of_same_law (hZ.commonRefinement hZ')
    (hZ.commonRefinement ((hLocE.commonRefinement (local_restrict_digit_coordinates J)).local_of_determined_by hY))
    ?_).imp fun _ ⟨hg, hy⟩ ↦ ⟨J, hIJ, hg, hy ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨x, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · simp_all
  have hEx ω := hE ω x
  have hEq := hind (Z x) z (E x)
  rw [fin_prob_congr (fun ω ↦ and_congr_right fun h ↦ and_iff_left_of_imp fun _ ↦ hEx ω h),
    fin_prob_congr (fun ω ↦ and_iff_left_of_imp (hEx ω)), ← hφ (atSample x) z, ← mul_assoc,
    ← prob_inter_eq_mul_of_disjoint_support
      (fun _ _ h ↦ congrArg (· = Z x) (hI h)) (fun _ _ h ↦ congrArg (· = z) (dφ (atSample x) h)) hIJ] at hEq
  simp only [Prod.mk.injEq]
  rw [fin_prob_congr fun ω ↦ and_congr_right fun h ↦ Iff.of_eq
    (congrArg (fun a ↦ φ a ω = z) (Subtype.ext (hEx ω h) : atSample ω = atSample x))]
  exact mul_right_cancel₀ (uniform_event_prob_pos_of_mem (hLocE.comp (· = E x)) rfl).ne' hEq

namespace DigitProbabilityLemmas

theorem realizes_moved_digit_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) g : (B.move g).Is (renameDigits g Z) :=
  congrArg (ConstraintTerm.move g.1) h

theorem determined_on_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsDeterminedOnBlock Z) g : (B.move g).IsDeterminedOnBlock (renameDigits g Z) :=
  (ConstraintTerm.partition_move_le_iff g.1).2 h

theorem local_off_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsLocalOffBlock Z) g :
    (B.move g).IsLocalOffBlock (renameDigits g Z) :=
  ⟨Loc.renameDigits h.1 g, (ConstraintTerm.partition_move_le_iff g.1).2 h.2⟩

theorem move_block_inv_eq_base (B : DigitBlock) : B.move B.g⁻¹ = DigitBlock.replicatedSupport B.I := by
  simp [DigitBlock.move, DigitBlock.replicatedSupport]

theorem local_off_block_of_disjoint_support {I J : Finset RichIndex} (hd : Disjoint I J) {Z : DigitSampleSpace → Γ}
    (h : DependsOn Z (J : Set RichIndex)) :
    (DigitBlock.replicatedSupport I).IsLocalOffBlock Z :=
  ⟨⟨J, h⟩, (RenamingPerm.complCoord_le_coord_of_disjoint hd).trans (depends_on_iff_kernel_support.1 h)⟩

open Finset HasSpliceSupportBounds RenamingPerm in
theorem off_block_setoid_eq_inf_of_disjoint {I J : Finset RichIndex} (hd : Disjoint I J) : complCoordPartition I = coordPartition J ⊓ complCoordPartition (I ∪ J) := by
  refine le_antisymm (le_inf (complCoord_le_coord_of_disjoint hd) (complCoordPartition_mono subset_union_left)) ?_
  simpa only [union_sdiff_cancel_left hd] using (coord_diff_inf_compl_le (I := I) (I' := I ∪ J))

private theorem realizes_base_block_of_inverse_move {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : (DigitBlock.replicatedSupport B.I).Is
    (renameDigits B.g⁻¹ Z) :=
  move_block_inv_eq_base B ▸ realizes_moved_digit_block h B.g⁻¹

open Finset ConstraintTerm in
/-- Matches uniform variables realizing untransported blocks while carrying one outside-block equivalence relation to the other. -/
theorem exists_rename_uniform_coordinate_blocks [Fintype Γ] {I J : Finset RichIndex} (hd : Disjoint I J) {X Y : DigitSampleSpace → Γ}
    (hX : (DigitBlock.replicatedSupport I).Is X) (hY : (DigitBlock.replicatedSupport J).Is Y) (hFirstMarginalUniform : IsLocallyUniform X) (hSecondMarginalUniform : IsLocallyUniform Y) :
    ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (complCoordPartition J).move g.1 = complCoordPartition I := by
  have dX := depends_on_of_realizes_base_block hX
  have dY := depends_on_of_realizes_base_block hY
  have hl := same_law_of_locally_uniform hSecondMarginalUniform hFirstMarginalUniform
  obtain ⟨g, hg, e⟩ := conj (depends_on_pair_union dY dX)
    (union_comm I J ▸ depends_on_pair_union dX dY)
    (same_law_pair_of_indep (indep_of_disjoint_coordinate_support dY dX hd.symm)
      (indep_of_disjoint_coordinate_support dX dY hd) hl (fun a ↦ (hl a).symm))
  have eX : renameDigits g X = Y := congrArg (Prod.snd ∘ ·) e
  refine ⟨g, congrArg (Prod.fst ∘ ·) e, ?_⟩
  rw [off_block_setoid_eq_inf_of_disjoint hd.symm, partition_move_inf,
    ← realizes_base_block_iff_ker_eq.1 hX, ← ker_rename_digits, eX, realizes_base_block_iff_ker_eq.1 hY,
    hg.renaming_fixes_coord_and_compl.2, union_comm J I,
    ← off_block_setoid_eq_inf_of_disjoint hd]

/-- Matches uniform realizations of transported blocks by a renaming that also aligns their outside-block equivalence relations. -/
theorem exists_rename_uniform_digit_blocks [Fintype Γ] {B B' : DigitBlock} {X Y : DigitSampleSpace → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (hFirstMarginalUniform : IsLocallyUniform X)
    (hSecondMarginalUniform : IsLocallyUniform Y) : ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (B'.move g).offBlockSetoid = B.offBlockSetoid := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, K, hK, hUniformWitness, hE⟩ := exists_fresh_uniform_block Γ (B.I ∪ B'.I)
  obtain ⟨g1, e1, c1⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).2.symm
    hE (realizes_base_block_of_inverse_move hY) hUniformWitness (hSecondMarginalUniform.renameDigits B'.g⁻¹)
  obtain ⟨g2, e2, c2⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).1
    (realizes_base_block_of_inverse_move hX) hE (hFirstMarginalUniform.renameDigits B.g⁻¹) hUniformWitness
  refine ⟨B.g * g2 * g1 * B'.g⁻¹, ?_, ?_⟩
  · simp [rename_digits_mul, e1, e2, rename_digits_mul_inv_cancel]
  · simp only [DigitBlock.move, DigitBlock.offBlockSetoid, inv_mul_cancel_right,
      Subgroup.coe_mul, ConstraintTerm.move_mul, c1, c2]

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J := by
  ext
  simp [Setoid.inf_iff_and, HasSpliceSupportBounds.coordPartition_iff, Finset.mem_union, or_imp, forall_and]

end DigitProbabilityLemmas

open DigitProbabilityLemmas DigitBlock in
theorem Indep.exists_lift_of_slice_tuple_mem_up {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (h : Indep Z Z') : ∃ B : DigitBlock, B.IsDeterminedOnBlock Z ∧ B.IsLocalOffBlock Z' := by
  obtain ⟨I1, h1⟩ := h.1
  obtain ⟨g2, I2, hI, h2⟩ := exists_rename_to_disjoint_support h.2.1 I1
  have hi := indep_of_disjoint_coordinate_support h1 h2 hI
  obtain ⟨g, e1, e2⟩ := exists_rename_pair_of_same_law (hi.1.commonRefinement hi.2.1) (h.1.commonRefinement h.2.1)
    (same_law_pair_of_indep hi h (fun _ ↦ rfl) (same_law_rename_digits h.2.1 g2))
  exact ⟨move g (replicatedSupport I1), e1 ▸ determined_on_moved_block (B := replicatedSupport I1) (depends_on_iff_kernel_support.1 h1) g,
    e2 ▸ local_off_moved_block (local_off_block_of_disjoint_support hI h2) g⟩

open DigitProbabilityLemmas in
theorem IsLocallyUniform.exists_lift_of_slice_tuple_mem_up [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z) :
    ∃ B : DigitBlock, B.Is E ∧ B.IsLocalOffBlock Z := by
  obtain ⟨I, hI⟩ := h.2.1
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨F, J, hIJ, hu, hF⟩ := exists_fresh_uniform_block Γ I
  have hi := indep_of_disjoint_coordinate_support (depends_on_of_realizes_base_block hF) hI hIJ.symm
  obtain ⟨g, e1, e2⟩ := exists_rename_pair_of_same_law (hi.1.commonRefinement hi.2.1) (h.1.commonRefinement h.2.1)
    (same_law_pair_of_indep hi h (same_law_of_locally_uniform hu hE) fun _ ↦ rfl)
  exact ⟨DigitBlock.move g (DigitBlock.replicatedSupport J), e1 ▸ realizes_moved_digit_block hF g,
    e2 ▸ local_off_moved_block (local_off_block_of_disjoint_support hIJ.symm hI) g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.exists_matrix_splitting_of_exactness [Fintype Γ] [Fintype Δ] {B : DigitBlock} {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ}
    (h : B.Is (commonRefinement E E'))
    (hu : IsLocallyUniform (commonRefinement E E')) : ∃ B₁ B₂, B.IsSplitCodimOne B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨E1, J1, -, u1, h1⟩ := exists_fresh_uniform_block Γ ∅
  obtain ⟨E2, J2, hd, u2, h2⟩ := exists_fresh_uniform_block Δ J1
  have h1₂ : (DigitBlock.replicatedSupport (J1 ∪ J2)).Is (commonRefinement E1 E2) := by
    rw [realizes_base_block_iff_ker_eq, coordinate_setoid_union_eq_inf,
      ← realizes_base_block_iff_ker_eq.1 h1, ← realizes_base_block_iff_ker_eq.1 h2]
    exact Setoid.ext fun _ _ ↦ Prod.ext_iff
  obtain ⟨g, e, c⟩ := exists_rename_uniform_digit_blocks h h1₂ hu (locally_uniform_pair_iff.2 ⟨u1, u2, indep_of_disjoint_coordinate_support
    (depends_on_of_realizes_base_block h1) (depends_on_of_realizes_base_block h2) hd⟩)
  have e1 : renameDigits g E1 = E := congrArg (Prod.fst ∘ ·) e
  have e2 : renameDigits g E2 = E' := congrArg (Prod.snd ∘ ·) e
  exact ⟨_, _, ⟨g * 1, J1, J2, hd, rfl, rfl, rfl, rfl,
    h ▸ e ▸ realizes_moved_digit_block h1₂ g, c.symm⟩,
    e1 ▸ realizes_moved_digit_block h1 g, e2 ▸ realizes_moved_digit_block h2 g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.Is.localExpansion {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : Loc Z := by
  rw [← rename_digits_mul_inv_cancel B.g Z]
  exact Loc.renameDigits ⟨B.I, depends_on_of_realizes_base_block (realizes_base_block_of_inverse_move h)⟩ B.g

open DigitProbabilityLemmas HasSpliceSupportBounds in
private theorem modular_digit_tuple_realizes_block {q : ℕ} (hq : 2 ≤ q) {σ} [Fintype σ] (i : σ → ℕ) :
    (DigitBlock.replicatedSupport (Finset.univ.image fun α ↦ digitCoordinate q (i α))).Is fun ω α ↦ tensorFunctional q (i α) ω := by
  refine realizes_base_block_iff_ker_eq.2 (Setoid.ext fun _ _ ↦ ?_)
  simp [Setoid.ker_def, coordPartition_iff, funext_iff, tensorFunctional, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (modular_digit_coordinate_size hq _)), Fin.val_inj]

open DigitProbabilityLemmas in
theorem modular_digit_realizes_singleton_block {q} (hq : 2 ≤ q) l : (DigitBlock.replicatedSupport {digitCoordinate q l}).Is (tensorFunctional q l) := by
  refine realizes_base_block_iff_ker_eq.2 (Setoid.ext fun ω ω' ↦ ?_)
  have h := realizes_base_block_iff_ker_eq.1 (modular_digit_tuple_realizes_block hq (fun _ : Unit ↦ l))
  rw [Finset.image_const Finset.univ_nonempty] at h
  simpa [Setoid.ker_def, funext_iff] using Setoid.ext_iff.1 h ω ω'

theorem uniform_of_distinct_digit_coordinates {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ tensorFunctional q (i α) ω := by
  refine DigitProbabilityLemmas.uniform_of_realizes_block_of_card (modular_digit_tuple_realizes_block hq i) ?_
  simp only [Fintype.card_pi, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ AlphabetFamily.size,
    Finset.prod_image (g := fun α ↦ digitCoordinate q (i α)) fun _ _ _ _ h ↦ i.injective (congrArg Prod.snd h)]
  simp [modular_digit_coordinate_size hq]

open DigitBlock in
/-- Realizes a uniform modular tuple by renaming distinct digit coordinates and matches the given outside-block equivalence relation. -/
theorem DigitBlock.exists_rename_modular_digits_to_block {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : DigitBlock}
    {E : σ → DigitSampleSpace → ZMod q} (hB : B.Is fun ω α ↦ E α ω) (hE : IsLocallyUniform fun ω α ↦ E α ω) (i : σ ↪ ℕ) :
    ∃ g : DigitRenamingGroup, (∀ α, renameDigits g (tensorFunctional q (i α)) = E α) ∧
      (mk g (Finset.univ.image fun α ↦ digitCoordinate q (i α))).offBlockSetoid = B.offBlockSetoid := by
  exact (DigitProbabilityLemmas.exists_rename_uniform_digit_blocks hB (modular_digit_tuple_realizes_block hq i) hE
    (uniform_of_distinct_digit_coordinates hq i)).imp fun _ ⟨hg, hcov⟩ ↦
    ⟨fun α ↦ congrArg (fun f ω ↦ f ω α) hg, hcov⟩

end Shukta.DigitFiltrations
