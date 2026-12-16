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

namespace DigitProbabilityLemmas

theorem realizes_base_block_iff_ker_eq {J} {E : DigitSampleSpace → Γ} :
    (DigitBlock.replicatedSupport J).Is E ↔ Setoid.ker E = coordPartition J := Iff.rfl

theorem depends_on_of_realizes_base_block {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E) : DependsOn E
    (J : Set RichIndex) := by
  intro x y hxy
  have hKernelCondition : (coordPartition J) x y := funext fun n : J ↦ hxy n n.2
  rwa [← realizes_base_block_iff_ker_eq.mp h] at hKernelCondition

open Fintype in
theorem uniform_of_realizes_block_of_card [Fintype Γ] {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E)
    (card : card (FiniteDigitAssignments J) = card Γ) : IsLocallyUniform E := by
  let f : FiniteDigitAssignments J → Γ := fun x ↦ E (extendFromDenseImage J x)
  have hf : Function.Injective f := fun x y hxy ↦ by
    have hCoordinateCompatibility : restrictDigitCoordinates J (extendFromDenseImage J x) = restrictDigitCoordinates J (extendFromDenseImage J y) := (realizes_base_block_iff_ker_eq.mp h ▸ hxy : coordPartition J _ _)
    rwa [restrict_digits_fill_eq, restrict_digits_fill_eq] at hCoordinateCompatibility
  let e := Equiv.ofBijective f ((bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have hCoordinateRepresentation := funext fun ω ↦ (apply_fill_restrict_of_depends_on (depends_on_of_realizes_base_block h) ω).symm
  exact hCoordinateRepresentation ▸ locally_uniform_comp_equiv (locally_uniform_restrict_digits J) e

theorem card_single_digit_assignments {q} (hq : 2 ≤ q) l : Fintype.card (FiniteDigitAssignments {digitCoordinate q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

open Finset in
/-- A fresh finite coordinate block can realize any positive number of assignments. -/
theorem exists_disjoint_block_of_card I {q} (hq : 0 < q) :
    ∃ J : Finset RichIndex, Disjoint I J ∧ Fintype.card (FiniteDigitAssignments J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{digitCoordinate q ((I.image Prod.snd).sup id + 1)}, disjoint_singleton_right.mpr fun hmem ↦
      Nat.not_succ_le_self _ (le_sup (f := id) (mem_image_of_mem Prod.snd hmem)),
      card_single_digit_assignments h _⟩

end DigitProbabilityLemmas

open DigitProbabilityLemmas in
/-- Every nonempty finite target has a uniform local realization on a block disjoint from any prescribed finite set. -/
theorem exists_fresh_uniform_block (Γ : Type) [Fintype Γ] [Nonempty Γ] I :
    ∃ (E : DigitSampleSpace → Γ) (J : Finset RichIndex), Disjoint I J ∧ IsLocallyUniform E ∧ (DigitBlock.replicatedSupport J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := exists_disjoint_block_of_card I (Fintype.card_pos (α := Γ))
  let e : FiniteDigitAssignments J ≃ Γ := Fintype.equivOfCardEq hcard
  have his :=
    realizes_base_block_iff_ker_eq.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, uniform_of_realizes_block_of_card his hcard, his⟩

/-- Every nonempty finite target admits a uniform local variable independent of a prescribed local variable. -/
theorem exists_uniform_indep_of_local Γ [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Δ} (h : Loc Z) :
    ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := exists_fresh_uniform_block Γ I
  exact ⟨E, hunif, indep_of_disjoint_coordinate_support (DigitProbabilityLemmas.depends_on_of_realizes_base_block his) hI hIJ.symm⟩

namespace DigitProbabilityLemmas

open Fintype in
theorem finite_subtype_prob_mul_prob_eq_inter {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    SharedLabelAssignment.uniformEventProb (fun x : {x // p x} ↦ q x) * SharedLabelAssignment.uniformEventProb p = SharedLabelAssignment.uniformEventProb fun x ↦ q x ∧ p x := by
  classical
  have hpos := (card_pos (α := { x // p x })).ne'
  unfold SharedLabelAssignment.uniformEventProb
  rw [← card_subtype, ← card_subtype, ← card_subtype,
    card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm))]
  field_simp

private theorem sampler_prob_comp_eq_finite_uniform_prob {Z : DigitSampleSpace → Δ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex))
    (P : Δ → Prop) :
    uniformEventProb (fun ω ↦ P (Z ω)) = SharedLabelAssignment.uniformEventProb fun x : FiniteDigitAssignments I ↦ P (Z (extendFromDenseImage I x)) := by
  rw [event_prob_eq_finite_coordinate_prob fun ω ω' hh ↦ congrArg P (h hh)]; unfold cylProb; congr 1

private theorem ker_subtype_restrict_iff {p : RichIndex → Prop} {ω ω'} :
    Setoid.ker (fun (ω : DigitSampleSpace) (n : {n // p n}) ↦ ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn ↦ h ⟨n, hn⟩, fun h n ↦ h n n.2⟩)

/-- Realizes each conditional law on a shared finite coordinate block disjoint from a prescribed set. -/
theorem exists_fresh_conditional_sampler {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h' : Loc Z') (hE : Loc E) I :
    ∃ (φ : Set.range E → DigitSampleSpace → Δ) (J : Finset RichIndex), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set RichIndex)) ∧
      ∀ e z, uniformEventProb (fun ω ↦ φ e ω = z) * uniformEventProb (fun ω ↦ E ω = e) = uniformEventProb fun ω ↦ Z' ω = z ∧ E ω = e := by
  classical
  have := (Loc.finite_range_of_finite_dependence hE).fintype
  obtain ⟨K, hK⟩ := Loc.commonRefinement h' hE
  have hConditioningVariableSupport : DependsOn E (K : Set RichIndex) := fun _ _ h ↦ congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : FiniteDigitAssignments K // E (extendFromDenseImage K x) = e} :=
    fun ⟨_, ω, he⟩ ↦ ⟨⟨restrictDigitCoordinates K ω, (apply_fill_restrict_of_depends_on hConditioningVariableSupport ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, hBlockRealization⟩ := exists_fresh_uniform_block
    ((e : Set.range E) → {x : FiniteDigitAssignments K // E (extendFromDenseImage K x) = e}) I
  refine ⟨fun e ω ↦ Z' (extendFromDenseImage K (T ω e).1), J, hIJ, fun e ω ω' h ↦ congrArg
    (fun t ↦ Z' (extendFromDenseImage K (t e).1)) (depends_on_of_realizes_base_block hBlockRealization h), fun e z ↦ ?_⟩
  rw [event_prob_of_locally_uniform (((locally_uniform_pi_iff (E := fun α ω ↦ T ω α)).1 hT).1 e)
      (fun x ↦ Z' (extendFromDenseImage K x.1) = z),
    sampler_prob_comp_eq_finite_uniform_prob hConditioningVariableSupport (· = e.1), sampler_prob_comp_eq_finite_uniform_prob (Z := commonRefinement Z' E) hK (fun c ↦ c.1 = z ∧ c.2 = e.1)]
  convert finite_subtype_prob_mul_prob_eq_inter (fun x ↦ E (extendFromDenseImage K x) = e.1) (fun x ↦ Z' (extendFromDenseImage K x) = z) using 2

end DigitProbabilityLemmas

open DigitProbabilityLemmas Set in
theorem IsConditionallyIndependent.exists_renaming_of_fiber_card_eq {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h : IsConditionallyIndependent Z Z' E)
    (hE : IsDeterminedBy E Z)
    {I : Finset RichIndex} (hI : DependsOn Z (I : Set RichIndex)) : ∃ (g : DigitRenamingGroup) (I₁ : Finset RichIndex),
        Disjoint I I₁ ∧
      renameDigits g Z = Z ∧ IsDeterminedBy (renameDigits g Z') (commonRefinement E (restrictDigitCoordinates I₁)) := by
  obtain ⟨integerNodeProjectiveConv, hZ', hPointwiseCompatibility, hCoefficientCondition⟩ := h
  obtain ⟨φ, J, hIJ, hConditionalSampleSupport, hφ⟩ := exists_fresh_conditional_sampler hZ' hPointwiseCompatibility I
  let Y : DigitSampleSpace → Δ := fun ω ↦ φ ⟨E ω, ω, rfl⟩ ω
  have hY : IsDeterminedBy Y (commonRefinement E (restrictDigitCoordinates J)) := fun ω ω' h ↦ by
    have he : (⟨E ω, ω, rfl⟩ : range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (hConditionalSampleSupport _ fun n hn ↦ congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices hMeasureSliceBounds : HasSameLaw (commonRefinement Z Z') (commonRefinement Z Y) by
    obtain ⟨g, hg, hg'⟩ := exists_rename_pair_of_same_law (Loc.commonRefinement integerNodeProjectiveConv hZ')
      (Loc.commonRefinement integerNodeProjectiveConv (Loc.local_of_determined_by (Loc.commonRefinement hPointwiseCompatibility (local_restrict_digit_coordinates J)) hY)) hMeasureSliceBounds
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨samplePoint, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [digit_prob_eq_zero_of_false fun ω h ↦ ha ⟨ω, congrArg Prod.fst h⟩,
      digit_prob_eq_zero_of_false fun ω h ↦ ha ⟨ω, congrArg Prod.fst h⟩]
  set e : range E := ⟨E samplePoint, samplePoint, rfl⟩
  have hRepresentationOnFiber :=
    fun ω h ↦ congrArg (φ · ω) (Subtype.ext (hE ω samplePoint h) : (⟨E ω, ω, rfl⟩ : range E) = e)
  have hleft : (uniformEventProb fun ω ↦ commonRefinement Z Z' ω = (Z samplePoint, z)) =
      uniformEventProb fun ω ↦ Z ω = Z samplePoint ∧ Z' ω = z ∧ E ω = E samplePoint := fin_prob_congr fun ω ↦
    ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω samplePoint (congrArg Prod.fst h)⟩,
      fun h ↦ Prod.ext h.1 h.2.1⟩
  have hright : (uniformEventProb fun ω ↦ commonRefinement Z Y ω = (Z samplePoint, z)) =
      (uniformEventProb fun ω ↦ Z ω = Z samplePoint) * uniformEventProb fun ω ↦ φ e ω = z := by
    rw [← prob_inter_eq_mul_of_disjoint_support (A := fun ω ↦ Z ω = Z samplePoint)
      (fun ω ω' h ↦ congrArg (· = Z samplePoint) (hI h)) (fun ω ω' h ↦ congrArg (· = z) (hConditionalSampleSupport _ h)) hIJ]
    exact fin_prob_congr fun ω ↦ ⟨fun h ↦ ⟨congrArg Prod.fst h,
      (hRepresentationOnFiber ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h ↦ Prod.ext h.1 ((hRepresentationOnFiber ω h.1).trans h.2)⟩
  have hFiberIntersectionProb :=
    fin_prob_congr fun ω ↦ ⟨fun h ↦ ⟨h, hE ω samplePoint h⟩, And.left⟩
  rw [hleft, hright, hFiberIntersectionProb]
  refine mul_right_cancel₀ (?_ : 0 < uniformEventProb fun ω ↦ E ω = E samplePoint).ne' ?_
  · exact uniform_event_prob_pos_of_mem (Loc.comp hPointwiseCompatibility (· = E samplePoint)) rfl
  rw [hCoefficientCondition, ← hφ e z, mul_assoc]

namespace DigitProbabilityLemmas

theorem realizes_moved_digit_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) g : (B.move g).Is (renameDigits g Z) :=
  (ker_rename_digits g Z).trans (congrArg _ h)

theorem determined_on_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsDeterminedOnBlock Z) g : (B.move g).IsDeterminedOnBlock (renameDigits g Z) :=
  ((ConstraintTerm.partition_move_le_iff g.1).2 h).trans_eq (ker_rename_digits g Z).symm

theorem local_off_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsLocalOffBlock Z) g :
    (B.move g).IsLocalOffBlock (renameDigits g Z) :=
  ⟨Loc.renameDigits h.1 g, ((ConstraintTerm.partition_move_le_iff g.1).2 h.2).trans_eq (ker_rename_digits g Z).symm⟩

theorem move_block_inv_eq_base (B : DigitBlock) : B.move B.g⁻¹ = DigitBlock.replicatedSupport B.I :=
  congrArg (fun g ↦ (⟨g, B.I⟩ : DigitBlock)) (inv_mul_cancel B.g)

theorem local_off_block_of_disjoint_support {I J : Finset RichIndex} (hd : Disjoint I J) {Z : DigitSampleSpace → Γ}
    (h : DependsOn Z (J : Set RichIndex)) :
    (DigitBlock.replicatedSupport I).IsLocalOffBlock Z :=
  ⟨⟨J, h⟩, fun {_ _} h' ↦ Setoid.ker_def.2 (h fun n hn ↦
    ker_subtype_restrict_iff.1 h' n (Finset.disjoint_right.1 hd hn))⟩

open Finset in
theorem off_block_setoid_eq_inf_of_disjoint {I J : Finset RichIndex} (hd : Disjoint I J) : complCoordPartition I = coordPartition J ⊓ complCoordPartition (I ∪ J) := by
  ext ω ω'
  unfold complCoordPartition coordPartition
  rw [Setoid.inf_iff_and, ker_subtype_restrict_iff, ker_subtype_restrict_iff, ker_subtype_restrict_iff]
  refine ⟨fun h ↦ ⟨fun n hn ↦ h n (disjoint_right.1 hd hn),
    fun n hn ↦ h n fun hI ↦ hn (mem_union_left J hI)⟩, fun ⟨shift_scale_tendsto_atTop, hIJ'⟩ n hn ↦ ?_⟩
  exact if hIndexInMovedBlock : n ∈ J then shift_scale_tendsto_atTop n hIndexInMovedBlock else hIJ' n (notMem_union.2 ⟨hn, hIndexInMovedBlock⟩)

private theorem nonempty_target_of_digit_variable {Γ : Type} (Z : DigitSampleSpace → Γ) : Nonempty Γ :=
  ⟨Z fun n ↦ ⟨0, lt_of_lt_of_le two_pos (AlphabetFamily.two_le n)⟩⟩

private theorem rename_off_block_setoid_eq {g : Equiv.Perm DigitSampleSpace} {K} (hg : Renaming g K) :
    ConstraintTerm.move g (complCoordPartition K) = complCoordPartition K := by
  have e ω : complCoordPartition K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' ↦ ⟨fun h ↦ ((e ω).trans h).trans ((complCoordPartition K).symm' (e ω')),
    fun h ↦ ((complCoordPartition K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem realizes_base_block_of_inverse_move {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : (DigitBlock.replicatedSupport B.I).Is
    (renameDigits B.g⁻¹ Z) := by
  simpa [move_block_inv_eq_base] using realizes_moved_digit_block h B.g⁻¹

open Finset ConstraintTerm in
/-- Matches uniform variables realizing untransported blocks while carrying one outside-block equivalence relation to the other. -/
theorem exists_rename_uniform_coordinate_blocks [Fintype Γ] {I J : Finset RichIndex} (hd : Disjoint I J) {X Y : DigitSampleSpace → Γ}
    (hX : (DigitBlock.replicatedSupport I).Is X) (hY : (DigitBlock.replicatedSupport J).Is Y) (hFirstMarginalUniform : IsLocallyUniform X) (hSecondMarginalUniform : IsLocallyUniform Y) :
    ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (complCoordPartition J).move g.1 = complCoordPartition I := by
  obtain ⟨dX, hSecondSupportComparison⟩ := And.intro (depends_on_of_realizes_base_block hX) (depends_on_of_realizes_base_block hY)
  obtain ⟨g, hg, e⟩ := conj (depends_on_pair_union hSecondSupportComparison dX)
    ((depends_on_pair_union dX hSecondSupportComparison).mono (coe_subset.2 (union_comm I J).le))
    (same_law_pair_of_indep (indep_of_disjoint_coordinate_support hSecondSupportComparison dX hd.symm) (indep_of_disjoint_coordinate_support dX hSecondSupportComparison hd)
      (same_law_of_locally_uniform hSecondMarginalUniform hFirstMarginalUniform) (same_law_of_locally_uniform hFirstMarginalUniform hSecondMarginalUniform))
  have comparisonComponent : renameDigits g X = Y := funext fun ω ↦ congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω ↦ congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [off_block_setoid_eq_inf_of_disjoint hd.symm, show ∀ A B : ConstraintTerm RichIndex, move (↑g) (A ⊓ B) =
    move ↑g A ⊓ move ↑g B from fun _ _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl,
    ← realizes_base_block_iff_ker_eq.1 hX, ← ker_rename_digits, comparisonComponent, realizes_base_block_iff_ker_eq.1 hY, rename_off_block_setoid_eq hg, union_comm J I,
    ← off_block_setoid_eq_inf_of_disjoint hd]

/-- Matches uniform realizations of transported blocks by a renaming that also aligns their outside-block equivalence relations. -/
theorem exists_rename_uniform_digit_blocks [Fintype Γ] {B B' : DigitBlock} {X Y : DigitSampleSpace → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (hFirstMarginalUniform : IsLocallyUniform X)
    (hSecondMarginalUniform : IsLocallyUniform Y) : ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (B'.move g).offBlockSetoid = B.offBlockSetoid := by
  have := nonempty_target_of_digit_variable X
  obtain ⟨E, K, hK, hUniformWitness, hE⟩ := exists_fresh_uniform_block Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).2.symm
    hE (realizes_base_block_of_inverse_move hY) hUniformWitness (IsLocallyUniform.renameDigits hSecondMarginalUniform B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).1
    (realizes_base_block_of_inverse_move hX) hE (IsLocallyUniform.renameDigits hFirstMarginalUniform B.g⁻¹) hUniformWitness
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [rename_digits_mul, e₁, e₂, rename_digits_mul_inv_cancel]
  · change ConstraintTerm.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (complCoordPartition B'.I) = ConstraintTerm.move (↑B.g) (complCoordPartition B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J := by
  ext ω ω'
  unfold coordPartition
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end DigitProbabilityLemmas

open DigitProbabilityLemmas DigitBlock in
theorem Indep.exists_lift_of_slice_tuple_mem_up {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (h : Indep Z Z') : ∃ B : DigitBlock, B.IsDeterminedOnBlock Z ∧ B.IsLocalOffBlock Z' := by
  obtain ⟨integerNodeProjectiveConv, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := exists_rename_to_disjoint_support integerNodeProjectiveConv ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := exists_rename_to_disjoint_support hZ' I₁
  have hi := indep_of_disjoint_coordinate_support h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := exists_rename_pair_of_same_law (Loc.commonRefinement hi.1 hi.2.1) (Loc.commonRefinement integerNodeProjectiveConv hZ')
    (same_law_pair_of_indep hi h (same_law_rename_digits integerNodeProjectiveConv g₁)
      (same_law_rename_digits hZ' g₂))
  have hDeterminedOnWitnessBlock : (replicatedSupport I₁).IsDeterminedOnBlock (DigitFiltrations.renameDigits g₁ Z) := fun _ _ hω ↦ h₁ fun i hi ↦
      congrFun hω ⟨i, hi⟩
  exact ⟨move g (replicatedSupport I₁), e₁ ▸ determined_on_moved_block hDeterminedOnWitnessBlock g,
    e₂ ▸ local_off_moved_block (local_off_block_of_disjoint_support hI h₂) g⟩

open DigitProbabilityLemmas in
theorem IsLocallyUniform.exists_lift_of_slice_tuple_mem_up [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z) :
    ∃ B : DigitBlock, B.Is E ∧ B.IsLocalOffBlock Z := by
  obtain ⟨hFirstVariableLocal, ⟨I, hI⟩, -⟩ := id h
  have := nonempty_target_of_digit_variable E
  obtain ⟨E₀, J, hIJ, hAuxiliaryUniform, shift_scale_tendsto_atTop⟩ := exists_fresh_uniform_block Γ I
  have hComparisonVariableSupport := depends_on_of_realizes_base_block shift_scale_tendsto_atTop
  obtain ⟨g, e₁, e₂⟩ := exists_rename_pair_of_same_law (Loc.commonRefinement ⟨J, hComparisonVariableSupport⟩ ⟨I, hI⟩) (Loc.commonRefinement hFirstVariableLocal ⟨I, hI⟩)
    (same_law_pair_of_indep (indep_of_disjoint_coordinate_support hComparisonVariableSupport hI hIJ.symm) h
      (same_law_of_locally_uniform hAuxiliaryUniform hE) fun _ ↦ rfl)
  exact ⟨DigitBlock.move g (DigitBlock.replicatedSupport J), e₁ ▸ realizes_moved_digit_block shift_scale_tendsto_atTop g,
    e₂ ▸ local_off_moved_block (local_off_block_of_disjoint_support hIJ.symm hI) g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.exists_matrix_splitting_of_exactness [Fintype Γ] [Fintype Δ] {B : DigitBlock} {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ}
    (h : B.Is (commonRefinement E E'))
    (hu : IsLocallyUniform (commonRefinement E E')) : ∃ B₁ B₂, B.IsSplitCodimOne B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨nonempty_target_of_digit_variable E, nonempty_target_of_digit_variable E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := exists_fresh_uniform_block Γ ∅
  obtain ⟨E₂, J₂, shift_scale_tendsto_atTop, secondTableWidth, h₂⟩ := exists_fresh_uniform_block Δ J₁
  have h₁₂ : (DigitBlock.replicatedSupport (J₁ ∪ J₂)).Is (commonRefinement E₁ E₂) := by
    rw [realizes_base_block_iff_ker_eq, coordinate_setoid_union_eq_inf,
      ← realizes_base_block_iff_ker_eq.1 h₁, ← realizes_base_block_iff_ker_eq.1 h₂]
    exact Setoid.ext fun _ _ ↦ Prod.ext_iff
  have u₁₂ := locally_uniform_pair_iff.2 ⟨u₁, secondTableWidth, indep_of_disjoint_coordinate_support
    (depends_on_of_realizes_base_block h₁) (depends_on_of_realizes_base_block h₂) shift_scale_tendsto_atTop⟩
  obtain ⟨g, e, c⟩ := exists_rename_uniform_digit_blocks h h₁₂ hu u₁₂
  have e₁ : renameDigits g E₁ = E := funext fun ω ↦ congrArg Prod.fst (congrFun e ω)
  have e₂ : renameDigits g E₂ = E' := funext fun ω ↦ congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, shift_scale_tendsto_atTop, rfl, rfl, rfl, rfl,
    h ▸ e ▸ realizes_moved_digit_block h₁₂ g, c.symm⟩,
    e₁ ▸ realizes_moved_digit_block h₁ g, e₂ ▸ realizes_moved_digit_block h₂ g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.Is.localExpansion {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : Loc Z := by
  rw [← rename_digits_mul_inv_cancel B.g Z]
  exact Loc.renameDigits ⟨B.I, depends_on_of_realizes_base_block (realizes_base_block_of_inverse_move h)⟩ B.g

private theorem modular_digit_coordinate_size {q} (hq : 2 ≤ q) k : AlphabetFamily.size (digitCoordinate q k) = q :=
  show q - 2 + 2 = q by omega

theorem modular_digit_realizes_singleton_block {q} (hq : 2 ≤ q) l : (DigitBlock.replicatedSupport {digitCoordinate q l}).Is (tensorFunctional q l) := by
  refine DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (Setoid.ext fun ω ω' ↦ ?_)
  unfold coordPartition
  simp [tensorFunctional, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (modular_digit_coordinate_size hq _)), Fin.val_inj]

private theorem modular_digit_tuple_realizes_block {q : ℕ} (hq : 2 ≤ q) {σ} [Fintype σ] (i : σ ↪ ℕ) :
    (DigitBlock.replicatedSupport (Finset.univ.image fun α ↦ digitCoordinate q (i α))).Is fun ω α ↦ tensorFunctional q (i α) ω := by
  refine DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (Setoid.ext fun ω ω' ↦ ?_)
  unfold coordPartition
  simp [tensorFunctional, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (modular_digit_coordinate_size hq _)), Fin.val_inj]

theorem uniform_of_distinct_digit_coordinates {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ tensorFunctional q (i α) ω := by
  refine DigitProbabilityLemmas.uniform_of_realizes_block_of_card (modular_digit_tuple_realizes_block hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ AlphabetFamily.size,
    Finset.prod_image (g := fun α ↦ digitCoordinate q (i α)) fun _ _ _ _ h ↦ i.injective (Prod.mk.inj h).2]
  simp [modular_digit_coordinate_size hq]

open DigitBlock in
/-- Realizes a uniform modular tuple by renaming distinct digit coordinates and matches the given outside-block equivalence relation. -/
theorem DigitBlock.exists_rename_modular_digits_to_block {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : DigitBlock}
    {E : σ → DigitSampleSpace → ZMod q} (hB : B.Is fun ω α ↦ E α ω) (hE : IsLocallyUniform fun ω α ↦ E α ω) (i : σ ↪ ℕ) :
    ∃ g : DigitRenamingGroup, (∀ α, renameDigits g (tensorFunctional q (i α)) = E α) ∧
      (mk g (Finset.univ.image fun α ↦ digitCoordinate q (i α))).offBlockSetoid = B.offBlockSetoid := by
  obtain ⟨g, hg, hcov⟩ := DigitProbabilityLemmas.exists_rename_uniform_digit_blocks hB (modular_digit_tuple_realizes_block hq i) hE
      (uniform_of_distinct_digit_coordinates hq i)
  exact ⟨g, fun α ↦ funext fun ω ↦ congrFun (congrFun hg ω) α, by
      simpa [move, replicatedSupport] using hcov⟩

end Shukta.DigitFiltrations
