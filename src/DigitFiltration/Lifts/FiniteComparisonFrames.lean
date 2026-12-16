module

public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Shears.MatchedEmbeddings
import DigitFiltration.Equivariance.RayEquivalence
public import DigitFiltration.Shears.CarrylessComparison
import Filtration.Geometry.CatZeroSpaces
import DigitFiltration.Probability.StabilizerGeometry
import DigitFiltration.Profiles.GaussianMomentBoundsPart2

/-! Builds finite digit comparison frames and uses complements, swaps, and shears to compare residue sums with carryless sums. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.FiniteDigitModels
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}
section
variable {j : ℕ}

theorem joint_uniform_of_unit_pair_matrix {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : DigitSampleSpace → R} (h : IsLocallyUniform (commonRefinement E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    IsLocallyUniform (commonRefinement (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) := by
  convert uniform_comp_bijective h (f := fun x ↦ (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e ↦ by
      simpa [Prod.ext_iff] using Matrix.mulVec_injective_of_isUnit hg (funext (Fin.forall_fin_two.2 (Prod.ext_iff.1 e)))) using 1
  funext ω
  simp [windowLogLinearForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
section FiltrationSplitting
variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))}
/-- For a uniform pair, weighted filtrations transformed by a unit matrix are relatively equivalent to their carryless models using the reduced matrix. -/
theorem pair_matrix_equiv_residue_digit_model (hp : 3 ≤ p) (h : IsLocallyUniform (commonRefinement E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i)) :
    IsReductionCompatible (truncationSumFiltration W (j + 1) E₁ ⊞₂ truncationSumFiltration W (j + 1) E₂)
      (weightedDigitFiltration D (j + 1) γ (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ weightedDigitFiltration D (j + 1) γ' (windowLogLinearForm (g 1) ![E₁, E₂]))
      (weightedDigitFiltration D (j + 1) γ (carrylessLinearPairCombination (zmodBaseDigit p 0 (g 0 0)) (zmodBaseDigit p 0 (g 0 1)) E₁ E₂) ⊞₂
        weightedDigitFiltration D (j + 1) γ' (carrylessLinearPairCombination (zmodBaseDigit p 0 (g 1 0)) (zmodBaseDigit p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := locally_uniform_pair_iff.1 (joint_uniform_of_unit_pair_matrix h hg)
  have := substitutionPullback (D := D) (uniform_two_component_function h) g hg ![γ, γ'] (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) _
    (Fin.forall_fin_two.2 ⟨(weighted_digit_filtration_regular hγ).eqv.idempotent_fixes_image u₀, (weighted_digit_filtration_regular hγ').eqv.idempotent_fixes_image u₁⟩)
    (fun α ↦ relative_equiv_refl _ _) hp
  simp [frameTruncationSum, finset_box_fold_split_two] at this
  convert this using 2 <;>
  · refine finset_box_fold_congr_on fun i hi ↦ ?_
    rw [digit_carryless_linear_pair_combination _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    ext
    simp [linearCombinationAtDigit, windowLogLinearForm, Fin.sum_univ_two]
theorem full_sum_equiv_carryless_full_sum (hp : 3 ≤ p) (h : IsLocallyUniform (commonRefinement E₁ E₂)) : IsReductionCompatible (truncationSumFiltration W (j + 1) E₁ ⊞₂ truncationSumFiltration W (j + 1) E₂)
    (kernelPartitionFiltration W fun ω => E₁ ω + E₂ ω) (kernelPartitionFiltration W (carrylessLinearPairCombination 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := locally_uniform_pair_iff.1 (joint_uniform_of_unit_pair_matrix h hg)
  have v₀ := (locally_uniform_pair_iff.1 (carryless_linear_pair_uniform_of_ne one_ne_zero 1 h)).1
  have v₁ := (locally_uniform_pair_iff.1 (carryless_linear_pair_uniform_of_ne one_ne_zero 0 h)).1
  have := pair_matrix_equiv_residue_digit_model D hp h hg (γ := fun _ ↦ 1) (γ' := 0) (fun _ ↦ .const 1) fun _ ↦ .const 0
  simp [zero_digit_eq_cast_hom] at this u₀ u₁
  rw [weighted_digit_filtration_zero D u₁, weighted_digit_filtration_zero D v₁, box_zero_right, box_zero_right, weighted_digits_one_eq_full u₀, weighted_digits_one_eq_full v₀] at this
  convert this using 2
  funext ω
  simp [windowLogLinearForm, Fin.sum_univ_two]
end FiltrationSplitting

/-- The even coordinate index at the prime power residue level. -/
abbrev evenResidueCoordinate (p j l : ℕ) : RichIndex := digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding l)
/-- The standard prime power residue input at the specified even coordinate. -/
abbrev evenResidueInput (p j l : ℕ) : DigitSampleSpace → ZMod (p ^ (j + 1)) := evalEvenResidueVector (residueBasisVector l : PrimePowerCoordinateModule p j)
/-- The finite support set formed by the two specified even residue coordinates. -/
def evenCoordinatePairSupport (p j a b : ℕ) : Finset RichIndex := {evenResidueCoordinate p j a} ∪ {evenResidueCoordinate p j b}

omit [Fact p.Prime] in
theorem even_residue_coord_eq_iff {a b : ℕ} : evenResidueCoordinate p j a = evenResidueCoordinate p j b ↔ a = b :=
  ⟨fun e ↦ evenIndexEmbedding.injective (congrArg Prod.snd e :), fun e ↦ e ▸ rfl⟩
omit [Fact p.Prime] in
theorem even_residue_input_eq_coordinate (l : ℕ) : evenResidueInput p j l = tensorFunctional _ (evenIndexEmbedding l) := digit_linear_form_single_one evenIndexEmbedding l
theorem reduce_residue_basis_vector (l : ℕ) : reduceFinsuppModPrime (residueBasisVector l : PrimePowerCoordinateModule p j) = Finsupp.single l 1 :=
  SuccessorBasisFiltrations.reduce_residue_basis_vector l
theorem reduced_standard_basis_ne_zero (l : ℕ) : reduceFinsuppModPrime (residueBasisVector l : PrimePowerCoordinateModule p j) ≠ 0 :=
  LiftBasisCoordinates.reduced_standard_basis_ne_zero l
theorem even_residue_coordinate_digit_relation (l : ℕ) : DigitFiltrationRelations {evenResidueCoordinate p j l} (evenResidueInput p j l) :=
  ⟨eval_even_vector_uniform_of_reduction_ne (reduced_standard_basis_ne_zero l), even_residue_input_eq_coordinate l ▸ modular_digit_realizes_singleton_block SuccessorBasisFiltrations.two_le_succ_prime_power _⟩
theorem even_residue_pair_digit_relation {a b : ℕ} (h : a ≠ b) : DigitFiltrationRelations (evenCoordinatePairSupport p j a b) (commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)) :=
  (even_residue_coordinate_digit_relation a).commonRefinement (even_residue_coordinate_digit_relation b) (Finset.disjoint_singleton.2 fun e ↦ h (even_residue_coord_eq_iff.1 e))
omit [Fact p.Prime] in
theorem even_coordinate_pair_support_disjoint {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (evenCoordinatePairSupport p j a b) (evenCoordinatePairSupport p j c d) := by
  simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]
  omega
/-- A finite digit comparison frame packages opposite reference filtrations controlling relative distances on coordinate pairs and compatibility with digit models and complements. -/
structure IsFiniteDigitComparisonFrame (W : PrimeFiberFilteredSystem p) (j d : ℕ) (Ξ oppositeFiltration : W.M.F) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration
  inv : ∀ x : W.M.F, IsGloballyDigitFixed x → ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration x ∧ conePairing Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, IsFixedOffCoordinates (evenCoordinatePairSupport p j a b) x →
    IsFixedOffCoordinates (evenCoordinatePairSupport p j a b) y →
    commonRayDistance Ξ x y = commonRayDistance (truncationSumFiltration W (j + 1) (evenResidueInput p j a) ⊞₂ truncationSumFiltration W (j + 1) (evenResidueInput p j b)) x y
  zmodBaseDigit : ∀ (D : SingleDigitFiltrationSystem W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsDigitWeight p (γ i)) → ∀ L, IsLocallyUniform L →
    (∀ i < j + 1, IsDeterminedBy (zmodBaseDigit p i ∘ L) fun ω (α : Fin d) => zmodBaseDigit p i (evenResidueInput p j α ω)) →
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (weightedDigitFiltration D (j + 1) γ L)
  neg : ∀ I ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d, ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (digitSupportComplement W I)

variable [W.IsDense]
theorem truncation_sum_nonnegative_and_fixed {n : ℕ} {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) :
    IsNonpositiveOnFixedPoints (truncationSumFiltration W n E) ∧ IsFixedOverVariable E (truncationSumFiltration W n E) := by
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up (exists_uniform_indep_of_local Unit hE.1).choose_spec.2.symm
  exact (truncation_complement_properties (D := exists_uniform_digit_model.some) hE hB).2.1
/-- Every finite coordinate range admits opposite reference filtrations satisfying the finite digit comparison conditions. -/
theorem exists_finite_digit_comparison_frame (W : PrimeFiberFilteredSystem p) [W.IsDense] (j d : ℕ) : ∃ Ξ oppositeFiltration, IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration := by
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  have hE : IsLocallyUniform fun ω (α : Fin d) ↦ evenResidueInput p j α ω := by
    simpa [even_residue_input_eq_coordinate] using uniform_of_distinct_digit_coordinates hq (Fin.valEmbedding.trans evenIndexEmbedding)
  obtain ⟨oppositeFiltration, opposite_pairs, ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported⟩, ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported⟩, -, hSingleDigitModelCompatible⟩ :=
    frame_truncation_has_opposite (W := W) hE (by simpa [even_residue_input_eq_coordinate] using prefix_digit_tuple_realizes_block evenIndexEmbedding hq d)
  have secondCorePeriod y := compatible_with_invariant_of_opposite (p := y) opposite_pairs ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported.finite_support_of_local_fixedness⟩ ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported.finite_support_of_local_fixedness⟩
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  have C := opposite_compatible_set_is_cone opposite_pairs
  have hCoordinateTupleDigitRelation I : DigitFiltrationRelations I (restrictDigitCoordinates I) := ⟨locally_uniform_restrict_digits I, DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates I)⟩
  have hCoordinateComplementsCompatible : ∀ I ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d,
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (j + 1) fun α : Fin d ↦ evenResidueInput p j α) oppositeFiltration (kernelPartitionFiltration W (restrictDigitCoordinates I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ ↦ (secondCorePeriod _ fun g ↦ partitionFiltration_fixed_by_stabilizer
        (DigitProbabilityLemmas.local_restrict_digit_coordinates ∅) g (Subsingleton.elim _ _)).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have basisPermutationAction := even_residue_coordinate_digit_relation (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show kernelPartitionFiltration W (restrictDigitCoordinates ({evenResidueCoordinate p j l} ∪ I)) = _ from
        (basisPermutationAction.commonRefinement (hCoordinateTupleDigitRelation I) hd).is.top.trans (partition_joint_eq_box_of_indep (basisPermutationAction.indep_generated_of_disjoint_supports (hCoordinateTupleDigitRelation I) hd)).1]
      exact C.box _ (weighted_digits_one_eq_full (D := D) basisPermutationAction.unitIntervalMeasure ▸ C.finsetBoxFold
        fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact hSingleDigitModelCompatible i hi _ (((D.eqv _ (.const 1)).idempotent_fixes_image (basisPermutationAction.unitIntervalMeasure.comp (equal_fiber_sizes_base_digit hi))).mono
            fun _ _ e ↦ congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm ↦ hI (Finset.mem_insert_of_mem hm))
  have hTruncationSumSingletonSupported (α : ℕ) : IsFixedOffCoordinates {evenResidueCoordinate p j α} (truncationSumFiltration W (j + 1) (evenResidueInput p j α)) :=
    (even_residue_coordinate_digit_relation α).fixed_off_of_depends_on (truncation_sum_nonnegative_and_fixed (even_residue_coordinate_digit_relation α).unitIntervalMeasure).2
  refine ⟨_, oppositeFiltration, opposite_pairs, fun x hx ↦ (secondCorePeriod x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy ↦ ?_, fun D γ hγ L hL hShiftNonnegative ↦ C.finsetBoxFold
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact hSingleDigitModelCompatible i hi _ (((D.eqv _ (hγ i)).idempotent_fixes_image (hL.comp (equal_fiber_sizes_base_digit hi))).mono (hShiftNonnegative i hi)),
    fun I hI ↦ ?_⟩
  · obtain ⟨𝒦, flat, mem, replication_bound⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2
      (x := fun α : Fin d ↦ truncationSumFiltration W (j + 1) (evenResidueInput p j α)) fun α ↦ truncation_sum_nonnegative_and_fixed ((locally_uniform_pi_iff.1 hE).1 α)
    have cone := flat.is_box_cone_of_additive_cone
    have := IsFlatSubcone.flat_box_interchange flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.finsetBoxFold (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ ↦ mem α)
    rw [box_zero_right, box_zero_left] at this
    rw [frameTruncationSum, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e ↦ hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      finset_box_fold_insert_of_mem_cone flat (by simp [Fin.ext_iff, hab]) fun i _ ↦ mem i,
      finset_box_fold_insert_of_mem_cone flat (by simp) fun i _ ↦ mem i]
    refine (congrArg (commonRayDistance · x y) this).trans (relative_dist_unchanged_by_disjoint_box
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d ↦ evenResidueCoordinate p j (α : ℕ)) ?_
      (replication_bound _ (cone.finsetBoxFold fun α _ ↦ mem α)) ((fixed_off_is_closed_cone _).1.finsetBoxFold fun α hα ↦
        (hTruncationSumSingletonSupported α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((fixed_off_is_closed_cone _).1.box _ ((hTruncationSumSingletonSupported a).mono Finset.subset_union_left) _
        ((hTruncationSumSingletonSupported b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, evenCoordinatePairSupport, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (even_residue_coord_eq_iff.1 e)), h₁ (Fin.ext (even_residue_coord_eq_iff.1 e))]
  ·
    rw [(hCoordinateTupleDigitRelation (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d \ I)).complement_eq_partition_box_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine C.box _ (hCoordinateComplementsCompatible _ Finset.sdiff_subset) _ ?_
    have top := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (hCoordinateComplementsCompatible _ subset_rfl)
    have p₁ := compatible_of_opposite_pair_member (DigitBlock.opposite_pairs _) (DigitBlock.compatible_of_block_supported hReferenceTruncationBlockSupported)
    have p₂ := compatible_of_opposite_pair_member (DigitBlock.opposite_pairs _) (DigitBlock.compatible_of_block_supported hReferenceOppositeBlockSupported)
    simp only [MetricCone.FlatLocus, standard_block_neg_eq_coord_complement,
      show ∀ I, (DigitBlock.replicatedSupport I).top W = kernelPartitionFiltration W (restrictDigitCoordinates I) from fun _ ↦ rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, opposite_pairs.is_split_along_iff_pairing_sum_zero, cone_pairing_comm (digitSupportComplement W _), cone_pairing_comm (digitSupportComplement W _)]
    rw [cone_pairing_comm (kernelPartitionFiltration W _), cone_pairing_comm (kernelPartitionFiltration W _)] at top
    linarith
end
section
variable {j : ℕ}

/-- Pairs the residue inputs at two even embedded coordinates. -/
abbrev evenResiduePair (p j a b : ℕ) : DigitSampleSpace → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)

/-- Expands both even residue inputs into their base prime digit tuples. -/
def evenDigitTuplePair (p j a b : ℕ) [Fact p.Prime] : DigitSampleSpace → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (restrictZModDigitCoordinates p (j + 1)) (restrictZModDigitCoordinates p (j + 1)) ∘ evenResiduePair p j a b

/-- Gives the complement of the sum of the base residue pair and a second residue pair on their combined support. -/
def residuePairSumComplement (W : PrimeFiberFilteredSystem p) (j m m' : ℕ) : W.M.F :=
  sumInputComplement W (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j m m') (evenResiduePair p j 0 1) (evenResiduePair p j m m')

/-- Gives the complement of the sum of the base digit tuple pair and a second digit tuple pair on their combined support. -/
def digitPairSumComplement (W : PrimeFiberFilteredSystem p) (j m m' : ℕ) : W.M.F :=
  sumInputComplement W (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j m m') (evenDigitTuplePair p j 0 1) (evenDigitTuplePair p j m m')

/-- Convolves a filtration with the scaled residue complement from the base pair and the indexed fresh pair. -/
def boxReplicatedPairComplement (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • residuePairSumComplement W j (2 * i + 2) (2 * i + 3)

/-- Convolves the truncation sum filtrations for even residue inputs zero and one. -/
def evenPairTruncationSum (W : PrimeFiberFilteredSystem p) (j : ℕ) : W.M.F := truncationSumFiltration W (j + 1) (evenResidueInput p j 0) ⊞₂ truncationSumFiltration W (j + 1) (evenResidueInput p j 1)

/-- Distinct even indices give digit filtration relations on their pair support. -/
theorem even_digit_pair_filtration_relations {a b : ℕ} (h : a ≠ b) : DigitFiltrationRelations (evenCoordinatePairSupport p j a b) (evenDigitTuplePair p j a b) :=
  (even_residue_pair_digit_relation h).digit_relation_comp_bijective
    ((Equiv.bijective _).prodMap (Equiv.bijective _))

/-- Evaluating the weighted tensor box on an even digit pair convolves the two weighted residue filtrations. -/
theorem tensor_box_even_digit_pair_eq (D : SingleDigitFiltrationSystem W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    subspaceTensorBox (digitTupleWeightedFiltration D γ) (digitTupleWeightedFiltration D γ') (evenDigitTuplePair p j a b) =
      weightedDigitFiltration D (j + 1) γ (evenResidueInput p j a) ⊞₂ weightedDigitFiltration D (j + 1) γ' (evenResidueInput p j b) := by
  simp [subspaceTensorBox, digitTupleWeightedFiltration, evenDigitTuplePair, Function.comp_def]

omit [Fact p.Prime] in
theorem even_pair_support_subset_prefix {a b d : ℕ} (ha : a < d) (hb : b < d) :
    evenCoordinatePairSupport p j a b ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d := by
  simp [evenCoordinatePairSupport, prefixDigitCoordinates, Finset.insert_subset_iff]
  exact ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩

theorem joint_uniform_add_keep_second {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement e e')) :
    IsLocallyUniform (commonRefinement (fun ω => e ω + e' ω) e') := DigitCombination.joint_uniform_add_keep_second h

variable [W.IsDense] {d : ℕ} {Ξ oppositeFiltration : W.M.F}

theorem IsFiniteDigitComparisonFrame.carryless_pair_sum_opposite_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (kernelPartitionFiltration W (carrylessLinearPairCombination 1 1 (evenResidueInput p j a) (evenResidueInput p j b))) := by
  have hU := DigitProbabilityLemmas.locally_uniform_fst_of_pair (carryless_linear_pair_uniform_of_ne one_ne_zero 1
    (@even_residue_pair_digit_relation p _ j _ _ hab).unitIntervalMeasure)
  rw [← weighted_digits_one_eq_full (D := exists_uniform_digit_model.some) hU]
  exact R.zmodBaseDigit _ _ (fun _ ↦ .const 1) _ hU fun i hi ↦ by
    rw [digit_carryless_linear_pair_combination 1 1 _ _ hi]
    exact fun _ _ h ↦ congrArg (fun f ↦ 1 * f ⟨a, ha⟩ + 1 * f ⟨b, hb⟩) h

omit [W.IsDense] in
theorem IsFiniteDigitComparisonFrame.weighted_even_digit_opposite_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) (D : SingleDigitFiltrationSystem W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsDigitWeight p (γ i)) {a : ℕ}
    (ha : a < d) : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (weightedDigitFiltration D (j + 1) γ (evenResidueInput p j a)) :=
  R.zmodBaseDigit D γ hγ _ (even_residue_coordinate_digit_relation a).unitIntervalMeasure
    fun _ _ _ _ h ↦ congrFun h ⟨a, ha⟩

/-- In a finite comparison frame at primes at least three, the residue sum and carryless sum give ray equivalent filtrations. -/
theorem IsFiniteDigitComparisonFrame.residue_sum_equiv_carryless_sum (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    IsReductionCompatible Ξ (kernelPartitionFiltration W fun ω => evenResidueInput p j a ω + evenResidueInput p j b ω) (kernelPartitionFiltration W (carrylessLinearPairCombination 1 1 (evenResidueInput p j a) (evenResidueInput p j b))) := by
  have h := @even_residue_pair_digit_relation p _ j a b hab
  have fixed {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (evenResiduePair p j a b)) :=
    h.fixed_off_of_depends_on ((partitionFiltration_fixed_by_stabilizer (W := W) (h.unitIntervalMeasure.1.local_of_determined_by hf)).mono hf)
  exact (R.two a ha b hb hab _ _ (fixed (determined_by_of_comp _ (Function.uncurry (· + ·))))
    (fixed fun _ _ h ↦ by simp_all [carrylessLinearPairCombination, commonRefinement])).trans (full_sum_equiv_carryless_full_sum hp h.unitIntervalMeasure)

/-- Convolving equivalent base pair filtrations with the corresponding scaled complements preserves equivalence and opposite compatibility. -/
theorem IsFiniteDigitComparisonFrame.pair_complement_box_equiv_and_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u) (hb : IsFixedOverVariable (evenResiduePair p j 0 1) b) (hScaledFiltrationFixed : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration b)
    (tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u b) (θ : ℝ≥0) :
    IsReductionCompatible Ξ (u ⊞₂ θ • residuePairSumComplement W j m m') (b ⊞₂ θ • digitPairSumComplement W j m m') ∧
      ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (b ⊞₂ θ • digitPairSumComplement W j m m') := by
  obtain ⟨_, _, hmm⟩ := hm
  obtain ⟨hm, hm'⟩ := hd
  obtain ⟨d0, d1, h0, h1⟩ : 0 < d ∧ 1 < d ∧ 0 ≠ m ∧ 1 ≠ m' := by omega
  let K := @kernelPartitionFiltration _ _ W
  let P := evenResiduePair p j
  let E := restrictZModDigitCoordinates p j.succ
  let F := E.prodCongr E
  let r := fun ω ↦ P 0 1 ω + P m m' ω
  let t := fun ω ↦ evenDigitTuplePair p j 0 1 ω + evenDigitTuplePair p j m m' ω
  have C := opposite_compatible_set_is_cone R.opposite_pairs
  have hs := R.neg _ (Finset.union_subset (even_pair_support_subset_prefix d0 d1) (even_pair_support_subset_prefix hm hm'))
  have rel := @even_residue_pair_digit_relation p _ j
  have hdj := @even_coordinate_pair_support_disjoint p j 0 1 m m' (by omega)
  have hbase := rel zero_ne_one
  have htbase := @even_digit_pair_filtration_relations p _ j 0 1 zero_ne_one
  have h := hbase.commonRefinement (rel hmm) hdj
  have hi := (rel h0).indep_generated_of_disjoint_supports (rel h1) (even_coordinate_pair_support_disjoint (by omega))
  have hr := partition_joint_eq_box_of_indep (W := W)
    (hi.mono (determined_by_of_comp _ (Function.uncurry (· + ·))) (determined_by_of_comp _ (Function.uncurry (· + ·))))
  let l a b := carrylessLinearPairCombination (1 : ZMod p) 1 (evenResidueInput p j a) (evenResidueInput p j b)
  have det a b : IsDeterminedBy (l a b) (P a b) := by
    intro _ _ h
    simp_all [l, P, carrylessLinearPairCombination, commonRefinement]
  have ht := partition_joint_eq_box_of_indep (W := W) (hi.mono (det 0 m) (det 1 m'))
  have eqt : t = F ∘ commonRefinement (l 0 m) (l 1 m') := by
    funext ω
    simp [t, F, E, l, evenDigitTuplePair, carrylessLinearPairCombination, commonRefinement]
  have he := (show K t = _ by
    rw [eqt]
    exact partitionFiltration_eq_of_mutual_factor (determined_by_of_comp _ _) fun _ _ e ↦ F.injective e).trans ht.1
  have hA := R.carryless_pair_sum_opposite_compatible d0 hm h0
  have hB := R.carryless_pair_sum_opposite_compatible d1 hm' h1
  have htc := he.symm ▸ C.box _ hA _ hB
  have hc : IsReductionCompatible Ξ (K r) (K t) := by
    rw [he, show K r = _ from hr.1]
    exact (pairing_le_of_ray_equiv R.opposite_pairs hA hB (R.residue_sum_equiv_carryless_sum hp d0 hm h0)
      (R.residue_sum_equiv_carryless_sum hp d1 hm' h1)).2 (ht.2.trans hr.2.symm).le
  have pair {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (commonRefinement (P 0 1) (P m m'))) :
      conePairing (K Z) (digitSupportComplement W (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j m m')) = -radialNorm (K Z) ^ 2 := by
    have hloc := h.unitIntervalMeasure.1.local_of_determined_by hf
    have flat := partition_compatible_of_disjoint (block_support_of_input_fixed h.is
      ((partitionFiltration_fixed_by_stabilizer (W := W) hloc).mono hf))
    rw [MetricCone.FlatLocus, h.is.top, standard_block_neg_eq_coord_complement, cone_pairing_comm (kernelPartitionFiltration W Z),
      pairing_partition_of_factors_through h.unitIntervalMeasure.1 hf, ← norm_sq_partitionFiltration (W := W) hloc] at flat
    exact eq_neg_of_add_eq_zero_right flat
  have ce := (pairing_le_of_ray_equiv R.opposite_pairs htc hs hc (relative_equiv_refl _ _)).2 (by
    rw [pair (Z := t) (determined_by_of_comp _ fun q : _ × _ ↦ F q.1 + F q.2),
      pair (Z := r) (determined_by_of_comp _ (Function.uncurry (· + ·))), hc.slopeMeasure.2.1])
  have bc := C.smul θ _ (C.box _ htc _ hs)
  have ub := (R.two 0 d0 1 d1 zero_ne_one _ _ (hbase.fixed_off_of_depends_on hu)
      (hbase.fixed_off_of_depends_on hb)).trans tendsto_of_approximation
  have ep := (htbase.is.top (W := W)).symm.trans hbase.is.top
  let D := (exists_uniform_digit_model (W := W)).some
  obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 hbase.unitIntervalMeasure
  have base := (partition_joint_eq_box_of_indep (W := W) ind).1.symm ▸ C.box _
    (weighted_digits_one_eq_full (D := D) u0 ▸ R.weighted_even_digit_opposite_compatible D (fun _ ↦ .const 1) d0) _
    (weighted_digits_one_eq_full (D := D) u1 ▸ R.weighted_even_digit_opposite_compatible D (fun _ ↦ .const 1) d1)
  have le := pairing_le_of_ray_dist R.opposite_pairs hScaledFiltrationFixed base (x := u)
  obtain ⟨_, B, e⟩ := (exists_common_sum_complement_blocks (W := W) hbase (rel hmm) hdj).1
  obtain ⟨_, B', e'⟩ := (exists_common_sum_complement_blocks (W := W)
    htbase (even_digit_pair_filtration_relations hmm) hdj).1
  have pu := partition_compatible_of_disjoint (block_support_of_input_fixed B hu)
  have pb := partition_compatible_of_disjoint (block_support_of_input_fixed B' (hb.mono fun _ _ e ↦ F.injective e))
  rw [MetricCone.FlatLocus, B.top, e] at pu
  rw [MetricCone.FlatLocus, B'.top, e', ep] at pb
  rw [ub, zero_mul, add_zero] at le
  refine ⟨(pairing_le_of_ray_equiv R.opposite_pairs hScaledFiltrationFixed bc ub (relative_equiv_nnreal_smul ce θ)).2 ?_,
    C.box _ hScaledFiltrationFixed _ bc⟩
  simp only [cone_pairing_smul_right]
  exact mul_le_mul_of_nonneg_left (by simp only [residuePairSumComplement, sumInputComplement] at pu pb ⊢; linarith) θ.coe_nonneg

omit [W.IsDense] in
/-- Convolving with the scaled residue pair complement preserves fixedness off the union of the two pair supports. -/
theorem complement_box_fixed_off_pair_union {u : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) (boxReplicatedPairComplement j θ u i) :=
  (fixed_off_is_closed_cone _).1.box _
    ((even_residue_pair_digit_relation zero_ne_one).fixed_off_of_depends_on hu |>.mono Finset.subset_union_left) _
    ((fixed_off_is_closed_cone _).1.smul θ _
      (sum_complement_supported_on_union (even_residue_pair_digit_relation zero_ne_one)
        (even_residue_pair_digit_relation (by omega)) (even_coordinate_pair_support_disjoint (by omega))))

theorem isSplitSurjective_fromRows_left (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
    (hγ' : ∀ i, IsDigitWeight p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u)
    (tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u (weightedDigitFiltration D (j + 1) γ (evenResidueInput p j 0) ⊞₂ weightedDigitFiltration D (j + 1) γ' (evenResidueInput p j 1)))
    (hξ : ξ = weightedDigitFiltration D (j + 1) (γ - fun _ _ => θ) (evenResidueInput p j 0) ⊞₂
      weightedDigitFiltration D (j + 1) (γ' - fun _ _ => θ) (evenResidueInput p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      radialNorm (localSubspaceOrderHom (fun i => boxReplicatedPairComplement j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ radialNorm ξ ^ 2 + C / (N + 1) ∧
      ∀ x, IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) x →
        commonRayDistance (evenPairTruncationSum W j) x ξ ≤ dist x (localSubspaceOrderHom (fun i => boxReplicatedPairComplement j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  let T := evenDigitTuplePair p j
  let V f g := subspaceTensorBox (digitTupleWeightedFiltration (n := j + 1) D f) (digitTupleWeightedFiltration (n := j + 1) D g)
  let w f a := weightedDigitFiltration D j.succ f (evenResidueInput p j a)
  let c : ℕ → ℝ → ℝ≥0 := fun _ _ ↦ θ
  let b := ξ ⊞₂ V (γ ⊓ c) (γ' ⊓ c) (T 0 1)
  have rel := @even_digit_pair_filtration_relations p _ j 0 1 zero_ne_one
  have base := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  have hU := base.unitIntervalMeasure
  have hs {g : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (g i)) :
      (∀ i, IsDigitWeight p ((g - c) i)) ∧ ∀ i, IsDigitWeight p ((g ⊓ c) i) :=
    ⟨fun i ↦ (h i).subtractProfiles measurable_const, fun i ↦ (h i).min measurable_const⟩
  obtain ⟨ha, hb0⟩ := hs hγ
  obtain ⟨ha', hb0'⟩ := hs hγ'
  have box f g : V f g (T 0 1) = w f 0 ⊞₂ w g 1 := tensor_box_even_digit_pair_eq ..
  have hx := hξ
  have eb : w γ 0 ⊞₂ w γ' 1 = b := by
    have sum (f : ℕ → ℝ → ℝ≥0) : f - c + f ⊓ c = f := by
      funext i μ
      exact tsub_add_min ..
    change _ = ξ ⊞₂ _
    rw [hx, box (γ ⊓ c) (γ' ⊓ c)]
    simpa only [sum γ, sum γ'] using (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).1
  have fixed {f g} (hf : ∀ i, IsDigitWeight p (f i)) (hg : ∀ i, IsDigitWeight p (g i)) :
      IsFixedOverVariable (T 0 1) (V f g (T 0 1)) :=
    product_filtration_fixed_by_pair (digit_tuple_filtration_regular (n := j + 1) D hf).eqv (digit_tuple_filtration_regular (n := j + 1) D hg).eqv rel.unitIntervalMeasure
  have hξf := hx.symm ▸ box (γ - c) (γ' - c) ▸ fixed ha ha'
  refine ⟨radialNorm (V (c - γ) (c - γ') (T 0 1)) ^ 2, fun m N ↦ ?_⟩
  obtain ⟨Ξ, oppositeFiltration, R⟩ := exists_finite_digit_comparison_frame W j (2 * (m + N) + 4)
  let a i := 2 * (m + i) + 2
  let y i := b ⊞₂ θ • digitPairSumComplement W j (a i) (a i + 1)
  let x i := boxReplicatedPairComplement j θ u (m + i)
  have B := ((digit_tuple_weights_complementary D hγ θ).subspaceTensorBox
    (digit_tuple_weights_complementary D hγ' θ)).localSubspaceOrderHom rel
      (J := fun i ↦ evenCoordinatePairSupport p j (a i) (a i + 1)) (w := fun i ↦ T (a i) (a i + 1))
      (fun i ↦ even_digit_pair_filtration_relations (by omega))
      (fun i ↦ even_coordinate_pair_support_disjoint (by unfold a; omega))
      (fun i i' h ↦ even_coordinate_pair_support_disjoint (by unfold a; omega)) hξf (by
        have h1 : ℕ → IsDigitWeight p (1 : ℝ → ℝ≥0) := fun _ ↦ .const 1
        have pair a {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p (f i)) (hg : ∀ i, IsDigitWeight p (g i)) :=
          (weighted_digits_add_smul_pairing (D := D) hf hg 0 (even_residue_coordinate_digit_relation (j := j) a).unitIntervalMeasure).2.2
        obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 hU
        rw [(rel.is.top).symm.trans base.is.top, (partition_joint_eq_box_of_indep ind).1,
          ← weighted_digits_one_eq_full (D := D) u0, ← weighted_digits_one_eq_full u1,
          tensor_box_even_digit_pair_eq, hξ,
          (weighted_pair_add_box_and_pairing D ha ha' h1 h1 hU).2,
          (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).2,
          pair 0 ha h1, pair 1 ha' h1, pair 0 ha hb0, pair 1 ha' hb0']
        apply le_of_eq
        simp only [mul_add, Finset.mul_sum, ← integral_const_mul]
        have mulCap (a : ℝ≥0) : (θ : ℝ) * (↑(a - θ) * 1) = ↑(a - θ) * ↑(a ⊓ θ) := by
          rcases le_total a θ with h | h <;> simp [h, tsub_eq_zero_of_le, mul_comm]
        congr 2 <;> funext i <;> congr 1 <;> funext μ <;> exact mulCap _) N
  have hxy i (hi : i ≤ N) : IsReductionCompatible Ξ (x i) (y i) ∧
      ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y i) :=
    R.pair_complement_box_equiv_and_compatible hp (by omega) (by omega) hu
      (eb ▸ box γ γ' ▸ (fixed hγ hγ').mono (determined_by_of_comp _ _))
      (eb ▸ (opposite_compatible_set_is_cone R.opposite_pairs).box _
        (R.weighted_even_digit_opposite_compatible D hγ (by omega)) _
        (R.weighted_even_digit_opposite_compatible D hγ' (by omega)))
      (eb ▸ tendsto_of_approximation) θ
  have A := barycenter_norm_sq_add_ray_dist_sq_le R.opposite_pairs
    (fun i ↦ (hxy (min i N) (min_le_right ..)).2) (fun i ↦ (hxy (min i N) (min_le_right ..)).1) N
  have avg (f : ℕ → W.M.F) := filtration_average_congr_prefix (N := N) (u := fun i ↦ f (min i N))
    fun i hi ↦ congrArg f (min_eq_left hi)
  rw [avg x, avg y] at A
  let X := localSubspaceOrderHom x N
  let Y := localSubspaceOrderHom y N
  refine ⟨commonRayDistance Ξ X Y, ray_dist_nonneg .., A.trans B.1, fun z hz ↦ ?_⟩
  unfold evenPairTruncationSum
  rw [← R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz (rel.fixed_off_of_depends_on hξf)]
  have hD : dist Y ξ ≤ _ := Real.le_sqrt_of_sq_le B.2
  linarith [ray_dist_triangle Ξ z X ξ, ray_dist_triangle Ξ X Y ξ, ray_dist_le_dist Ξ z X, ray_dist_le_dist Ξ Y ξ]

end
section
variable {j : ℕ}

section Frames

omit [Fact p.Prime]

def shearTransform (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : PrimePowerFinitaryAut p j :=
  let t : PrimePowerCoordinateModule p j →ₗ[ZMod (p ^ (j + 1))] PrimePowerCoordinateModule p j :=
    (Finsupp.lapply a).smulRight (residueBasisVector b) + (Finsupp.lapply c).smulRight (residueBasisVector d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem shear_transform_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : PrimePowerCoordinateModule p j) :
    (shearTransform p j h).1 x = x + (x a • residueBasisVector b + x c • residueBasisVector d) := rfl

/-- Exchanges two prime power basis coordinates by a finitary linear automorphism. -/
def coordinateSwapAutomorphism (p j a b : ℕ) : PrimePowerFinitaryAut p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem coordinate_swap_apply_basis (a b l : ℕ) : (coordinateSwapAutomorphism p j a b).1 (residueBasisVector l) = residueBasisVector (Equiv.swap a b l) := by
  simp [coordinateSwapAutomorphism]

/-- Shears each fresh basis vector by adding its corresponding base vector. -/
def shearFreshIntoBase (p j i : ℕ) : PrimePowerFinitaryAut p j :=
  shearTransform p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

/-- Shears each base vector by adding its corresponding fresh vector. -/
def shearBaseIntoFresh (p j i : ℕ) : PrimePowerFinitaryAut p j :=
  shearTransform p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

/-- Swaps the two base coordinates with the two coordinates of the indexed fresh pair. -/
def baseFreshPairSwap (p j i : ℕ) : PrimePowerFinitaryAut p j := coordinateSwapAutomorphism p j 0 (2 * i + 2) * coordinateSwapAutomorphism p j 1 (2 * i + 3)

theorem basis_image_mul_apply (g h : PrimePowerFinitaryAut p j) (l : ℕ) : basisImage (g * h) l = g.1 (basisImage h l) := rfl

/-- The inward shear adds the two base vectors to their fresh counterparts and fixes every other basis vector. -/
theorem shear_fresh_into_base_images (i : ℕ) : basisImage (shearFreshIntoBase p j i) (2 * i + 2) = residueBasisVector 0 + residueBasisVector (2 * i + 2) ∧
    basisImage (shearFreshIntoBase p j i) (2 * i + 3) = residueBasisVector 1 + residueBasisVector (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (shearFreshIntoBase p j i) l = residueBasisVector l := by
  refine ⟨?_, ?_, fun l h₁ h₂ ↦ ?_⟩ <;>
    simp [basisImage, shearFreshIntoBase, shear_transform_apply, Finsupp.single_apply, show 2 + 2 * i ≠ 2 * i + 3 by omega, show 2 * i + 3 ≠ 2 + 2 * i by omega, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

/-- The outward shear adds the fresh vectors to the corresponding base vectors and fixes every other basis vector. -/
theorem shear_base_into_fresh_images (i : ℕ) :
    basisImage (shearBaseIntoFresh p j i) 0 = residueBasisVector 0 + residueBasisVector (2 * i + 2) ∧ basisImage (shearBaseIntoFresh p j i) 1 = residueBasisVector 1 + residueBasisVector (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → basisImage (shearBaseIntoFresh p j i) l = residueBasisVector l := by
  refine ⟨?_, ?_, fun l h₁ h₂ ↦ ?_⟩ <;> simp [basisImage, shearBaseIntoFresh, shear_transform_apply, *]

/-- The pair swap exchanges the two base vectors with their fresh counterparts and fixes every other basis vector. -/
theorem pair_swap_basis_images (i : ℕ) :
    basisImage (baseFreshPairSwap p j i) 0 = residueBasisVector (2 * i + 2) ∧ basisImage (baseFreshPairSwap p j i) 1 = residueBasisVector (2 * i + 3) ∧
    basisImage (baseFreshPairSwap p j i) (2 * i + 2) = residueBasisVector 0 ∧ basisImage (baseFreshPairSwap p j i) (2 * i + 3) = residueBasisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (baseFreshPairSwap p j i) l = residueBasisVector l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ ↦ ?_⟩ <;>
    simp [baseFreshPairSwap, basis_image_mul_apply, coordinate_swap_apply_basis, Equiv.swap_apply_def, *]

end Frames

theorem rename_even_eval_eq_eval_aut (g : PrimePowerFinitaryAut p j) (a : PrimePowerCoordinateModule p j) : renameDigits (asymptoticSlope _ evenIndexEmbedding g) (evalEvenResidueVector a) = evalEvenResidueVector (g.1 a) :=
  finitary_rename_digit_linear_form evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power g a

/-- Forms a digit block from an even residue pair support and the renaming induced by a finitary automorphism. -/
def transformedEvenPairBlock (g : PrimePowerFinitaryAut p j) (a b : ℕ) : DigitBlock := ⟨asymptoticSlope _ evenIndexEmbedding g, evenCoordinatePairSupport p j a b⟩

private theorem rename_digits_pair (g : PrimePowerFinitaryAut p j) (a b : ℕ) :
    renameDigits (asymptoticSlope _ evenIndexEmbedding g) (commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)) = commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b)) := by
  simp only [basisImage, ← rename_even_eval_eq_eval_aut]; rfl

theorem transformed_even_pair_block_is (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    (transformedEvenPairBlock g a b).Is (commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b))) := by
  simpa [DigitBlock.move, DigitBlock.replicatedSupport, transformedEvenPairBlock, rename_digits_pair] using
    DigitProbabilityLemmas.realizes_moved_digit_block (even_residue_pair_digit_relation (p := p) (j := j) h).is (asymptoticSlope _ evenIndexEmbedding g)

theorem pair_block_negate_eq_box (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    (transformedEvenPairBlock g a b).negateInput W = (transformedCoordinateBlock evenIndexEmbedding g a).negateInput W ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g b).negateInput W := by
  simp only [DigitBlock.negateInput, transformedEvenPairBlock, transformedCoordinateBlock, evenCoordinatePairSupport]
  rw [complement_union_eq_box_of_disjoint (by simpa [even_residue_coord_eq_iff] using h)]
  exact W.filtration_action_box _ _ _

theorem two_standard_residue_inputs_uniform (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    IsLocallyUniform (commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b))) :=
  rename_digits_pair g a b ▸ (even_residue_pair_digit_relation h).unitIntervalMeasure.renameDigits (asymptoticSlope _ evenIndexEmbedding g)

theorem inward_shear_complement_eq_residue_sum (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).negateInput W = residuePairSumComplement W j (2 * i + 2) (2 * i + 3) := by
  have shift_scale_tendsto_atTop := even_residue_pair_digit_relation (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (evenCoordinatePairSupport p j 0 1) (evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) :=
    even_coordinate_pair_support_disjoint (by omega)
  have hR : Renaming (asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i)).1
      (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) := by
    refine (finitary_renaming_on_support_union evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl ↦ ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (shear_fresh_into_base_images i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [evenCoordinatePairSupport, evenResidueCoordinate]
      · simp only [shearFreshIntoBase, shear_transform_apply, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [evenCoordinatePairSupport, evenResidueCoordinate]
  simp only [DigitBlock.negateInput, transformedEvenPairBlock]
  rw [shift_scale_tendsto_atTop.complement_eq_partition_box_union hd]
  have scaledConv : asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i) • digitSupportComplement W _ = _ :=
    (DigitBlock.block_complement_eq_of_support_eq (B := ⟨_, _⟩) (B' := DigitBlock.replicatedSupport _) hR.renaming_fixes_coord_and_compl.2).trans (one_smul _ _)
  rw [show ∀ (g : DigitRenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.filtration_action_box, scaledConv,
    smul_partitionFiltration _ shift_scale_tendsto_atTop.is.localExpansion, residuePairSumComplement, sumInputComplement]
  congr 2
  rw [rename_digits_pair, (shear_fresh_into_base_images i).1, (shear_fresh_into_base_images i).2.1]
  funext ω
  exact Prod.ext (by simp [hom_eval_add]) (by simp [hom_eval_add])

theorem inward_shear_block_is_base_residue_pair (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).Is (evenResiduePair p j 0 1) := by
  have e := (shear_fresh_into_base_images (p := p) (j := j) i).2.2
  have := transformed_even_pair_block_is (shearFreshIntoBase p j i) zero_ne_one
  rwa [e 0 (by omega) (by omega), e 1 (by omega) (by omega)] at this

/-- The off block setoid agrees with the complement partition of a fresh pair when its images are the base vectors. -/
theorem off_block_setoid_eq_of_pair_images {g : PrimePowerFinitaryAut p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : basisImage g m = residueBasisVector 0)
    (h₁ : basisImage g m' = residueBasisVector 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → basisImage g l = residueBasisVector l) :
    (transformedEvenPairBlock g 0 1).offBlockSetoid = complCoordPartition (evenCoordinatePairSupport p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  set σ := (asymptoticSlope _ evenIndexEmbedding g).1.symm
  have hRenamingFixesNonEven : ∀ n, (∀ l, evenResidueCoordinate p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z ↦
    congrFun ((finitary_renaming_on_prefix_support evenIndexEmbedding hq hd).renaming_inv.1 z) ⟨n, fun hm ↦ by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have activeFiberSum : ∀ {l l'}, basisImage g l = residueBasisVector l' → ∀ x y : DigitSampleSpace,
      (σ x (evenResidueCoordinate p j l) = σ y (evenResidueCoordinate p j l) ↔ x (evenResidueCoordinate p j l') = y (evenResidueCoordinate p j l')) := fun {l l'} e x y ↦ by
    rw [← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← even_residue_input_eq_coordinate, ← even_residue_input_eq_coordinate]
    have t := rename_even_eval_eq_eval_aut g (residueBasisVector l)
    rw [show g.1 (residueBasisVector l) = residueBasisVector l' from e] at t
    rw [evenResidueInput, evenResidueInput, ← t]; rfl
  have hOutsideEvenPairSupport : ∀ {a b n}, (∀ l, evenResidueCoordinate p j l ≠ n) → n ∉ evenCoordinatePairSupport p j a b := fun hn ↦ by
    simp [evenCoordinatePairSupport, fun l ↦ (hn l).symm]
  have out : ∀ {a b l}, evenResidueCoordinate p j l ∉ evenCoordinatePairSupport p j a b ↔ l ≠ a ∧ l ≠ b := by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, evenResidueCoordinate p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [transformedEvenPairBlock, σ, hRenamingFixesNonEven n hl] using congrFun e ⟨n, hOutsideEvenPairSupport hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | hFirstCoordinateCase
    · exact (activeFiberSum h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (activeFiberSum h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (activeFiberSum (h l hFirstCoordinateCase l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨hFirstCoordinateCase, l1⟩⟩)
  · obtain ⟨hFirstCoordinateCase, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (activeFiberSum h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | hIndexNeFreshSecond
    · exact (activeFiberSum h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (activeFiberSum (h l hFirstCoordinateCase l1 lm hIndexNeFreshSecond) x y).2 (congrFun e ⟨_, out.2 ⟨lm, hIndexNeFreshSecond⟩⟩)

omit [Fact p.Prime] in
theorem exists_translate_dist_sq_eq_two_norm_sq (I : Finset RichIndex) :
    ∃ m, ∀ i ≥ m, Disjoint (evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd + 1, fun i hi ↦ Finset.disjoint_left.2 fun n hn hI ↦ ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [evenCoordinatePairSupport, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [evenResidueCoordinate, digitCoordinate] at h₁ <;> change 2 * _ ≤ _ at h₁ <;> omega

theorem signed_basis_neg_single_eq_complement (g : PrimePowerFinitaryAut p j) (a : ℕ) (θ : ℝ≥0) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (transformedCoordinateBlock evenIndexEmbedding g a).negateInput W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [assembledFiltration, finsetBoxFold]
  · rw [assembledFiltration, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [finsetBoxFold, realizeFiltration, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

/-- Assigns a constant real weight to each selected coordinate and zero elsewhere. -/
def constantCoordinateWeights (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem constant_coordinate_weights_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    constantCoordinateWeights s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [constantCoordinateWeights, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem constant_coordinate_weights_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    constantCoordinateWeights {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [constantCoordinateWeights, Finset.sum_pair h]

abbrev CoordinateSubspace (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)

omit [Fact p.Prime] in
theorem coordinate_pair_span_eq_of_images_eq {g g' : PrimePowerFinitaryAut p j} {a b a' b' : ℕ} (h : basisImage g a = basisImage g' a') (h' : basisImage g b = basisImage g' b') :
    CoordinateSubspace g {a, b} = CoordinateSubspace g' {a', b'} := by
  simp [CoordinateSubspace, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem mem_coordinate_submodule_iff_support (g : PrimePowerFinitaryAut p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : basisImage g l ∈ CoordinateSubspace g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem coordinate_span_eq_of_mutual_mem {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, basisImage g l ∈ CoordinateSubspace g' s')
    (h' : ∀ l ∈ s', basisImage g' l ∈ CoordinateSubspace g s) : CoordinateSubspace g s = CoordinateSubspace g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ ↦ e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ ↦ e ▸ h' l hl)

/-- Takes the closure of filtrations eventually shear matched to constant weights on a finite coordinate set. -/
def coordinateMatchedClosure (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | IsEventuallyShearMatched G g (constantCoordinateWeights s ϱ) x}

theorem coordinateMatchedClosure.mem_closure_of_shear_matched {G : PrimePowerFiltration W j} {g : PrimePowerFinitaryAut p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ coordinateMatchedClosure G g s ϱ) : x ∈ shearMatchedClosure G g :=
  closure_mono (fun _ hy ↦ (⟨_, hy⟩ : ∃ β, IsEventuallyShearMatched G g β _)) h

theorem mem_shear_closure_of_eventually_matched {G : PrimePowerFiltration W j} {g : PrimePowerFinitaryAut p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : IsEventuallyShearMatched G g β x) :
    x ∈ shearMatchedClosure G g := h.stepBoxUnion_mem_sublattice

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

/-- Equal coordinate spans give the same eventual shear matching condition for constant weights. -/
theorem eventually_matched_of_coordinate_span_eq (e : CoordinateSubspace g s = CoordinateSubspace g' s') (hx : IsEventuallyShearMatched G g (constantCoordinateWeights s ϱ) x) : IsEventuallyShearMatched G g' (constantCoordinateWeights s' ϱ) x :=
  hx.congr h hG (constant_weight_models_eq_of_span_eq h hG g g' s s' e ϱ _ _ (constant_coordinate_weights_apply s ϱ) (constant_coordinate_weights_apply s' ϱ))

theorem coordinateMatchedClosure.finiteCoordinateSubmodule (e : CoordinateSubspace g s = CoordinateSubspace g' s') (hx : x ∈ coordinateMatchedClosure G g s ϱ) : x ∈ coordinateMatchedClosure G g' s' ϱ :=
  closure_mono (fun _ hy ↦ eventually_matched_of_coordinate_span_eq h hG e hy) hx

theorem coordinateMatchedClosure.move (hx : x ∈ coordinateMatchedClosure G g s ϱ) (g' : PrimePowerFinitaryAut p j) : asymptoticSlope _ evenIndexEmbedding g' • x ∈ coordinateMatchedClosure G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (asymptoticSlope _ evenIndexEmbedding g')).continuous hx fun y hy ↦
    hy.move h hG g'

theorem coordinateMatchedClosure.box (hd : Disjoint s s') (hx : x ∈ coordinateMatchedClosure G g s ϱ) (hy : y ∈ coordinateMatchedClosure G g s' ϱ) :
    x ⊞₂ y ∈ coordinateMatchedClosure G g (s ∪ s') ϱ := by
  rw [coordinateMatchedClosure, constantCoordinateWeights, Finset.sum_union hd]
  exact map_mem_closure₂ continuous_cone_box hx hy fun a ha b hb ↦ ha.box h hG hb

end
section
variable {j : ℕ} {η l : ℝ}

private theorem selectedCard (h : FlatLocus p η l) (a b : ℕ) (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  ProjectiveDigit.natCast_ne_of_lt_seven h.seven_le_prime hab ha hb

theorem three_point_card (h : FlatLocus p η l) : (projectiveTestNodes p).card = 3 :=
  ProjectiveDigit.three_point_card h.seven_le_prime

theorem six_not_mem_projective_test_nodes (h : FlatLocus p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ projectiveTestNodes p := by
  have := selectedCard h 6 0; have := selectedCard h 6 2; have := selectedCard h 6 3
  simp_all [projectiveTestNodes]

theorem four_ne_zero_of_flat_locus (h : FlatLocus p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast selectedCard h 4 0

theorem linear_independent_distinct_basis_pair {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : DigitVector p), Finsupp.single b 1] :=
  SuccessorBasisFiltrations.linear_independent_distinct_basis_pair h

def recoverAtThreePoints (p : ℕ) (l : ℝ) : ℝ≥0 := ((projectiveTestNodes p).card : ℝ≥0) * l.toNNReal

theorem recover_at_three_points_eq_upper_add (h : FlatLocus p η l) : recoverAtThreePoints p l = windowUpperNNReal η l + thetaSeries η l := by
  have := h.scale_at_least_one; have := h.width_pos; have := h.width_lt_one_quarter
  apply NNReal.eq
  rw [NNReal.coe_add, recoverAtThreePoints, three_point_card h, thetaSeries, windowUpperNNReal, windowUpperEndpoint]
  push_cast
  rw [Real.coe_toNNReal _ (by nlinarith), Real.coe_toNNReal _ (by nlinarith), Real.coe_toNNReal _ (by nlinarith)]
  ring

/-- Records the two line weights, their window bounds, and the projective convolution identity at the test endpoint. -/
structure IsThreePointConvolutionSplit (p : ℕ) [Fact p.Prime] (η l : ℝ) (mainLineWeight otherLineWeight : ℝ → ℝ≥0) : Prop where
  hp : IsDigitWeight p mainLineWeight
  hm : IsDigitWeight p otherLineWeight
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, otherLineWeight μ ≤ thetaSeries η l ∧ mainLineWeight μ - thetaSeries η l = windowBump η l μ
  projectiveConvolution : ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      realPlaceFourierKernel p (projectiveTestNodes p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (projectiveLineVector p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator mainLineWeight) (projectiveLineVector p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator otherLineWeight) (projectiveLineVector p d d' (2 : ZMod p))

/-- Every flat digit window admits main and secondary line weights realizing the three point convolution split. -/
theorem exists_three_point_convolution_split (h : FlatLocus p η l) : ∃ mainLineWeight otherLineWeight, IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight := by
  obtain ⟨a, b, hp, hm, s, hc⟩ := exists_three_point_window_weights h
  exact ⟨a, b, hp, hm, fun μ hμ ↦ ⟨(s μ hμ).1, (s μ hμ).2.1⟩, hc⟩

/-- Multiplying an indicator weight by a window or its complement restricts the weight to the intersection or difference, respectively. -/
theorem indicator_mul_window_and_complement (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ truncateAtLevel η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ truncateAtLevel η l).indicator γ := by
  constructor <;> ext x <;> by_cases x ∈ S <;> by_cases x ∈ truncateAtLevel η l <;> simp [windowIndicator, *]

variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

theorem IsThreePointConvolutionSplit.sum_pairing_le_pairing (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (h : FlatLocus p η l) (hA : truncateAtLevel η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator mainLineWeight) i μ - thetaSeries η l =
        successorDigitWeight η l j (windowUpperNNReal η l) (windowBump η l) i μ ∧
      successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator otherLineWeight) i μ - thetaSeries η l =
        successorDigitWeight η l j (windowUpperNNReal η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : recoverAtThreePoints p l - thetaSeries η l = windowUpperNNReal η l := by rw [recover_at_three_points_eq_upper_add h, add_tsub_cancel_right]
  simp only [successorDigitWeight, Pi.add_apply]
  by_cases hw : μ ∈ truncateAtLevel η l
  · have hm0 := tsub_eq_zero_of_le hm
    split_ifs <;> simp_all [windowIndicator, hA hw] <;> omega
  · have hSaturateInfSpec : windowBump η l μ = 0 := by simpa [hw] using (h.bump_le_and_pos_iff_mem μ).2
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ thetaSeries η l → S.indicator γ μ - thetaSeries η l = 0 := fun γ hγ ↦
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ ↦ bot_le) μ).trans hγ)
    split_ifs <;> simp [windowIndicator, hw, ind _ hm, hSaturateInfSpec, ind _ (by rw [← tsub_eq_zero_iff_le, hp, hSaturateInfSpec])]

/-- In the ambient set containing the window, the main weight times the bump equals the bump squared plus the theta contribution. -/
theorem IsThreePointConvolutionSplit.main_weight_mul_bump_eq (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (h : FlatLocus p η l)
    (hA : truncateAtLevel η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator mainLineWeight μ * windowBump η l μ : ℝ) = windowBump η l μ * windowBump η l μ + thetaSeries η l * windowBump η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ truncateAtLevel η l
  · have e : mainLineWeight μ = windowBump η l μ + thetaSeries η l := by
      rw [← hp, tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ (h.bump_le_and_pos_iff_mem μ).2.2 hw)).le]
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [show windowBump η l μ = 0 by simpa [hw] using (h.bump_le_and_pos_iff_mem μ).2]

variable [W.IsDense] (D : SingleDigitFiltrationSystem W)

private theorem pairing_eq_of_span_eq {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) :
    ∃ g : DigitRenamingGroup, ∀ γ, IsDigitWeight p γ → ∀ v, D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) =
      g • (D.B (.refl ℕ)).F γ (projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : IsLocallyUniform (commonRefinement (tensorFunctional p 0) (tensorFunctional p 1)) :=
    (uniform_of_distinct_digit_coordinates (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (equal_fiber_sizes_of_equiv (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, rfl, rfl⟩ := hc.exists_rename_pair_of_same_law he
  refine ⟨g, fun γ hγ v ↦ ?_⟩
  have line : constraintProjection p (.refl ℕ) (projectiveLineVector p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      projectiveLinearDigit (tensorFunctional p 0) (tensorFunctional p 1) v := by
    cases v with
    | infty => exact digit_linear_form_single_one _ 1
    | coe s =>
      simp only [projectiveLineVector, projectiveLinearDigit, hom_eval_add, digit_linear_form_smul, digit_linear_form_single_one, ZMod.natCast_zmod_val]; rfl
  have ne : projectiveLineVector p (Finsupp.single 0 1 : DigitVector p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [projectiveLineVector]
    | coe s => exact fun h ↦ by simpa [projectiveLineVector] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (locally_uniform_pair_iff.1 (projective_pair_uniform_and_equivalent hc v).1).1]
  cases v <;> rfl

theorem IsThreePointConvolutionSplit.specialFiberSingleDigitFiltration (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S)
    {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) :
    realPlaceFourierKernel p (projectiveTestNodes p) (fun v => D.specialFiberSingleDigitFiltration (S.indicator fun _ => l.toNNReal) (projectiveLinearDigit e e' v))
        (6 : ZMod p) =
      D.specialFiberSingleDigitFiltration (S.indicator mainLineWeight) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.specialFiberSingleDigitFiltration (S.indicator otherLineWeight) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : IsDigitWeight p (S.indicator fun _ ↦ l.toNNReal) := (IsDigitWeight.const _).nonneg_memLp_indicator hS
  obtain ⟨g, hg⟩ := pairing_eq_of_span_eq D he
  have key := hb.projectiveConvolution W.M (D.B (.refl ℕ)) _ _
    (linear_independent_distinct_basis_pair zero_ne_one) S hS
  rw [funext (hg _ hl), ← smul_fiber_eq_fiber_smul, key, smul_box_eq,
    ← hg _ (hb.hp.nonneg_memLp_indicator hS), ← hg _ (hb.hm.nonneg_memLp_indicator hS)]
  simp [projectiveLinearDigit]

theorem IsThreePointConvolutionSplit.binaryBlockVal (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (h : FlatLocus p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
    c • pairWindowBaseFiltration D η l j X Y ⊞₂
        endpointDigitPlaneConvolution D η l j (S.indicator fun _ => l.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
      degreeDefect D η l j c (S.indicator mainLineWeight) (carrylessLinearPairCombination 1 6 X Y) ⊞₂ degreeDefect D η l j c (S.indicator otherLineWeight) (carrylessLinearPairCombination 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := locally_uniform_pair_iff.1 hE
  have target_block_represents_sample := carryless_linear_pair_uniform_of_ne one_ne_zero 2 hE
  have eA : carrylessLinearPairCombination 1 6 X Y = carrylessLinearPairCombination 4 1 Y (carrylessLinearPairCombination 1 2 X Y) := funext fun ω ↦ by
    simp [carrylessLinearPairCombination]; module
  have hAB := eA ▸ carryless_linear_pair_uniform_of_ne (four_ne_zero_of_flat_locus h) 1 (joint_uniform_swap target_block_represents_sample)
  obtain ⟨hA, hB, -⟩ := locally_uniform_pair_iff.1 hAB
  set lo := fun i ↦ if i < j then c • windowIndicator η l else 0 with hlo
  have low : ∀ i, IsDigitWeight p (lo i) := fun i ↦ ((isDigitWeight_windowIndicator η l).smul c).isLeftConst_ite_le _
  have hLowerWindowWeights := fun i : ℕ ↦ (isDigitWeight_windowIndicator (p := p) η l).isLeftConst_ite_le (i < j)
  have hScaledPairBaseExpansion : c • pairWindowBaseFiltration D η l j X Y =
      weightedDigitFiltration D (j + 1) lo (carrylessLinearPairCombination 1 6 X Y) ⊞₂ weightedDigitFiltration D (j + 1) lo (carrylessLinearPairCombination 1 2 X Y) := by
    rw [pairWindowBaseFiltration, windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ ↦ isDigitWeight_windowIndicator η l) hX,
      weighted_digits_up_eq_zero_extend j.le_succ (fun _ ↦ isDigitWeight_windowIndicator η l) hY, smul_box_distrib,
      ← (weighted_digits_add_smul_pairing hLowerWindowWeights hLowerWindowWeights c hX).2.1, ← (weighted_digits_add_smul_pairing hLowerWindowWeights hLowerWindowWeights c hY).2.1]
    have e : (c • fun i ↦ if i < j then windowIndicator η l else 0) = lo :=
      funext fun i ↦ by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) (joint_uniform_swap target_block_represents_sample) (four_ne_zero_of_flat_locus h) 1,
      cone_box_comm (weightedDigitFiltration D (j + 1) lo Y),
      weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) hE one_ne_zero 2]
  have q0 {γ} (hγ : IsDigitWeight p γ) (i : ℕ) := (hγ.mul (complement_indicator_admissible η l)).isLeftConst_ite_le (i = 0)
  have hTopWindowWeightAdmissible {γ} (hγ : IsDigitWeight p γ) (i : ℕ) := (hγ.mul (isDigitWeight_windowIndicator η l)).isLeftConst_ite_le (i = j)
  have e : ∀ γ, successorDigitWeight η l j c γ = lo + ((fun i ↦ if i = 0 then γ * (1 - windowIndicator η l) else 0) +
      fun i ↦ if i = j then γ * windowIndicator η l else 0) := fun _ ↦ add_assoc _ _ _
  have hp := hb.hp.nonneg_memLp_indicator hS
  have hm := hb.hm.nonneg_memLp_indicator hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω ↦ 1 * (zmodBaseDigit p i ∘ X) ω + c' * (zmodBaseDigit p i ∘ Y) ω) = zmodBaseDigit p i ∘ carrylessLinearPairCombination 1 c' X Y :=
    fun c' i hi ↦ (digit_carryless_linear_pair_combination 1 c' X Y hi).symm
  rw [degreeDefect, degreeDefect, e, e, (weighted_pair_add_box_and_pairing D (δ := _ + _) (δ' := _ + _) low low (fun i ↦ (q0 hp i).add (hTopWindowWeightAdmissible hp i))
      (fun i ↦ (q0 hm i).add (hTopWindowWeightAdmissible hm i)) hAB).1, (weighted_pair_add_box_and_pairing D (q0 hp) (q0 hm) (hTopWindowWeightAdmissible hp) (hTopWindowWeightAdmissible hm) hAB).1,
    weighted_digits_single_weight D j.succ_pos _ hA, weighted_digits_single_weight D j.succ_pos _ hB,
    weighted_digits_single_weight D j.lt_succ_self _ hA, weighted_digits_single_weight D j.lt_succ_self _ hB, hScaledPairBaseExpansion, endpointDigitPlaneConvolution,
    (indicator_mul_window_and_complement S _).1, (indicator_mul_window_and_complement S _).2,
    hb.specialFiberSingleDigitFiltration D (S := S \ truncateAtLevel η l) (hS.diff measurableSet_Ioo) (uniform_digit_of_lt_length hE j.succ_pos),
    hb.specialFiberSingleDigitFiltration D (S := S ∩ truncateAtLevel η l) (hS.inter measurableSet_Ioo) (uniform_digit_of_lt_length hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self]
  simp only [indicator_mul_window_and_complement]

end
section
variable {j : ℕ} {η l : ℝ}

theorem zero_digit_eq_residue_of_val (c : ZMod p) : zmodBaseDigit p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c :=
  DigitFrameOperations.zero_digit_nat_lift_eq c
theorem zero_digit_of_prime_power_one : zmodBaseDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa using DigitFrameOperations.base_digit_nat_cast 1
theorem reduce_residue_vector_add (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a + b) = reduceFinsuppModPrime a + reduceFinsuppModPrime b :=
  SuccessorBasisFiltrations.reduce_residue_vector_add a b
theorem basis_coordinates_independent (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduceFinsuppModPrime (basisImage g a), reduceFinsuppModPrime (basisImage g b)] := by
  obtain ⟨reduceFinitaryAutomorphism, -, hb, -⟩ := exists_surjective_finitary_mod_prime (p := p) (n := j)
  have := (linear_independent_distinct_basis_pair (p := p) h).map' (reduceFinitaryAutomorphism g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_residue_basis_vector]
theorem reduced_basis_image_ne_zero (g : PrimePowerFinitaryAut p j) (a : ℕ) : reduceFinsuppModPrime (basisImage g a) ≠ 0 :=
  SuccessorBasisFiltrations.reduced_basis_image_ne_zero g a
omit [Fact p.Prime] in
theorem even_eval_determined_by_basis_pair {g : PrimePowerFinitaryAut p j} {a b : ℕ} {x : PrimePowerCoordinateModule p j} (h : x ∈ CoordinateSubspace g {a, b}) :
    IsDeterminedBy (evalEvenResidueVector x) (commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b))) := by
  simp only [CoordinateSubspace, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  simp only [evalEvenResidueVector, hom_eval_add, digit_linear_form_smul, commonRefinement, Prod.mk.injEq] at e ⊢
  rw [e.1, e.2]
/-- Lifts a prime residue to a prime power ring using its least natural representative. -/
abbrev liftResidueRepresentative (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
/-- Forms the two by two matrix whose rows have slopes six and two lifted to the prime power ring. -/
def testSlopeMatrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, liftResidueRepresentative j (6 : ZMod p); 1, liftResidueRepresentative j (2 : ZMod p)]
theorem is_unit_lifted_test_slope_sub (h : FlatLocus p η l) : IsUnit (liftResidueRepresentative j (6 : ZMod p) - liftResidueRepresentative j (2 : ZMod p)) := by
  rw [is_unit_iff_lowest_digit_ne_zero]
  intro z
  have e := lowest_digit_add (liftResidueRepresentative j (6 : ZMod p) - liftResidueRepresentative j (2 : ZMod p)) (liftResidueRepresentative j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, zero_digit_eq_residue_of_val, zero_digit_eq_residue_of_val] at e
  exact four_ne_zero_of_flat_locus h (by linear_combination e)
theorem is_unit_test_slope_matrix (h : FlatLocus p η l) : IsUnit (testSlopeMatrix p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, testSlopeMatrix, Matrix.det_fin_two_of]
  convert (is_unit_lifted_test_slope_sub h).neg using 1
  ring
structure Base (g : PrimePowerFinitaryAut p j) : Prop where
  main_line_eq_first_basis : basisImage g 0 + liftResidueRepresentative j (6 : ZMod p) • basisImage g 1 = residueBasisVector 0
  two : basisImage g 0 + liftResidueRepresentative j (2 : ZMod p) • basisImage g 1 = residueBasisVector 1
  sp : CoordinateSubspace g {0, 1} = CoordinateSubspace 1 {0, 1}

/-- Every flat digit window admits a finitary basis realizing the two test slopes in the standard coordinate plane. -/
theorem exists_test_slope_basis (h : FlatLocus p η l) : ∃ g : PrimePowerFinitaryAut p j, Base g := by
  obtain ⟨u, hu⟩ := is_unit_lifted_test_slope_sub h
  set mainSlopeLift := liftResidueRepresentative j (6 : ZMod p)
  set c2 := liftResidueRepresentative j (2 : ZMod p)
  obtain ⟨Y, hSecondBasisVectorFormula⟩ : ∃ Y : PrimePowerCoordinateModule p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (residueBasisVector 0 - residueBasisVector 1) := ⟨_, rfl⟩
  have hY : (mainSlopeLift - c2) • Y = residueBasisVector 0 - residueBasisVector 1 := by rw [hSecondBasisVectorFormula, smul_smul, ← hu, Units.mul_inv, one_smul]
  have hBasisOrProductIdentity := sub_add_cancel (residueBasisVector 0 : PrimePowerCoordinateModule p j) (mainSlopeLift • Y)
  have e2 : residueBasisVector 0 - mainSlopeLift • Y + c2 • Y = residueBasisVector 1 := by linear_combination (norm := module) -hY
  have w := linear_independent_distinct_basis_pair (p := p) zero_ne_one
  rw [← reduce_residue_basis_vector, ← reduce_residue_basis_vector, ← hBasisOrProductIdentity, ← e2, reduce_residue_vector_add, reduce_residue_vector_add, SuccessorBasisFiltrations.reduce_residue_vector_smul, SuccessorBasisFiltrations.reduce_residue_vector_smul, zero_digit_eq_residue_of_val, zero_digit_eq_residue_of_val] at w
  obtain ⟨g, hNonnegativeOrCompatible, g1⟩ := LiftBasisCoordinates.exists_aut_first_two_of_reduce_indep (a := residueBasisVector 0 - mainSlopeLift • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : residueBasisVector 0 ∈ CoordinateSubspace (1 : PrimePowerFinitaryAut p j) {0, 1} := mem_coordinate_submodule_iff_support 1 (by simp)
  have e1 : residueBasisVector 1 ∈ CoordinateSubspace (1 : PrimePowerFinitaryAut p j) {0, 1} := mem_coordinate_submodule_iff_support 1 (by simp)
  have hBasisSpanOrCardinality := hSecondBasisVectorFormula ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have hPairingOrBasisIdentity : basisImage g 0 + mainSlopeLift • basisImage g 1 = residueBasisVector 0 := by rw [hNonnegativeOrCompatible, g1]; exact hBasisOrProductIdentity
  have s2 : basisImage g 0 + c2 • basisImage g 1 = residueBasisVector 1 := by rw [hNonnegativeOrCompatible, g1]; exact e2
  have m : ∀ c, basisImage g 0 + c • basisImage g 1 ∈ CoordinateSubspace g {0, 1} := fun c ↦
    add_mem (mem_coordinate_submodule_iff_support g (by simp)) (Submodule.smul_mem _ c (mem_coordinate_submodule_iff_support g (by simp)))
  refine ⟨g, hPairingOrBasisIdentity, s2, coordinate_span_eq_of_mutual_mem ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, SuccessorBasisFiltrations.identity_basis_image]
  · exact ⟨hNonnegativeOrCompatible ▸ sub_mem e0 (Submodule.smul_mem _ _ hBasisSpanOrCardinality), g1 ▸ hBasisSpanOrCardinality⟩
  · exact ⟨hPairingOrBasisIdentity ▸ m _, s2 ▸ m _⟩
namespace Base
variable {g : PrimePowerFinitaryAut p j} (hg : Base g)
include hg
theorem even_input_zero_eq_main_line_eval : evenResidueInput p j 0 = fun ω => evalEvenResidueVector (basisImage g 0) ω + liftResidueRepresentative j (6 : ZMod p) * evalEvenResidueVector (basisImage g 1) ω := by
  funext ω
  show evalEvenResidueVector (residueBasisVector 0) ω = _
  rw [← hg.main_line_eq_first_basis]
  simp only [evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
theorem even_input_one_eq_other_line_eval : evenResidueInput p j 1 = fun ω => evalEvenResidueVector (basisImage g 0) ω + liftResidueRepresentative j (2 : ZMod p) * evalEvenResidueVector (basisImage g 1) ω := by
  funext ω
  show evalEvenResidueVector (residueBasisVector 1) ω = _
  rw [← hg.two]
  simp only [evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
theorem bundle_step_integral_eq_zero : windowLogLinearForm (testSlopeMatrix p j 0) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 0 := by
  rw [hg.even_input_zero_eq_main_line_eval]
  funext ω
  simp [windowLogLinearForm, testSlopeMatrix, Fin.sum_univ_two]
theorem test_matrix_second_row_eq_even_input_one : windowLogLinearForm (testSlopeMatrix p j 1) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 1 := by
  rw [hg.even_input_one_eq_other_line_eval]
  funext ω
  simp [windowLogLinearForm, testSlopeMatrix, Fin.sum_univ_two]
theorem local_of_determined_by : IsDeterminedBy (commonRefinement (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) (evenResiduePair p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), basisImage g l ∈ CoordinateSubspace (1 : PrimePowerFinitaryAut p j) {0, 1} := fun l hl ↦
    hg.sp ▸ mem_coordinate_submodule_iff_support g hl
  intro ω ω' e
  exact Prod.ext (even_eval_determined_by_basis_pair (m 0 (by simp)) ω ω' e) (even_eval_determined_by_basis_pair (m 1 (by simp)) ω ω' e)
theorem main_line_reduction_eq_first_basis : projectiveLineVector p (reduceFinsuppModPrime (basisImage g 0)) (reduceFinsuppModPrime (basisImage g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← reduce_residue_basis_vector, ← hg.1, reduce_residue_vector_add, SuccessorBasisFiltrations.reduce_residue_vector_smul, zero_digit_eq_residue_of_val]
  rfl
theorem other_line_reduction_eq_second_basis : projectiveLineVector p (reduceFinsuppModPrime (basisImage g 0)) (reduceFinsuppModPrime (basisImage g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← reduce_residue_basis_vector, ← hg.2, reduce_residue_vector_add, SuccessorBasisFiltrations.reduce_residue_vector_smul, zero_digit_eq_residue_of_val]
  rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem joint_uniform_rotate_triple {a : DigitSampleSpace → Γ} {b : DigitSampleSpace → Δ} {c : DigitSampleSpace → Θ} (h : IsLocallyUniform (commonRefinement (commonRefinement a b) c)) :
    IsLocallyUniform (commonRefinement b (commonRefinement a c)) :=
  uniform_comp_bijective h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
/-- Padding by the scaled shift partition makes the convolution invariant under adding the independent shift to the input. -/
theorem box_shift_eq_with_independent_padding [W.IsDense] [AddCommGroup Γ] {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • kernelPartitionFiltration W E) {L A : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement L Y) A))
    {y : W.M.F}
    (hN : IsNonpositiveOnFixedPoints y) (hy : IsFixedOverVariable Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • kernelPartitionFiltration W A = (y ⊞₂ x L) ⊞₂ ϱ • kernelPartitionFiltration W A := by
  obtain ⟨hLeftSubpairUniform, hCompanionInputUniform, i⟩ := locally_uniform_pair_iff.1 h
  have hL := (locally_uniform_pair_iff.1 hLeftSubpairUniform).1
  have hLeftShiftIndep := i.mono (determined_by_pair_left L Y) fun _ _ e ↦ e
  have iY := (locally_uniform_pair_iff.1 (joint_uniform_rotate_triple h)).2.2
  have hShiftPartitionFixedOverPair : IsFixedOverVariable (commonRefinement L A) (ϱ • kernelPartitionFiltration W A) :=
    ((fixed_over_variable_is_closed_cone A).1.smul ϱ _ (partitionFiltration_fixed_by_stabilizer hCompanionInputUniform.1)).mono (determined_by_pair_right L A)
  rw [← (box_dist_assoc_of_indep iY hN hy ((hx.idempotent_fixes_image (locally_uniform_pair_iff.1 (joint_uniform_add_keep_second (locally_uniform_pair_iff.2
      ⟨hL, hCompanionInputUniform, hLeftShiftIndep⟩))).1).mono fun _ _ e ↦ congrArg (fun z : Γ × Γ ↦ z.1 + z.2) e) hShiftPartitionFixedOverPair).2,
    ← (box_dist_assoc_of_indep iY hN hy ((hx.idempotent_fixes_image hL).mono (determined_by_pair_left L A)) hShiftPartitionFixedOverPair).2,
    (box_shift_eq_of_le_scaled_partition hx hle hL hLeftShiftIndep fun a ↦ a : x (fun ω ↦ L ω + A ω) ⊞₂ _ = _)]

/-- The padded indexed step is fixed by a renaming that shifts its first input and fixes the second input and padding variable. -/
private theorem indexed_step_box_invariant_under_shift [W.IsDense] {x y : (DigitSampleSpace → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (lx : Le x fun E => ϱ • kernelPartitionFiltration W E) (ly : Le y fun E => ϱ • kernelPartitionFiltration W E)
    {E₁ E₂ A : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) A)) {τ : DigitRenamingGroup}
    (t₁ : renameDigits τ E₁ = fun ω => E₁ ω + A ω) (t₂ : renameDigits τ E₂ = E₂) (tileEnd : renameDigits τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (indexedStep x y E₁ E₂ v ⊞₂ ϱ • kernelPartitionFiltration W A) = indexedStep x y E₁ E₂ v ⊞₂ ϱ • kernelPartitionFiltration W A := by
  obtain ⟨u, hCompanionInputUniform, i⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨l, c, -⟩ := projective_pair_uniform_and_equivalent u v
  obtain ⟨hEvenBasisCoordinateUniform, hSecondComponentMembership, -⟩ := locally_uniform_pair_iff.1 l
  rw [smul_box_eq, smul_comm τ ϱ, smul_partitionFiltration τ hCompanionInputUniform.1, tileEnd, indexedStep, smul_box_eq, hx.eqv τ _ hEvenBasisCoordinateUniform, hy.eqv τ _ hSecondComponentMembership]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact box_shift_eq_with_independent_padding hy.eqv ly hE (hx.replication_bound _ hEvenBasisCoordinateUniform) (hx.eqv.idempotent_fixes_image hEvenBasisCoordinateUniform)
  | coe s =>
    have t : renameDigits τ (projectiveLinearDigit (p := p) E₁ E₂ s) = fun ω ↦ projectiveLinearDigit (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω ↦ (congrArg₂ (· + _ * ·) (congrFun t₁ ω) (congrFun t₂ ω)).trans (add_right_comm ..)
    rw [t, show renameDigits τ (projectiveComplementDigit (p := p) E₁ E₂ s) = _ from t₂, cone_box_comm (x _), cone_box_comm (x _)]
    exact box_shift_eq_with_independent_padding hx.eqv lx (locally_uniform_pair_iff.2 ⟨l, hCompanionInputUniform, i.mono c fun _ _ e ↦ e⟩)
      (hy.replication_bound _ hSecondComponentMembership) (hy.eqv.idempotent_fixes_image hSecondComponentMembership)
end Shift

variable {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}
structure FiniteGradedFamilyFiltration (O : SuccessorFiltrationRealization D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : IsFixedOverVariable (evenResiduePair p j 0 1) u
  lift_eventually_shear_matched : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} c) u
  gradedTarget : O.gradedTarget u = c • (O.G' (residueBasisVector 0) ⊞₂ O.G' (residueBasisVector 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u (degreeDefect D η l j c a (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j c a' (evenResidueInput p j 1))
  shift : ∃ τ : DigitRenamingGroup, renameDigits τ (evenResidueInput p j 0) = (fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ∧
    renameDigits τ (evenResidueInput p j 1) = (fun ω => evenResidueInput p j 1 ω + evenResidueInput p j 2 ω) ∧ renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 ∧
    τ • (c • kernelPartitionFiltration W (evenResidueInput p j 2) ⊞₂ u) = c • kernelPartitionFiltration W (evenResidueInput p j 2) ⊞₂ u

theorem base_pair_with_third_uniform : IsLocallyUniform (commonRefinement (evenResiduePair p j 0 1) (evenResidueInput p j 2)) :=
  ((even_residue_pair_digit_relation zero_ne_one).commonRefinement (even_residue_coordinate_digit_relation 2)
    (by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff])).unitIntervalMeasure
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem graded_target_basis_pair_sum (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b) = O.gradedTarget (basisFiltrationSum G g {a, b}) := by
  rw [basisFiltrationSum, convolution_pair_of_ne hab,
    O.embedding_box_on_matched_closure h hG (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g a).stepBoxUnion_mem_sublattice (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g b).stepBoxUnion_mem_sublattice]
variable {O}
theorem projectiveConvolution {mainLineWeight otherLineWeight : ℝ → ℝ≥0} (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) {S : Set ℝ} (hS : MeasurableSet S)
    {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E => l.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) (6 : ZMod p)) := by
  have hE := two_standard_residue_inputs_uniform g zero_ne_one
  have hy := O.scaled_up_is_zero_weight_lift h hG l.toNNReal
  obtain ⟨hSelectedPairUniform, hThirdInputUniform, hBasePairIndepThird⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
  have ind := hBasePairIndepThird.mono hg.local_of_determined_by fun _ _ e ↦ e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine IsFixedOverVariable.mono (fun σ hσ ↦ ?_) hg.local_of_determined_by
    rw [smul_fiber_eq_fiber_smul]
    exact congrArg (realPlaceFourierKernel p (projectiveTestNodes p) · _) (funext fun v ↦
      (product_filtration_fixed_by_pair hx.is_equivariant_replication_family.eqv hy.is_equivariant_replication_family.eqv (projective_pair_uniform_and_equivalent hE v).1).mono (projective_pair_uniform_and_equivalent hE v).2.1 σ hσ)
  ·
    refine eventually_matched_of_coordinate_span_eq h hG hg.sp ?_
    convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p)
      (fun v _ ↦ (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    rw [constant_coordinate_weights_pair zero_ne_one, Finset.sum_const, recoverAtThreePoints, three_point_card h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.embedding_preserves_plane_convolution h hG g (projectiveTestNodes p) (6 : ZMod p),
      hb.projectiveConvolution _ O.Z _ _ (basis_coordinates_independent g zero_ne_one) S hS, hg.main_line_reduction_eq_first_basis, hg.other_line_reduction_eq_second_basis,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hg.sp,
      ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (three_point_card h).ge (six_not_mem_projective_test_nodes h)).1
    rw [hb.binaryBlockVal D h hS _ hE, frameTruncationSum, finset_box_fold_split_two] at n₁
    have n₂ := pair_matrix_equiv_residue_digit_model D (le_trans (by norm_num) h.seven_le_prime) hE (is_unit_test_slope_matrix (j := j) h)
      (γ := successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator mainLineWeight))
      (γ' := successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator otherLineWeight))
      (successor_digit_weight_admissible (hb.hp.nonneg_memLp_indicator hS))
      (successor_digit_weight_admissible (hb.hm.nonneg_memLp_indicator hS))
    rw [hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at n₂
    simp only [testSlopeMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_digit_of_prime_power_one, zero_digit_eq_residue_of_val] at n₂
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ (is_unit_test_slope_matrix (j := j) h)).1
    simp only [frameTruncationSum, finset_box_fold_split_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at e
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n₁ (relative_equiv_symm n₂)
  ·
    let τ : DigitRenamingGroup := asymptoticSlope _ evenIndexEmbedding (shearTransform p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : PrimePowerCoordinateModule p j, renameDigits τ (evalEvenResidueVector a) = fun ω ↦ evalEvenResidueVector a ω + (a 0 + a 1) * evenResidueInput p j 2 ω :=
      fun a ↦ by
        rw [rename_even_eval_eq_eval_aut, shear_transform_apply]
        funext ω
        simp only [evenResidueInput, evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
        ring
    have hLiftedSlopeDiffUnit := is_unit_lifted_test_slope_sub (j := j) h
    have hMainBasisCoordinateSum := congrArg (fun v : PrimePowerCoordinateModule p j ↦ v 0 + v 1) hg.main_line_eq_first_basis
    have k₂ := congrArg (fun v : PrimePowerCoordinateModule p j ↦ v 0 + v 1) hg.two
    generalize liftResidueRepresentative j (6 : ZMod p) = mainSlopeLift at hMainBasisCoordinateSum hLiftedSlopeDiffUnit
    generalize liftResidueRepresentative j (2 : ZMod p) = c2 at k₂ hLiftedSlopeDiffUnit
    simp at hMainBasisCoordinateSum k₂
    have S1 : basisImage g 1 0 + basisImage g 1 1 = 0 := hLiftedSlopeDiffUnit.mul_right_eq_zero.1 (by linear_combination hMainBasisCoordinateSum - k₂)
    have S0 : basisImage g 0 0 + basisImage g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : realPlaceFourierKernel p (projectiveTestNodes p) (fun _ ↦ l.toNNReal • kernelPartitionFiltration W (evenResidueInput p j 2)) (6 : ZMod p) =
        recoverAtThreePoints p l • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      let B := transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 2
      have top : B.top W = kernelPartitionFiltration W (evenResidueInput p j 2) := (even_basis_block_is_coordinate 1 2).top
      have := projective_conv_box_smul_common p ((projectiveTestNodes p).map (primePointEmbedding p)) (fun _ ↦ (0 : W.M.F))
        (primePointEmbedding p ((6 : ZMod p) : OnePoint (ZMod p))) B.opposite_pairs (fun _ _ ↦ (opposite_compatible_set_is_cone B.opposite_pairs).zero)
        (fun _ ↦ l.toNNReal)
      rw [projective_conv_zero, box_zero_left, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [box_zero_left] at this
      exact this
    have box := hx.lift_plane_convolution_box_indep h hG hE (projectiveTestNodes p) ind (fun _ ↦ l.toNNReal • kernelPartitionFiltration W (evenResidueInput p j 2))
      (fun _ _ ↦ (fixed_over_variable_is_closed_cone _).1.smul _ _ (partitionFiltration_fixed_by_stabilizer hThirdInputUniform.1)) (6 : ZMod p)
    rw [K] at box
    rw [cone_box_comm (recoverAtThreePoints p l • _), ← box, smul_fiber_eq_fiber_smul]
    exact congrArg (realPlaceFourierKernel p (projectiveTestNodes p) · _) (funext (indexed_step_box_invariant_under_shift hx.is_equivariant_replication_family hy.is_equivariant_replication_family hx.le hy.le
      (locally_uniform_pair_iff.2 ⟨hE, hThirdInputUniform, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end
section
variable {j : ℕ} {η l : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {u : ℕ → X} {x z : X} {c : ℝ}
/-- A common lower bound for pairing with a fixed point also holds for each finite barycenter. -/
theorem pairing_lower_bound_barycenter (h : ∀ i, c ≤ conePairing (u i) z) (N : ℕ) : c ≤ conePairing (localSubspaceOrderHom u N) z := by
  grw [← (uniform_barycenter_properties u N).1, ← Finset.card_nsmul_le_sum _ _ c fun i _ ↦ h i]
  simp
  field_simp
  rfl
omit [CompleteCAT0Space X] in
theorem pairing_lower_bound_of_tendsto (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ conePairing (u i) z) : c ≤ conePairing x z :=
  ge_of_tendsto' ((continuous_cone_pairing.tendsto _).comp $ lim.prodMk_nhds tendsto_const_nhds) h
end Cone

/-- Convolves the scaled graded base pair with the window bump filtration on the first reduced vector. -/
def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (a b : PrimePowerCoordinateModule p j) : O.T.N.F :=
  windowUpperNNReal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowBump η l) (reduceFinsuppModPrime a)
/-- Convolves the window bump lift on the first even input with the zero top weight lift on the second. -/
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) : W.M.F :=
  degreeDefect D η l j (windowUpperNNReal η l) (windowBump η l) (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j (windowUpperNNReal η l) 0 (evenResidueInput p j 1)

theorem pairing_le_embedding_pairing (O : SuccessorFiltrationRealization D η l G) (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.gradedTarget u) (O.gradedTarget u') :=
  O.pairing_le_embedding_pairing u u'
theorem embedding_preserves_filtration_norm (O : SuccessorFiltrationRealization D η l G) (u : W.M.F) : radialNorm (O.gradedTarget u) = radialNorm u :=
  O.embedding_preserves_filtration_norm u
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem lifted_prime_power_family_equivariant : IsEquivariantReplicationFamily (G.up (j + 1)) :=
  SuccessorBasisFiltrations.lifted_filtration_regular h hG
theorem graded_target_lifted_standard_pair {a b : ℕ} (hab : a ≠ b) :
    O.G' (residueBasisVector a) ⊞₂ O.G' (residueBasisVector b) = O.gradedTarget (G.up (j + 1) (evenResidueInput p j a) ⊞₂ G.up (j + 1) (evenResidueInput p j b)) := by
  simpa [basisFiltrationSum, convolution_pair_of_ne hab] using! graded_target_basis_pair_sum O h hG 1 hab
theorem digit_orthogonal_of_graded_box {a b : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) (hb : reduceFinsuppModPrime b ≠ 0) : O.Z.IsDigitOrthogonal
    (O.G' a ⊞₂ O.G' b) :=
  O.Z.is_fiber_cone_digit_orthogonal.cone.box _ (O.lifted_vector_is_negligible h hG ha) _ $ O.lifted_vector_is_negligible h hG hb
theorem lifted_digit_norm_sq {L : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform L) : radialNorm (G.up (j + 1) L) ^ 2 = j * windowLogWidth η :=
  hG.radial_norm_sq_eq_weighted_rank_sum h $ hL.comp $ equal_fiber_sizes_truncate j.le_succ
theorem lifted_digit_pairing_eq_zero {L L' : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform (commonRefinement L L')) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  rcases locally_uniform_pair_iff.1 hL with ⟨a, b, i⟩
  rcases lifted_prime_power_family_equivariant h hG with ⟨n, r⟩
  exact pairing_eq_zero_of_indep i (r _ a) (n.idempotent_fixes_image a) $ n.idempotent_fixes_image b
theorem graded_standard_pair_norm_sq : radialNorm (O.G' (residueBasisVector 0) ⊞₂ O.G' (residueBasisVector 1)) ^ 2 = 2 * (j * windowLogWidth η) :=
  ProjectiveLiftEstimates.two_lifted_basis_norm_sq O h hG 1
/-- The squared radial norm of the graded window pair is the scaled two coordinate norm plus the squared bump integral. -/
theorem graded_window_pair_norm_sq : radialNorm (gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)) ^ 2 =
    windowUpperNNReal η l ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η l μ * windowBump η l μ : ℝ) ∂logDigitMeasure p := by
  have w := @isDigitWeight_windowBump p _ η l
  have e := @reduced_standard_basis_ne_zero p _ j
  erw [radial_norm_sq_box, cone_pairing_smul_left,
    ((digit_orthogonal_of_graded_box O h hG (e 0) (e 1)).filtrationEntropyProfile w).1 _ (e 0),
    radial_norm_smul, mul_pow, graded_standard_pair_norm_sq O h hG, ← cone_pairing_self,
    O.Z.vector_pairing_eq_basis_pairing w w (e 0), O.slopeMeasure h hG]
  simp
omit hG in
/-- The concrete window pair has squared radial norm equal to the scaled two coordinate norm plus the squared bump integral. -/
theorem window_pair_model_norm_sq : radialNorm (windowPairModel D η l j) ^ 2 =
    windowUpperNNReal η l ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η l μ * windowBump η l μ : ℝ) ∂logDigitMeasure p := by
  have u := @two_standard_residue_inputs_uniform p _ j 1 0 1 zero_ne_one
  rcases locally_uniform_pair_iff.1 u with ⟨a, b, -⟩
  have w := @isDigitWeight_windowBump p _ η l
  have z := @IsDigitWeight.const p _ 0
  rw [← cone_pairing_self]
  refine (weighted_pair_add_box_and_pairing D (successor_digit_weight_admissible w) (successor_digit_weight_admissible z)
    (successor_digit_weight_admissible w) (successor_digit_weight_admissible z) u).2.trans ?_
  erw [successor_digit_pairing h w w a, successor_digit_pairing h z z b]
  simp
  ring
theorem eventually_matched_negate_coord_block (g : PrimePowerFinitaryAut p j) (a : ℕ) : IsEventuallyShearMatched G g (Finsupp.single a (-1)) ((transformedCoordinateBlock evenIndexEmbedding g a).negateInput W) := by
  rw [← LiftBasisCoordinates.signed_basis_neg_single_eq_complement]
  exact signed_model_eventually_shear_matched h hG _ _
omit [Fact p.Prime] [W.IsDense] h hG in
theorem inward_shear_preserves_base_span (i : ℕ) : CoordinateSubspace (shearFreshIntoBase p j i) {0, 1} = CoordinateSubspace 1 {0, 1} := by
  simp [CoordinateSubspace, basisImage, shearFreshIntoBase, shear_transform_apply]
theorem residue_pair_complement_shear_matched (i : ℕ) : IsEventuallyShearMatched G (shearFreshIntoBase p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (residuePairSumComplement W j (2 * i + 2) (2 * i + 3)) := by
  rw [← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one]
  exact (eventually_matched_negate_coord_block h hG _ _).box h hG $ eventually_matched_negate_coord_block h hG _ _
variable {O} {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
/-- Convolving with the theta scaled complement lowers the eventual matching weight from the recovered total to the window upper weight. -/
theorem eventually_matched_after_theta_cut (hu : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (recoverAtThreePoints p l)) u) (i : ℕ) :
    IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η l)) (boxReplicatedPairComplement j (thetaSeries η l) u i) := by
  refine eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i) ?_
  convert! (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu).box h hG
    ((residue_pair_complement_shear_matched h hG i).smul h hG (thetaSeries η l))
  simp [constant_coordinate_weights_pair zero_ne_one, recover_at_three_points_eq_upper_add h]
  abel
theorem eventually_le_rank_bound (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η l ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) (i : ℕ) :
    radialNorm (gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)) ^ 2 ≤ conePairing (O.gradedTarget (boxReplicatedPairComplement j (thetaSeries η l) u i)) (gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)) := by
  let g := shearFreshIntoBase p j i
  have M k := mem_shear_closure_of_eventually_matched $ eventually_matched_negate_coord_block h hG g k
  have c k m : conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g k).negateInput W)) (O.G' (basisImage g m)) =
      if k = m then -(j * windowLogWidth η) else 0 := by
    refine (O.embedding_pairing_on_matched_closure h hG (M k)
      (mem_shear_closure_of_eventually_matched $ SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g m)).trans ?_
    rcases hG.up_filtration_properties h j.le_succ with ⟨⟨a, -⟩, -, -, -, f, -⟩
    split_ifs with e
    · subst m
      have b := SuccessorBasisFiltrations.even_basis_eval_uniform g k
      have q := even_basis_block_is_coordinate g k
      have t := partition_compatible_of_disjoint ((a.idempotent_fixes_image b).on q.ge)
      rw [MetricCone.FlatLocus, q.top, cone_pairing_comm, f _ b, cone_pairing_comm] at t
      linarith
    · exact pairing_block_away_eq_zero (DigitBlock.replication_bound _).2 (DigitBlock.finitely_supported_top _).2 $
        a.equivariant_other_coord_outside_block g e
  have w := @isDigitWeight_windowBump p _ η l
  have a := hb.hp.nonneg_memLp_indicator hS
  have b := hb.hm.nonneg_memLp_indicator hS
  have e := @reduced_standard_basis_ne_zero p _ j
  have d := @(digit_orthogonal_of_graded_box O h hG (e 0) (e 1)).filtrationEntropyProfile
  erw [graded_window_pair_norm_sq O h hG, ← O.slopeMeasure h hG, gradedWindowPair,
    O.embedding_box_on_matched_closure h hG
      (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).stepBoxUnion_mem_sublattice
      ((residue_pair_complement_shear_matched h hG i).smul h hG _).stepBoxUnion_mem_sublattice,
    O.embedding_preserves_nnreal_smul, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one,
    O.embedding_box_on_matched_closure h hG (M 0) (M 1), hu.gradedTarget, cone_pairing_comm]
  grw [← pairing_sum_le_pairing_box, ← OrthogonalFiltrationGeometry.pairing_box_translate_expand,
    ← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box,
    cone_pairing_smul_right (thetaSeries η l), cone_pairing_comm _ (_ ⊞₂ _),
    ← OrthogonalFiltrationGeometry.pairing_box_translate_expand]
  simp only [cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, graded_standard_pair_norm_sq O h hG,
    ← @reduce_residue_basis_vector p _ j,
    (d a).1 _ (e 0), (d b).1 _ (e 1),
    cone_pairing_comm (O.Z.F (windowBump η l) _), (d w).1 _ (e 0),
    O.Z.vector_pairing_eq_basis_pairing a w (e 0)]
  grw [← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box]
  have hm := O.Z.measure_compl_digit_interval
  have E := integral_congr_ae $ Eventually.mono (mem_ae_iff.2 hm) fun _ ↦ hb.main_weight_mul_bump_eq h hA
  rw [integral_add (by simpa using (w.mul w).integrable_of_moment_or_weight hm)
    ((w.integrable_of_moment_or_weight hm).const_mul _), integral_const_mul] at E
  simp (disch := omega) [← (@shear_fresh_into_base_images p j i).2.2, g, (O.totalValuation h hG w g _ 0).2, c,
    O.Z.pairing_F_F_eq_zero_of_independent b w (basis_coordinates_independent g one_ne_zero),
    ↓E, recover_at_three_points_eq_upper_add h]
  linarith
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η l)
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j)
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η l) u = Φ

theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η l ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O u Φ := by
  have a := hb.hp.nonneg_memLp_indicator hS
  have a' := hb.hm.nonneg_memLp_indicator hS
  rcases isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime])
    (successor_digit_weight_admissible a) (successor_digit_weight_admissible a') (thetaSeries η l)
    hu.fix hu.tendsto_of_approximation (ξ := windowPairModel D η l j) $ by
      unfold windowPairModel
      symm
      congr 1 <;> refine weighted_digits_eq_of_eq_on_interval D
        (fun i ↦ (successor_digit_weight_admissible ?_ i).subtractProfiles measurable_const)
        (successor_digit_weight_admissible ?_) (fun _ hi _ t ↦ ?_) (even_residue_coordinate_digit_relation _).unitIntervalMeasure
      exacts [a, isDigitWeight_windowBump .., (hb.sum_pairing_le_pairing h hA hi t).1,
        a', .const 0, (hb.sum_pairing_le_pairing h hA hi t).2]
  with ⟨C, hc⟩
  choose r _ hr hx using hc
  let ξ := gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)
  let v := boxReplicatedPairComplement j (thetaSeries η l) u
  let b m := localSubspaceOrderHom fun i ↦ v (m+i)
  let δ (N : ℕ) := √(C / (N+1))
  have T : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  have M := eventually_matched_after_theta_cut h hG hu.lift_eventually_shear_matched
  have A m := IsEventuallyShearMatched.local_subspace_mem_closed h hG fun i ↦ M (m+i)
  have bound m N : dist (O.gradedTarget (b m N)) ξ ≤ δ N ∧ r m N ≤ δ N := by
    have L := pairing_lower_bound_barycenter (fun i ↦ eventually_le_rank_bound h hG hb hS hA hu (m+i)) N
    erw [← embedding_preserves_matched_averages h hG O.T fun i ↦ (M (m+i)).stepBoxUnion_mem_sublattice] at L
    have H := hr m N
    rw [window_pair_model_norm_sq h, ← graded_window_pair_norm_sq O h hG] at H
    have e := dist_sq_eq_norm_sq_sub_pairing (O.gradedTarget (b m N)) ξ
    rw [embedding_preserves_filtration_norm] at e
    constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith
  have tg m := tendsto_iff_dist_tendsto_zero.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (bound m N).1) T
  have iso m n i k := O.embedding_dist_eq_on_matched_closure h hG
    (A m i).stepBoxUnion_mem_sublattice (A n k).stepBoxUnion_mem_sublattice
  rcases cauchySeq_tendsto_of_complete (u := b 0) $ by
    simpa only [Metric.cauchySeq_iff, b, v, iso] using (tg 0).cauchySeq
  with ⟨Φ, t⟩
  have F : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ := by
    intro g I hg hd
    rcases @exists_translate_dist_sq_eq_two_norm_sq p j I with ⟨m, hm⟩
    have tm := t.congr_dist (f₂ := b m) $ by
      simpa only [b, v, iso, dist_self] using (tg 0).dist (tg m)
    refine tendsto_nhds_unique ((tm.const_smul g).congr fun N ↦ ?_) tm
    refine (isometry_map_weighted_barycenter _ _ _ (by intros; positivity) (by simp; field_simp) (isometry_smul _ g)).trans ?_
    congr 1
    funext i
    exact complement_box_fixed_off_pair_union hu.fix _ (m+i) _ I hg $ Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩
  have td := tendsto_iff_dist_tendsto_zero.1 t
  refine ⟨Φ, mem_closure_of_tendsto t (.of_forall (A 0)),
    tendsto_nhds_unique ((O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _).comp t) (tg 0),
    F, le_antisymm ?_ (ray_dist_nonneg ..), fun hF ↦ ?_⟩
  · refine ge_of_tendsto' (by simpa using td.add (T.add T)) fun N ↦ (hx 0 N Φ F).trans ?_
    grw [dist_comm, add_assoc, (bound 0 N).2]
  let P := restrictToDigitInterval W (thetaSeries η l) u
  have pc i := (fixed_over_variable_is_closed_cone (evenResiduePair p j 0 1)).elim fun K C ↦ proj_closed_cone_properties K C (v i)
  have eq i := threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix (thetaSeries η l)
  simp [inward_shear_complement_eq_residue_sum, projFixedOverVariable] at eq
  simp [v, boxReplicatedPairComplement, ← eq] at pc
  have L := pairing_lower_bound_of_tendsto t fun N ↦ pairing_lower_bound_barycenter (fun i ↦ (pc (0+i)).2.1.ge) N
  let R := thetaSeries η l * radialNorm (kernelPartitionFiltration W (evenResiduePair p j 0 1)) + radialNorm u
  have nb i : radialNorm (v i) ≤ R := by
    unfold v boxReplicatedPairComplement R
    rw [← inward_shear_complement_eq_residue_sum, ← (inward_shear_block_is_base_residue_pair i).top,
      (opposite_box_norm_pairing_dist (block_complement_box_top_zero _)).1, ← radial_norm_smul, ← dist_left_box_eq_radial_norm u (_ • _)]
    exact dist_triangle_left _ _ u
  have H : radialNorm Φ ^ 2 ≤ conePairing P Φ := by
    refine le_of_tendsto_of_tendsto' ((t.dist tendsto_const_nhds).pow 2)
      (by simpa using (td.const_mul R).const_add _) fun N ↦ ?_
    erw [← (weighted_barycenter_pairing_bounds _ _ _ (by intros; positivity) (by simp; field_simp)).2]
    grw [← Finset.mul_sum, Finset.sum_le_card_nsmul _ _ (conePairing P Φ + R * dist _ Φ) ?_]
    · simp
      field_simp
      rfl
    intro i _
    grw [← (pc (0+i)).2.2.1 Φ hF, ← nb (0+i)]
    exact sub_le_iff_le_add'.1 $ cone_pairing_sub_le_norm_mul_dist ..
  apply dist_le_zero.1
  nlinarith [dist_sq_eq_norm_sq_sub_pairing P Φ, cone_pairing_comm Φ P]
end
section
variable {j : ℕ} {η l : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {B : DigitFiltrationModel p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : DigitVector p}
theorem coordinate_functional_admissible (i : ℕ) : IsFiniteNonzeroCovector p (Finsupp.lapply i) := coordinate_covector_is_finite i
theorem flat_locus_of_nonzero_digit_coordinate (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.FlatLocus (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  (B.opposite_pairs hγ (coordinate_functional_admissible i) hd).is_split_along_iff_flat_locus.1
    ((hy.filtrationEntropyProfile hγ).2.2 d _ (coordinate_functional_admissible i) hd)
theorem digit_orthogonal_box_assoc (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) (hy' : B.IsDigitOrthogonal y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  rw [cone_box_comm _ y', ← FlatLocus.box_assoc_on_compatible_points
    (B.opposite_pairs hγ (coordinate_functional_admissible i) hi)
    (flat_locus_of_nonzero_digit_coordinate hγ hy' hi) (flat_locus_of_nonzero_digit_coordinate hγ hy hi), cone_box_comm y' y]
/-- A coordinate separating two independent digit vectors lets the two digit orthogonal parts be convolved together before the digit parts. -/
theorem box_exchange_of_separating_coordinate (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) (hy' : B.IsDigitOrthogonal y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have hn : d' ≠ 0 := by simpa using ind.ne_zero 1
  have a := coordinate_functional_admissible (p := p) i
  have o := B.opposite_pairs hγ a hd
  have f := flat_locus_of_nonzero_digit_coordinate hγ hy hd
  have f' := flat_locus_of_nonzero_digit_coordinate hγ hy' hd
  have q : MetricCone.FlatLocus (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.FlatLocus, cone_pairing_comm, B.pairing_F_F_eq_zero_of_independent hγ hγ ind,
      B.pairing_F_H_eq_zero_of_annihilates hγ hγ a hn hd', add_zero]
  have e := FlatLocus.box_assoc_on_compatible_points o (FlatLocus.box o f' q) f
  have e' := FlatLocus.box_assoc_on_compatible_points o (FlatLocus.box o f' f) q
  grind only [cone_box_comm, digit_orthogonal_box_assoc]
end DigitFiltrationModel
omit [Fact p.Prime] in
theorem compl_coord_partition_rename_disjoint {γ : DigitRenamingGroup} {I J : Finset RichIndex} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : DigitSampleSpace}
    (h : complCoordPartition J a b) : complCoordPartition J (γ.1 a) (γ.1 b) := by
  rw [← PartitionSupport.complCoord_move_disjoint hγ hd.symm]
  simpa only [HasSpliceSupportBounds.partition_move_iff, Equiv.symm_apply_apply] using h
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {u Φ : W.M.F}
omit h hG in
theorem ConfigurationConvergence.replication_bound (hΦ : ConfigurationConvergence O u Φ) : IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨_, _, R⟩ := exists_finite_digit_comparison_frame W j 2
  have adm := @successor_digit_weight_admissible p _ η l j (windowUpperNNReal η l)
  have a := adm (isDigitWeight_windowBump η l)
  have b := adm (.const 0)
  have reg := @weighted_digit_filtration_regular p _ W D _ (j + 1)
  have x := reg a
  have y := reg b
  have d := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  have e :=
    (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
      (d.fixed_off_of_depends_on (product_filtration_fixed_by_pair x.eqv y.eqv d.unitIntervalMeasure))).trans hΦ.tendsto_of_approximation
  simpa using IsReductionCompatible.replication_bound R.opposite_pairs
    (R.opposite_pairs.is_split_along_box (R.weighted_even_digit_opposite_compatible D a two_pos)
      (R.weighted_even_digit_opposite_compatible D b one_lt_two)) e
    (product_filtration_nonnegative x y d.unitIntervalMeasure) R.inv 0
include h hG
theorem act_on_graded_lifted_vector (g : PrimePowerFinitaryAut p j) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    O.T.b.actOnFiltration2 g (O.G' a) = O.G' (g.1 a) := by
  simp only [SuccessorFiltrationRealization.G', SuccessorFiltrationRealization.gradedTarget,
    O.T.ultralimit_embedding_equivariant, even_basis_action_apply,
    (lifted_prime_power_family_equivariant h hG).eqv.equivariance_eval_even_vector g ha]
theorem ConfigurationConvergence.move (hΦ : ConfigurationConvergence O u Φ) (g : PrimePowerFinitaryAut p j) : asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} (windowUpperNNReal η l) ∧
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • Φ) = gradedWindowPair O (basisImage g 0) (basisImage g 1) ∧ (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
  refine ⟨by simpa using coordinateMatchedClosure.move h hG hΦ.mem_coordinate_matched_closure g, ?_,
    by simpa only [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock, inv_smul_smul] using hΦ.on⟩
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant,
    ← SuccessorFiltrationRealization.gradedTarget, hΦ.gradedTarget]
  simp only [gradedWindowPair, ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 0),
    ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 1),
    ← O.realization_step_equivariant h hG (isDigitWeight_windowBump η l) g (reduced_standard_basis_ne_zero 0),
    SubspaceSystemAction.actOnFiltration2, map_filtration_convolution, map_filtration_smul]
theorem lifted_basis_mem_shear_closure (O : SuccessorFiltrationRealization D η l G) (g : PrimePowerFinitaryAut p j) (a : ℕ) :
    G.up (j + 1) (evalEvenResidueVector (basisImage g a)) ∈ shearMatchedClosure G g :=
  mem_shear_closure_of_eventually_matched (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g a)
/-- The graded target of the convolution of four lifted coordinate filtrations is the grouped convolution of their graded basis terms. -/
theorem graded_target_box_of_two_basis_pairs (g : PrimePowerFinitaryAut p j) (a b c d : ℕ) :
    (O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b)) ⊞₂ (O.G' (basisImage g c) ⊞₂ O.G' (basisImage g d)) =
    O.gradedTarget ((G.up (j + 1) (evalEvenResidueVector (basisImage g a)) ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g b))) ⊞₂
      (G.up (j + 1) (evalEvenResidueVector (basisImage g c)) ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g d)))) := by
  have m := lifted_basis_mem_shear_closure h hG O g
  have k := (shear_matched_closure_is_closed_cone h hG g).1
  simp (disch := solve_by_elim [m, k.box]) only
    [SuccessorFiltrationRealization.G', O.embedding_box_on_matched_closure h hG]

/-- The graded window pair is invariant under the outward shear after convolution with the fresh window pair. -/
theorem graded_window_pair_shear_box (i : ℕ) :
    gradedWindowPair O (residueBasisVector 0 + residueBasisVector (2 * i + 2)) (residueBasisVector 1 + residueBasisVector (2 * i + 3)) ⊞₂
      gradedWindowPair O (residueBasisVector (2 * i + 2)) (residueBasisVector (2 * i + 3)) =
      gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ⊞₂ gradedWindowPair O (residueBasisVector (2 * i + 2)) (residueBasisVector (2 * i + 3)) := by
  let r := 2 * i + 2
  let s := 2 * i + 3
  let g := shearBaseIntoFresh p j i
  obtain ⟨a, b, f⟩ := @shear_base_into_fresh_images p j i
  have c := f r (by omega) (by omega)
  have ind (g : PrimePowerFinitaryAut p j) := basis_coordinates_independent g (show 0 ≠ r by omega)
  have li₀ := ind 1
  simp [basisImage] at li₀
  have li := ind g
  have nz := b ▸ reduced_basis_image_ne_zero g 1
  rw [a, c] at li
  have orth {a b} ha hb :=
    O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _ (digit_orthogonal_of_graded_box O h hG (a := a) (b := b) ha hb)
  have n := @reduced_standard_basis_ne_zero p _ j
  have k := orth (n r) (n s)
  have grad := graded_target_box_of_two_basis_pairs h hG (O := O)
  have e₁ := grad g 0 1 r s
  simp (disch := omega) only [g, a, b, c, f, evalEvenResidueVector, hom_eval_add] at e₁
  have le := (hG.up_filtration_properties h j.le_succ).2.1
  have u := lifted_prime_power_family_equivariant h hG
  have e := product_filtration_mono u u u.eqv u.eqv le le _ _
    ((even_residue_pair_digit_relation zero_ne_one).commonRefinement
      (even_residue_pair_digit_relation (show r ≠ s by omega))
      (even_coordinate_pair_support_disjoint (by omega))).unitIntervalMeasure
  have hψ := @isDigitWeight_windowBump p _ η l
  simp only [gradedWindowPair]
  rw [box_exchange_of_separating_coordinate hψ (orth (by simpa using li.ne_zero 0) nz) k li (i := 0),
    box_exchange_of_separating_coordinate hψ (orth (n 0) (n 1)) k li₀ (i := 0),
    reduce_residue_vector_add, O.Z.vector_basis_shear_box hψ li₀, ← smul_box_distrib, ← smul_box_distrib, e₁.trans ((congrArg O.gradedTarget e).trans (grad 1 0 1 r s).symm)] <;>
    first | rfl | simp [reduce_residue_vector_add, reduce_residue_basis_vector]
theorem ConfigurationConvergence.flat (hΦ : ConfigurationConvergence O u Φ) (i : ℕ) :
    asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i * baseFreshPairSwap p j i) • Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ =
    Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ := open coordinateMatchedClosure Finset Submodule in by
  let σ := baseFreshPairSwap p j i
  let τ := shearFreshIntoBase p j i
  let r := 2 * i + 2
  let s := 2 * i + 3
  obtain ⟨a, b, fixed⟩ := @shear_base_into_fresh_images p j i
  have c := fixed r (by omega) (by omega)
  have d := fixed s (by omega) (by omega)
  have f := @shear_fresh_into_base_images p j i
  have swap := @pair_swap_basis_images p j i
  have f₀ := (basis_image_mul_apply τ σ 0).trans ((congrArg τ.1 swap.1).trans f.1)
  have f₁ := (basis_image_mul_apply τ σ 1).trans ((congrArg τ.1 swap.2.1).trans f.2.1)
  obtain ⟨ha, ea, -⟩ := hΦ.move h hG (τ * σ)
  obtain ⟨hc, ec, -⟩ := hΦ.move h hG σ
  have x := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (f₀.trans a.symm) (f₁.trans b.symm)) ha
  have y := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (swap.1.trans c.symm) (swap.2.1.trans d.symm)) hc
  have z := finiteCoordinateSubmodule h hG (g' := 1) (coordinate_pair_span_eq_of_images_eq swap.1 swap.2.1) hc
  have hd : Disjoint ({0, 1} : Finset ℕ) {r, s} := by simp [r, s]
  let S : Finset ℕ := {0, 1} ∪ {r, s}
  have span : CoordinateSubspace 1 S = CoordinateSubspace (shearBaseIntoFresh p j i) S := by
    apply eq_of_forall_ge_iff
    intro P
    simp only [CoordinateSubspace, span_le, Set.subset_def, Set.forall_mem_image,
      S, Finset.mem_coe, forall_mem_union, forall_mem_insert, mem_singleton, forall_eq, a, b, c, d]
    exact and_congr_left fun ⟨c, d⟩ ↦ and_congr (P.add_mem_iff_left c).symm (P.add_mem_iff_left d).symm
  have mem := hΦ.mem_coordinate_matched_closure
  apply O.embedding_inj_on_matched_closure h hG (mem_closure_of_shear_matched (box h hG hd x y))
    (mem_closure_of_shear_matched (finiteCoordinateSubmodule h hG span (box h hG hd mem z)))
  simp (disch := exact mem_closure_of_shear_matched (by assumption)) only
    [O.embedding_box_on_matched_closure h hG, ea, ec, hΦ.gradedTarget, f₀, f₁]
  rw [swap.1, swap.2.1, graded_window_pair_shear_box h hG]

theorem ConfigurationConvergence.idempotent_fixes_image (hΦ : ConfigurationConvergence O u Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨J, r⟩ := γ.2
  obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j (J ∪ evenCoordinatePairSupport p j 0 1)
  obtain ⟨hJ, h₀⟩ := Finset.disjoint_union_right.1 (hm m le_rfl)
  let σ := baseFreshPairSwap p j m
  let τ := shearFreshIntoBase p j m
  obtain ⟨a, b, c, d, f⟩ := @pair_swap_basis_images p j m
  obtain ⟨A, B, fix⟩ := @shear_fresh_into_base_images p j m
  have img {a b} (e : basisImage σ a = residueBasisVector b) :
      basisImage (τ * σ) a = basisImage τ b := congrArg τ.1 e
  have rel := @even_residue_pair_digit_relation p _ j (2 * m + 2) (2 * m + 3) (by omega)
  have keep := congrArg₂ (· + ·) hγ (Renaming.rename_eq_of_disjoint_support r hJ.symm rel.dependsOn_of_digit_relation)
  have s := transformed_even_pair_block_is σ zero_ne_one
  rw [a, b] at s
  have hx := (DigitBlock.partition_iff_of_coordPartition (s.symm.trans rel.is) (off_block_setoid_eq_of_pair_images (by omega) c d f) _).1
    (hΦ.move h hG _).2.2
  have t := transformed_even_pair_block_is (τ * σ) zero_ne_one
  simp only [(img a).trans A, (img b).trans B, evalEvenResidueVector, hom_eval_add] at t
  have off := off_block_setoid_eq_of_pair_images (by omega) ((img c).trans (fix 0 (by omega) (by omega)))
    ((img d).trans (fix 1 (by omega) (by omega))) fun l a b c d ↦ (img (f l a b c d)).trans (fix l c d)
  have hy := smul_eq_self_of_block_fiber_preserving (hΦ.move h hG _).2.2
    (fun ω ↦ t ▸ by
      simpa only [Pi.add_apply, renameDigits, Function.comp_apply, Equiv.symm_apply_apply]
        using! (congrFun keep (γ.1 ω)).symm)
    fun a b e ↦ off ▸ compl_coord_partition_rename_disjoint r hJ (off ▸ e)
  have fl := hΦ.flat h hG m
  have e := congrArg (γ • ·) fl
  rw [smul_box_eq, smul_box_eq, hy, standard_block_on_iff_supported.1 hx γ J r hJ] at e
  have away := hΦ.on.complCoordPartition h₀
  apply dist_eq_zero.1
  rw [← (box_dist_assoc_of_away (hΦ.replication_bound.g _) hx
    (standard_block_outside_iff.2 (away.g r hJ)) (standard_block_outside_iff.2 away)).1,
    cone_box_comm _ (γ • Φ), cone_box_comm _ Φ, ← e, fl, dist_self]
end
section
variable {j : ℕ} {η l : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

theorem exists_renaming_of_fiber_card_eq {Γ : Type} [Fintype Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (h' : IsLocallyUniform E') :
    ∃ g : DigitRenamingGroup, renameDigits g E = E' :=
  conj' h.1 h'.1 fun c ↦ (h.2 c).trans (h'.2 c).symm
theorem ray_equiv_rename_digits (g : DigitRenamingGroup) {Ξ x y : W.M.F} (h : IsReductionCompatible Ξ x y) : IsReductionCompatible (g • Ξ) (g • x) (g • y) := by
  unfold IsReductionCompatible commonRayDistance at h ⊢
  simpa only [← smul_comm g _ Ξ, ← smul_box_eq, _root_.dist_smul] using h
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {u Φ : W.M.F}
include h hG
/-- A converged configuration convolved with the third lifted input equals its swapped configuration convolved with the second lifted input. -/
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second (hΦ : ConfigurationConvergence O u Φ) : Φ ⊞₂ windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 2) =
    asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) := by
  have ub := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have R i := ub.smul (windowUpperNNReal η l) _ (U i)
  have mv := hΦ.move h hG (coordinateSwapAutomorphism p j 1 2)
  have M := coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure
  have s₀ : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have s₁ : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  have sU := coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F i := (lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 1 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 1 2) b) :=
    (box_dist_assoc_of_indep ((even_residue_coordinate_digit_relation 0).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation (by norm_num)) (by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]))
      ((lifted_prime_power_family_equivariant h hG).replication_bound _ (even_residue_coordinate_digit_relation 0).unitIntervalMeasure) (F 0) ha hb).2
  have k a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero (j := j) a))
  have e a b := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero (j := j) a) (reduced_standard_basis_ne_zero (j := j) b))
  apply O.embedding_inj_on_matched_closure h hG (ub.box _ M _ (R 2)) (ub.box _ sU _ (R 1))
  rw [O.embedding_box_on_matched_closure h hG M (R 2), O.embedding_box_on_matched_closure h hG sU (R 1),
    O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul, hΦ.gradedTarget, mv.2.1, s₀, s₁, gradedWindowPair, gradedWindowPair, digit_orthogonal_box_assoc (isDigitWeight_windowBump η l) (e 0 1) (k 2) (reduced_standard_basis_ne_zero 0),
    digit_orthogonal_box_assoc (isDigitWeight_windowBump η l) (e 0 2) (k 1) (reduced_standard_basis_ne_zero 0), ← smul_box_distrib, ← smul_box_distrib]
  simp only [SuccessorFiltrationRealization.G', SuccessorFiltrationRealization.gradedTarget]
  rw [← (embedding_preserves_matched_geometry h hG O.T (U 0) (U 1)).2.1, ← (embedding_preserves_matched_geometry h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (embedding_preserves_matched_geometry h hG O.T (U 0) (U 2)).2.1, ← (embedding_preserves_matched_geometry h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (determined_by_pair_left _ _)) ((F 2).mono (determined_by_pair_right _ _)), cone_box_comm (G.up _ (evenResidueInput p j 1)),
    c ((F 2).mono (determined_by_pair_right _ _)) ((F 1).mono (determined_by_pair_left _ _))]
theorem ConfigurationConvergence.split (hΦ : ConfigurationConvergence O u Φ) : Φ = windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := by
  set g := asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)
  have n := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η l)
  have A i := n.replication_bound _ (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have B i := n.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have e₀ : renameDigits g (evenResidueInput p j 0) = evenResidueInput p j 0 := by rw [rename_even_eval_eq_eval_aut]; exact congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 0)
  have e₂ : renameDigits g (evenResidueInput p j 1) = evenResidueInput p j 2 := by rw [rename_even_eval_eq_eval_aut]; exact congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 1)
  have hComplementSupported : IsFixedOverVariable (evenResiduePair p j 0 2) (g • Φ) := by
    have := (hΦ.idempotent_fixes_image h hG).smul g
    rwa [show renameDigits g (evenResiduePair p j 0 1) = commonRefinement (renameDigits g (evenResidueInput p j 0)) (renameDigits g (evenResidueInput p j 1)) from rfl, e₀, e₂]
      at this
  have hLimitFixedOverSwappedPair : IsFixedOverVariable (evenResiduePair p j 1 0) Φ :=
    (hΦ.idempotent_fixes_image h hG).mono fun _ _ e ↦ Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = projFixedOverVariable (evenResiduePair p j 1 0) (windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 2) ⊞₂ Φ) := by
        rw [proj_box_eq_proj_right_of_indep ((even_residue_coordinate_digit_relation 2).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation one_ne_zero) (by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]))
          (fun _ _ e ↦ e)
          (A 2) (B 2) hLimitFixedOverSwappedPair, projFixedOverVariable, proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) hLimitFixedOverSwappedPair]
    _ = projFixedOverVariable (evenResiduePair p j 1 0) (windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ g • Φ) := by
        rw [cone_box_comm, hΦ.box_lifted_third_eq_swap_box_second h hG, cone_box_comm]
    _ = _ := by
        rw [proj_joint_box_of_indep ((even_residue_coordinate_digit_relation 1).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation (by norm_num)) (by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]))
          (determined_by_pair_left _ _) (A 1) (B 1) hComplementSupported, ← e₀, ← smul_proj_over_variable, e₀,
          (show IsFixedOverVariable (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ) from
            (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1) g e₀]
theorem ConfigurationConvergence.lift (hΦ : ConfigurationConvergence O u Φ) {a a' : ℝ → ℝ≥0} (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) a a' u) :
    O.Lift (windowUpperNNReal η l) (windowBump η l) (extendOnVariableOrbit (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := projFixedOverVariable (evenResidueInput p j 0) Φ
  have hψ := isDigitWeight_windowBump (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 (even_residue_pair_digit_relation (p := p) (j := j) zero_ne_one).unitIntervalMeasure
  have hLeftFiltrationGenerated : IsFixedOverVariable (evenResidueInput p j 0) y := (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1
  obtain ⟨eqv, hOrbitExtensionAtBase⟩ := orbit_extension_equivariant_of_uniform u₀ hLeftFiltrationGenerated
  set q := extendOnVariableOrbit (evenResidueInput p j 0) y
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η l)
  have a₁ := hScaledLiftEquivariant.replication_bound _ u₁
  have b₁ := hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁
  have hResultingRelation := (lifted_prime_power_family_equivariant h hG).eqv
  have cf {Γ : Type} (Z : DigitSampleSpace → Γ) := (fixed_over_variable_is_closed_cone (X := W.M.F) Z).1
  have ny : IsNonpositiveOnFixedPoints y := by
    rw [nonpositive_on_fixed_iff_proj_eq_zero, ← (invariant_part_box_of_indep ind.symm a₁ b₁ hLeftFiltrationGenerated).1, ← sp, ← nonpositive_on_fixed_iff_proj_eq_zero]
    exact hΦ.replication_bound
  have is_equivariant_replication_family : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL ↦ by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, hOrbitExtensionAtBase]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have hSpecialFiberCompatible a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero (j := j) a))
  have hLiftPairingFormula : ∀ L, IsLocallyUniform L → conePairing (q L) (G.up (j + 1) L) = windowUpperNNReal η l * (j * windowLogWidth η) := fun L hL ↦ by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, ← hResultingRelation g _ u₀, pairing_smul_eq, hOrbitExtensionAtBase,
      ← indep_box_pairing_eq_right ind.symm a₁ b₁ hLeftFiltrationGenerated (hResultingRelation.idempotent_fixes_image u₀), ← sp,
      ← (embedding_preserves_matched_geometry h hG O.T (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) (U 0)).2.2]
    have opposite_pairs := O.Z.opposite_pairs hψ (coordinate_functional_admissible 0) (d := reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (by simp [reduce_residue_basis_vector])
    have k := O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero (p := p) (j := j) 0)
    change conePairing (O.gradedTarget Φ) (O.G' (residueBasisVector 0)) = _
    rw [hΦ.gradedTarget, gradedWindowPair, cone_pairing_comm, MetricCone.FlatLocus.pairing_sum_le_pairing_box opposite_pairs (flat_locus_of_nonzero_digit_coordinate hψ (O.Z.is_fiber_cone_digit_orthogonal.cone.smul _ _
        (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1))) (by simp [reduce_residue_basis_vector]))
        (flat_locus_of_nonzero_digit_coordinate hψ k (by simp [reduce_residue_basis_vector])), (k.filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0), cone_pairing_smul_right,
      cone_box_comm,
      pairing_left_box, embedding_preserves_filtration_norm, lifted_digit_norm_sq h hG u₀,
      show conePairing (O.G' (residueBasisVector 0)) (O.G' (residueBasisVector 1)) = _ from (embedding_preserves_matched_geometry h hG O.T (U 0) (U 1)).2.2]
    simp [show conePairing (G.up (j + 1) (evenResidueInput p j 0)) (G.up (j + 1) (evenResidueInput p j 1)) = 0 from
      lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun E ↦ windowUpperNNReal η l • kernelPartitionFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i₂⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
    have pl : IsFixedOverFiniteDigits (recoverAtThreePoints p l • kernelPartitionFiltration W (evenResidueInput p j 2) ⊞₂ u) :=
      IsFixedOverVariable.fixed_over_finite_digits_of_local (Z := commonRefinement (evenResiduePair p j 0 1) (evenResidueInput p j 2)) ((cf _).box _
        (((cf _).smul _ _ (partitionFiltration_fixed_by_stabilizer secondTableWidth.1)).mono (determined_by_pair_right _ _)) _ (hu.fix.mono (determined_by_pair_left _ _)))
      base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ pl (thetaSeries η l)
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i₂.symm hu.fix (recover_at_three_points_eq_upper_add h ▸ le_add_self), recover_at_three_points_eq_upper_add h,
      add_tsub_cancel_right, hΦ.cut (hΦ.idempotent_fixes_image h hG), sp, ← hOrbitExtensionAtBase, smul_box_eq, smul_box_eq, smul_comm, smul_comm τ,
      smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u₀,
      hResultingRelation τ _ u₁, t₀, t₁, t₂, cone_box_comm, cone_box_comm (_ • kernelPartitionFiltration W _)] at e
    have u₃ : IsLocallyUniform (commonRefinement (commonRefinement (evenResidueInput p j 1) fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) (evenResidueInput p j 2)) :=
      uniform_comp_bijective base_pair_with_third_uniform (f := fun x ↦ ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x ↦ ((x.1.2 - x.2, x.1.1), x.2), fun _ ↦ by simp, fun _ ↦ by simp⟩)
    have hSecondBaseInputUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 u₃).1).2.1
    obtain ⟨-, hRotatedPairUniform, i₁⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (base_pair_with_third_uniform (p := p) (j := j)))
    have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 0 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 0 2) b) :=
      box_dist_assoc_of_indep i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (windowUpperNNReal η l) _ (partitionFiltration_fixed_by_stabilizer secondTableWidth.1)).mono (determined_by_pair_right (evenResidueInput p j 0) _)
    have f₀ := (eqv.idempotent_fixes_image u₀).mono (determined_by_pair_left _ (evenResidueInput p j 2))
    have f₁ := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono (determined_by_of_comp (evenResiduePair p j 0 2) fun x ↦ x.1 + x.2)
    have base : (q fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ⊞₂ windowUpperNNReal η l • kernelPartitionFiltration W (evenResidueInput p j 2) =
        q (evenResidueInput p j 0) ⊞₂ windowUpperNNReal η l • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, cone_box_comm _ (q _), cone_box_comm _ (q _)]
      exact (box_shift_eq_with_independent_padding hScaledLiftEquivariant.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul (windowUpperNNReal η l)) u₃ (is_equivariant_replication_family.replication_bound _ hSecondBaseInputUniform)
        (eqv.idempotent_fixes_image hSecondBaseInputUniform)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_renaming_of_fiber_card_eq hRotatedPairUniform hE
    obtain rfl : renameDigits g (evenResidueInput p j 0) = E := funext fun ω ↦ congrArg Prod.fst (congrFun hg ω)
    obtain rfl : renameDigits g (evenResidueInput p j 2) = E' := funext fun ω ↦ congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u₀, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨hψ, is_equivariant_replication_family, le, hLiftPairingFormula, ?_, fun L hL ↦ ?_⟩
  · have e : O.gradedTarget Φ = windowUpperNNReal η l • O.G' (residueBasisVector 1) ⊞₂ O.gradedTarget y := by
      rw [← O.T.embedding_preserves_nnreal_smul, sp]
      exact O.embedding_box_on_matched_closure h hG ((shear_matched_closure_is_closed_cone h hG 1).1.smul _ _ (U 1))
        (hOrbitExtensionAtBase ▸ mem_shear_closure_of_eventually_matched (eventually_matched_single_of_pairing h hG 1 0 eqv le hLiftPairingFormula))
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off : ∀ {x : W.M.F}, IsFixedOverVariable (evenResidueInput p j 0) x → (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W x := fun hx ↦ by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 (((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hx).complCoordPartition (by simp [even_residue_coord_eq_iff]))
    have par {x} hx := (compatible_of_opposite_pair_member (x := x) opposite_pairs hx).flat_locus_smul_directions (windowUpperNNReal η l)
    rw [hΦ.gradedTarget, gradedWindowPair, smul_box_distrib, ← digit_orthogonal_box_assoc hψ (hSpecialFiberCompatible 0) (hSpecialFiberCompatible 1) (reduced_standard_basis_ne_zero 0), cone_box_comm _ (O.gradedTarget y)] at e
    rw [hOrbitExtensionAtBase, ← reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← MetricCone.FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs (windowUpperNNReal η l))
      (par (pairwise_split _ (off hLeftFiltrationGenerated)).1) (par ((opposite_compatible_set_is_cone opposite_pairs).box _
        ((opposite_compatible_set_is_cone opposite_pairs).smul _ _ (pairwise_split _ (off (hResultingRelation.idempotent_fixes_image u₀))).1) _
        (O.weighted_line_compatible_with_erase h hG hψ 1 1 (reduced_standard_basis_ne_zero 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    have p₁ := weighted_digit_filtration_regular (D := D) (j := j + 1)
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η l) hψ)
    have p₂ := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η l) (IsDigitWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← truncation_sum_equivariant _ g _ u₀, degreeDefect, ← p₁.eqv g _ u₀, hOrbitExtensionAtBase]
    refine ray_equiv_rename_digits g (le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t ↦ ?_) hΦ.tendsto_of_approximation.le) (ray_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have x₀ := (cf _).smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₀).2
    have x₁ := (cf _).smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, IsNonpositiveOnFixedPoints a → IsFixedOverVariable (evenResidueInput p j 1) a → IsNonpositiveOnFixedPoints (a ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 1)) →
        IsFixedOverVariable (evenResidueInput p j 0) b →
          projFixedOverVariable (evenResidueInput p j 0) ((a ⊞₂ b) ⊞₂ t • evenPairTruncationSum W j) = b ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 0) :=
      fun hAtomlessLaw fa na' fb ↦ by
        have secondFixedFiltrationWitness := (cf _).box _ fb _ x₀
        rw [evenPairTruncationSum, cone_box_comm (truncationSumFiltration W _ _), smul_box_distrib,
          (box_product_identities_of_indep ind.symm hAtomlessLaw ((truncation_sum_nonnegative_and_fixed u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e ↦ e) na' ((cf _).box _ fa _ x₁) secondFixedFiltrationWitness, projFixedOverVariable,
          proj_eq_self_of_mem_closed_convex ((cf _).is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) secondFixedFiltrationWitness]
    rw [← pr a₁ b₁ (((((O.up_is_zero_weight_lift h hG).smul h hG (windowUpperNNReal η l)).tendsto_of_approximation _ u₁).zmodBaseDigit u₁ hp
        (successor_digit_weight_admissible ((IsDigitWeight.const 0).smul _))).1 t) hLeftFiltrationGenerated,
      ← pr ((weighted_digit_filtration_regular p₂).replication_bound _ u₁) ((weighted_digit_filtration_regular (D := D) p₂).eqv.idempotent_fixes_image u₁)
        (((relative_equiv_refl _ _).zmodBaseDigit u₁ hp p₂).1 t) (p₁.eqv.idempotent_fixes_image u₀), ← sp,
      cone_box_comm (weightedDigitFiltration D _ _ (evenResidueInput p j 1))]
    exact ((lipschitzWith_proj_closed_convex ((cf _).is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end
end Shukta.DigitFiltrations.FiniteDigitModels

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
  [W.IsDense]

open FiniteDigitModels in
/-- A successor lift with a constant weight on a containing set yields a bump lift through restriction of the three point convolution. -/
theorem SuccessorFiltrationRealization.exists_window_bump_lift_from_test (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : truncateAtLevel η l ⊆ S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η l) (windowBump η l) q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η l)
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E => windowUpperNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨mainLineWeight, otherLineWeight, hb⟩ := exists_three_point_convolution_split h
  obtain ⟨g, hg⟩ := exists_test_slope_basis h
  have hu := projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := exists_limit_of_valuation_cauchy h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE ↦ ?_⟩
  have h₀ := two_standard_residue_inputs_uniform g (a := 0) (b := 1) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := h₀.exists_rename_pair_of_same_law hE
  have hG' := (lifted_prime_power_family_equivariant h hG).eqv.smul
  have hF : IsFixedOverVariable (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ) :=
    proj_mem_closed_geodesic_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) Φ
  have hl := hq.lift_box_eq_projective_pair h hG h₀ _ (is_unit_test_slope_matrix h) (6 : ZMod p)
    (show zmodBaseDigit p 0 (liftResidueRepresentative j (6 : ZMod p)) = 6 * zmodBaseDigit p 0 1 by
      rw [zero_digit_of_prime_power_one, mul_one]; exact zero_digit_eq_residue_of_val 6)
  rw [← ProjectiveLiftEstimates.rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (hG' _) h₀, ← hl, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one,
    (orbit_extension_equivariant_of_uniform (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 base_pair_with_third_uniform).1).1 hF).2,
    show indexedStep x _ (renameDigits σ _) (renameDigits σ _) = fun v ↦ σ • indexedStep x _ _ _ v from
    funext fun v ↦ (ProjectiveLiftEstimates.rename_projective_filtration_pair hx.is_equivariant_replication_family.eqv (hG' _) h₀ σ v).symm, ← smul_fiber_eq_fiber_smul,
    ← smul_restrictToDigitInterval _ (hu.fix.fixed_over_finite_digits_of_local (locally_uniform_pair_iff.1 base_pair_with_third_uniform).1.1),
    hΦ.cut (hΦ.idempotent_fixes_image h hG), cone_box_comm, ← hΦ.split h hG]

end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations.ShiftedDigitProjections

open MetricCone CompleteCAT0Space

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

theorem box_translate_swap_middle {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.box_translate_swap_middle ha hb hc hd

theorem eq_of_norm_sq_sum_le_pairing {x y : X} (h : radialNorm x ≤ radialNorm y) (h' : radialNorm y ^ 2 ≤ conePairing x y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing (by nlinarith [pow_le_pow_left₀ (radial_norm_nonneg x) h 2])

end Cone

section ValuedFiltration

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem convolution_pair_of_ne {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    finsetBoxFold {a, b} u = u a ⊞₂ u b := FiniteDigitModels.convolution_pair_of_ne h u

theorem pairing_box_left_smul_self (x y : M.F) (c : ℝ≥0) : conePairing x (c • x ⊞₂ y) = c * radialNorm x ^ 2 + conePairing x y := by
  rw [(two_generator_cone_is_additive x y).add (c • x) ⟨c, 0, by simp [box_zero_right]⟩ y ⟨0, 1, by simp [cone_box_comm, box_zero_right]⟩
    x ⟨1, 0, by simp [box_zero_right]⟩, cone_pairing_smul_right, cone_pairing_self]

/-- Compatible comparison frames for every finite prefix yield a squared norm and ray distance bound for the two barycenter limits. -/
theorem limit_norm_sq_add_ray_dist_sq_le {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (localSubspaceOrderHom x) atTop (𝓝 x₀))
    (hy : Tendsto (localSubspaceOrderHom y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ prefixComparisonRay disjointShiftFiltration, ValuedFiltration.IsOppositeFiltration prefixComparisonRay disjointShiftFiltration ∧ (∀ i ≤ N, ValuedFiltration.IsSplitAlongFiltration prefixComparisonRay disjointShiftFiltration (y i) ∧ IsReductionCompatible prefixComparisonRay (x i) (y i)) ∧
      commonRayDistance Ξ x₀ y₀ ≤ commonRayDistance prefixComparisonRay x₀ y₀) : radialNorm x₀ ^ 2 + commonRayDistance Ξ x₀ y₀ ^ 2 ≤ radialNorm y₀ ^ 2 := by
  have key N : radialNorm (localSubspaceOrderHom x N) ^ 2 +
      max (commonRayDistance Ξ x₀ y₀ - dist x₀ (localSubspaceOrderHom x N) - dist (localSubspaceOrderHom y N) y₀) 0 ^ 2 ≤ radialNorm (localSubspaceOrderHom y N) ^ 2 := by
    obtain ⟨prefixComparisonRay, disjointShiftFiltration, ho, hk, hle⟩ := h N
    have b := barycenter_norm_sq_add_ray_dist_sq_le ho (fun i ↦ (hk _ (min_le_right i N)).1)
      (fun i ↦ (hk _ (min_le_right i N)).2) N
    have e (z : ℕ → M.F) : localSubspaceOrderHom (fun i ↦ z (min i N)) N = localSubspaceOrderHom z N :=
      FiniteDigitModels.filtration_average_congr_prefix fun i hi ↦ by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (commonRayDistance Ξ x₀ y₀ - dist x₀ (localSubspaceOrderHom x N) - dist (localSubspaceOrderHom y N) y₀) 0 ≤
        commonRayDistance prefixComparisonRay (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) := max_le (by
          linarith [ray_dist_triangle prefixComparisonRay x₀ (localSubspaceOrderHom x N) y₀, ray_dist_triangle prefixComparisonRay (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) y₀,
            ray_dist_le_dist prefixComparisonRay x₀ (localSubspaceOrderHom x N), ray_dist_le_dist prefixComparisonRay (localSubspaceOrderHom y N) y₀]) (ray_dist_nonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (ray_dist_nonneg Ξ x₀ y₀)] at this

end ValuedFiltration

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem exists_renaming_of_fiber_card_eq {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (h' : IsLocallyUniform E') : ∃ g : DigitRenamingGroup, renameDigits g E = E' :=
  FiniteDigitModels.exists_renaming_of_fiber_card_eq h h'

theorem indep_of_joint_local_uniform {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) : Indep E E' :=
  (locally_uniform_pair_iff.1 h).2.2

theorem locally_uniform_fst_of_pair {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform E := (locally_uniform_pair_iff.1 h).1

theorem locally_uniform_snd_of_pair {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform E' :=
  (locally_uniform_pair_iff.1 h).2.1

theorem joint_uniform_add_keep_second [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement E fun ω => E ω + E' ω) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem joint_uniform_snd_add [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement E' fun ω => E ω + E' ω) :=
  CoordinateShears.joint_uniform_swap (DigitCombination.joint_uniform_add_keep_second h)

theorem indep_coordinate_and_remaining_tuple {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → Γ}
    (h : IsLocallyUniform fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indep_of_joint_local_uniform (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt a fun _ ↦ Γ))

end Vars

section Model

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

theorem common_ray_distance_rename_digits (g : DigitRenamingGroup) (Ξ x y : W.M.F) : commonRayDistance (g • Ξ) (g • x) (g • y) = commonRayDistance Ξ x y := by
  simp only [commonRayDistance, FilteredSubspaceSystem.smul_eq_act_on_filtration]
  congr 1; funext t
  rw [← W.filtration_action_nnreal_smul, ← W.filtration_action_box, ← W.filtration_action_box, (W.filtration_action_isometry g).dist_eq]

end Model

end Shukta.DigitFiltrations.ShiftedDigitProjections

namespace Shukta.DigitFiltrations.ShiftedDigitProjections

open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

/-- Pairing a filtration fixed over the first input with an independent joint partition reduces to pairing with the first partition. -/
private theorem pairing_joint_partition_eq_left {Δ Θ : Type} {Z : DigitSampleSpace → Δ} {Z' : DigitSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : IsFixedOverVariable Z y) :
    conePairing y (kernelPartitionFiltration W (commonRefinement Z Z')) = conePairing y (kernelPartitionFiltration W Z) := by
  rw [(partition_joint_eq_box_of_indep h).1, cone_box_comm, cone_pairing_comm,
    DigitCombination.pairing_box_right_of_indep h.symm (partitionFiltration_replication_bound h.2.1) (partitionFiltration_fixed_by_stabilizer h.2.1) (partitionFiltration_fixed_by_stabilizer h.1) hy, cone_pairing_comm]

theorem exists_extension_with_compatible_pair {a c : (DigitSampleSpace → Γ) → W.M.F} (ha : IsEquivariantReplicationFamily a) (hc : IsEquivariantReplicationFamily c) (flat : Le c c)
    (compl : ∀ E, IsLocallyUniform E → a E ⊞₂ c E = kernelPartitionFiltration W E) {E E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform (commonRefinement E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, IsFixedOverVariable E v → MetricCone.FlatLocus (a E') a' v) ∧
      (∀ x, IsFixedOverVariable E' x → IsNonpositiveOnFixedPoints x → conePairing x (kernelPartitionFiltration W E') ≤ conePairing x (a E') + conePairing x (c E') → MetricCone.FlatLocus (a E') a' x) ∧
      ∀ b, IsFixedOverVariable (fun ω => E ω + E' ω) b → IsNonpositiveOnFixedPoints b →
        conePairing b (kernelPartitionFiltration W fun ω => E ω + E' ω) ≤ conePairing b (c fun ω => E ω + E' ω) → MetricCone.FlatLocus (a E') a' b := by
  obtain ⟨u1, hSecondComponentWitness, ind⟩ := locally_uniform_pair_iff.1 hE
  have hSumIndepSecondOfJointUniform := (indep_of_joint_local_uniform (joint_uniform_snd_add hE)).symm
  have hFirstInputIndepSum := indep_of_joint_local_uniform (joint_uniform_add_keep_second hE)
  obtain ⟨Z, -, i0⟩ := exists_uniform_indep_of_local Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up i0.symm
  obtain ⟨B₁, hB₁, hFirstLiftOffBlock⟩ := u1.exists_lift_of_slice_tuple_mem_up ind
  obtain ⟨B₂, hB₂, hSecondLiftOffBlock⟩ := hSecondComponentWitness.exists_lift_of_slice_tuple_mem_up ind.symm
  obtain ⟨B₃, hComplementLiftWitness, hSumLiftOffBlock⟩ := hSecondComponentWitness.exists_lift_of_slice_tuple_mem_up hSumIndepSecondOfJointUniform.symm
  obtain ⟨B₄, hFirstSumLiftSupport, hFirstSumLiftOffBlock⟩ := u1.exists_lift_of_slice_tuple_mem_up hFirstInputIndepSum
  have fc := hc.eqv.idempotent_fixes_image hSecondComponentWitness
  have fa := ha.eqv.idempotent_fixes_image hSecondComponentWitness
  have hPartitionFiltrationFixed := partitionFiltration_fixed_by_stabilizer (W := W) u1.1
  have hPartitionComparison := partitionFiltration_replication_bound (W := W) u1.1
  have hBlockSupportOfFactor {y : W.M.F} {Δ : Type} {Z : DigitSampleSpace → Δ} (hy : IsFixedOverVariable Z y) (h : IsDeterminedBy Z (commonRefinement E E')) : B.IsFinitelySupportedSubspace y :=
    (hy.mono h).on hB.ge
  have fst : IsDeterminedBy E (commonRefinement E E') := fun _ _ ↦ congrArg Prod.fst
  have snd : IsDeterminedBy E' (commonRefinement E E') := fun _ _ ↦ congrArg Prod.snd
  have zero {B' : DigitBlock} {F : (DigitSampleSpace → Γ) → W.M.F} {e y} (hF : IsEquivariantReplicationFamily F) (he : IsLocallyUniform e) (h : B'.Is e)
      (hy : DigitBlock.IsOffDivisor W B' y) : conePairing y (F e) = 0 :=
    (cone_pairing_comm _ _).trans (pairing_block_away_eq_zero (hF.replication_bound e he) ((hF.eqv.idempotent_fixes_image he).on h.ge) hy)
  set setupCost := kernelPartitionFiltration W E ⊞₂ c E' with hxc
  have top : a E' ⊞₂ setupCost = DigitBlock.top W B := by
    rw [hB.top, (partition_joint_eq_box_of_indep ind).1, ← compl E' hSecondComponentWitness, hxc,
      cone_box_comm, ← (box_dist_assoc_of_away hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge)
      (fc.complCoordPartition hFirstLiftOffBlock) (fa.complCoordPartition hFirstLiftOffBlock)).2, cone_box_comm (c E')]
  have cm := complementPair ⟨ha.replication_bound E' hSecondComponentWitness, hBlockSupportOfFactor fa snd⟩
    ⟨replication_bound_box_away hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge) (fc.complCoordPartition hFirstLiftOffBlock)
      (hc.replication_bound E' hSecondComponentWitness), (block_fixed_set_is_closed_cone B).1.box _ (hBlockSupportOfFactor hPartitionFiltrationFixed fst) _ (hBlockSupportOfFactor fc snd)⟩ top
  refine ⟨_, cm.1, fun v statusFlagWeight ↦ ?_, fun x hx hParallelToFirstPair hle ↦ ?_, fun b hb nb hle ↦ ?_⟩
  · rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 v (hBlockSupportOfFactor statusFlagWeight fst), hB.top, pairing_joint_partition_eq_left ind statusFlagWeight]
    linarith [zero ha hSecondComponentWitness hB₂ (statusFlagWeight.complCoordPartition hSecondLiftOffBlock),
      zero hc hSecondComponentWitness hB₂ (statusFlagWeight.complCoordPartition hSecondLiftOffBlock), pairing_sum_le_pairing_box v (kernelPartitionFiltration W E) (c E')]
  · rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 x (hBlockSupportOfFactor hx snd), hB.top,
      partitionFiltration_eq_of_mutual_factor (Z' := commonRefinement E' E) (fun _ _ e ↦ by simp_all) fun _ _ e ↦ by simp_all,
      pairing_joint_partition_eq_left ind.symm hx]
    linarith [(cone_pairing_comm _ _).trans (pairing_block_away_eq_zero hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge) (hx.complCoordPartition hFirstLiftOffBlock)), pairing_sum_le_pairing_box x (kernelPartitionFiltration W E) (c E')]
  · have hu := hBlockSupportOfFactor hb fun _ _ ↦ congrArg fun z : Γ × Γ ↦ z.1 + z.2
    have split : setupCost = a E ⊞₂ (c (fun ω ↦ E ω + E' ω) ⊞₂ c E') := by
      rw [flat E E' hE, hxc, ← compl E u1, cone_box_comm (a E),
        cone_box_comm (c E ⊞₂ a E), cone_box_comm (a E), cone_box_comm (c E) (c E'),
        (box_dist_assoc_of_away (hc.replication_bound E' hSecondComponentWitness) (fc.on hB₂.ge)
      ((hc.eqv.idempotent_fixes_image u1).complCoordPartition hSecondLiftOffBlock) ((ha.eqv.idempotent_fixes_image u1).complCoordPartition hSecondLiftOffBlock)).2]
    rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 b hu, hB.top,
      partitionFiltration_eq_of_mutual_factor (Z' := commonRefinement (fun ω ↦ E ω + E' ω) E')
        (fun _ _ e ↦ by
          simp only [commonRefinement, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        fun _ _ e ↦ by simp_all [commonRefinement],
      pairing_joint_partition_eq_left hSumIndepSecondOfJointUniform hb, ← hxc, split]
    linarith [zero ha hSecondComponentWitness hComplementLiftWitness (hb.complCoordPartition hSumLiftOffBlock),
      zero hc hSecondComponentWitness hComplementLiftWitness (hb.complCoordPartition hSumLiftOffBlock),
      zero ha u1 hFirstSumLiftSupport (hb.complCoordPartition hFirstSumLiftOffBlock),
      pairing_sum_le_pairing_box b (a E) (c (fun ω ↦ E ω + E' ω) ⊞₂ c E'),
      pairing_sum_le_pairing_box b (c fun ω ↦ E ω + E' ω) (c E')]

/-- Projection of a convolution over independent inputs is computed from the corresponding fixed over variable components. -/
theorem proj_box_eq_of_indep_inputs {a c x b : (DigitSampleSpace → Γ) → W.M.F} (ha : IsEquivariantReplicationFamily a) (hc : IsEquivariantReplicationFamily c) (hx : IsEquivariantReplicationFamily x) (hb : IsEquivariantReplicationFamily b)
    (hxb : IsEquivariantReplicationFamily fun E => x E ⊞₂ b E) (flat : Le c c) (hSourceFamilyFlat : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, IsLocallyUniform E → x (fun ω => -E ω) = x E) (compl : ∀ E, IsLocallyUniform E → a E ⊞₂ c E = kernelPartitionFiltration W E)
    (add : ∀ E, IsLocallyUniform E → conePairing (x E) (kernelPartitionFiltration W E) ≤ conePairing (x E) (a E) + conePairing (x E) (c E))
    (disjoint_base_supports : ∀ E, IsLocallyUniform E → conePairing (b E) (kernelPartitionFiltration W E) ≤ conePairing (b E) (c E)) (ϱ : ℝ≥0) {E E' : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform (commonRefinement E E')) :
    projFixedOverVariable E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', opposite_pairs, p₁, p₂, p₃⟩ := exists_extension_with_compatible_pair ha hc flat compl hE
  obtain ⟨v₁, v₂, i₀⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨-, v₃, i₁⟩ := locally_uniform_pair_iff.1 (joint_uniform_add_keep_second hE)
  have i₂ := indep_of_joint_local_uniform (joint_uniform_snd_add hE)
  set T : DigitSampleSpace → Γ := fun ω ↦ E ω + E' ω with hT
  have fa := (fixed_over_variable_is_closed_cone E').1.smul ϱ _ (ha.eqv.idempotent_fixes_image v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [cone_box_comm, (box_dist_assoc_of_indep i₂.symm (hxb.replication_bound _ v₃) (hxb.eqv.idempotent_fixes_image v₃) (hx.eqv.idempotent_fixes_image v₂) fa).2,
      cone_box_comm _ (x E')]
  have selectTaggedRow : MetricCone.FlatLocus (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(box_dist_assoc_of_indep i₂ (hx.replication_bound _ v₂) (hx.eqv.idempotent_fixes_image v₂) (hx.eqv.idempotent_fixes_image v₃) (hb.eqv.idempotent_fixes_image v₃)).2,
      cone_box_comm (x E'), hSourceFamilyFlat E E' hE]
    exact ((p₁ _ (hx.eqv.idempotent_fixes_image v₁)).box opposite_pairs
      (p₂ _ (hx.eqv.idempotent_fixes_image v₂) (hx.replication_bound _ v₂) (add _ v₂))).box opposite_pairs
      (p₃ _ (hb.eqv.idempotent_fixes_image v₃) (hb.replication_bound _ v₃) (disjoint_base_supports _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω ↦ -E ω) T (DigitProbabilityLemmas.locally_uniform_comp_equiv (joint_uniform_add_keep_second hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := fixed_over_variable_is_closed_cone (X := W.M.F) E
  rw [projFixedOverVariable, proj_eq_of_pairing_eq_on_cone K.1 K.2 (z' := x E) fun v statusFlagWeight ↦ ?_]
  · exact proj_eq_self_of_mem_closed_convex (K.1.is_nonempty_closed_geodesic_convex K.2) (hx.eqv.idempotent_fixes_image v₁)
  rw [re, cone_pairing_comm, (selectTaggedRow.flat_locus_smul_directions ϱ).pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero opposite_pairs ϱ) ((p₁ v statusFlagWeight).flat_locus_smul_directions ϱ), sh,
    cone_pairing_comm v, cone_pairing_comm v, pairing_eq_zero_of_indep i₀.symm ((ha.replication_bound _ v₂).smul ϱ) fa statusFlagWeight, add_zero,
    cone_box_comm, DigitCombination.pairing_box_right_of_indep i₁.symm (hxb.replication_bound _ v₃) (hxb.eqv.idempotent_fixes_image v₃) (hx.eqv.idempotent_fixes_image v₁) statusFlagWeight]

end Shukta.DigitFiltrations.ShiftedDigitProjections

namespace Shukta.DigitFiltrations.ShiftedDigitProjections

open MetricCone CompleteCAT0Space
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

private theorem single_digit_filtration_inverse_equiv (D : SingleDigitFiltrationSystem W) (γ : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E) = D.specialFiberSingleDigitFiltration (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ ↦ digit_of_inverse_digit_equiv _ hi)

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
  (hγ' : ∀ i, IsDigitWeight p (γ' i)) {E E' : DigitSampleSpace → Fin n → ZMod p}

omit [W.IsDense] in
theorem weighted_digit_tuple_eq_box_fold {E : DigitSampleSpace → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.specialFiberSingleDigitFiltration (γ i) (fun ω => E ω i) = u i) :
    digitTupleWeightedFiltration D γ E = finsetBoxFold (Finset.range n) u :=
  finset_box_fold_congr_on fun i hi ↦ (single_digit_filtration_inverse_equiv D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem weighted_digit_tuple_one_eq_partition (hE : IsLocallyUniform E) : digitTupleWeightedFiltration D (fun _ => 1) E = kernelPartitionFiltration W E := by
  rw [digitTupleWeightedFiltration, weighted_digits_one_eq_full (hE.comp (equal_fiber_sizes_of_equiv _))]
  unfold kernelPartitionFiltration; congr 2; ext a b; exact (restrictZModDigitCoordinates p n).symm.injective.eq_iff

/-- The weighted filtrations of a fixed locally uniform digit tuple lie in a common flat subcone. -/
theorem exists_flat_cone_weighted_digit_tuples (hE : IsLocallyUniform E) : ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsDigitWeight p (γ i)) → digitTupleWeightedFiltration D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, hCone, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω ↦ E ω α) hE
  exact ⟨𝒦, hCone, fun γ hγ ↦ hCone.is_box_cone_of_additive_cone.finsetBoxFold fun i hi ↦
    (single_digit_filtration_inverse_equiv D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem weighted_digit_tuple_neg_input (hE : IsLocallyUniform E) : digitTupleWeightedFiltration D γ (fun ω => -E ω) = digitTupleWeightedFiltration D γ E := by
  have hc := ((locally_uniform_pi_iff (E := fun α ω ↦ E ω α)).1 hE).1
  refine finset_box_fold_congr_on fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [single_digit_filtration_inverse_equiv D γ _ hi, single_digit_filtration_inverse_equiv D γ _ hi]
  simpa [neg_one_mul] using D.toActionUnit (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem weighted_digit_tuple_add_eq_box (hE : IsLocallyUniform E) : digitTupleWeightedFiltration D (γ + γ') E = digitTupleWeightedFiltration D γ E ⊞₂ digitTupleWeightedFiltration D γ' E :=
  (weighted_digits_add_smul_pairing hγ hγ' 0 (hE.comp (equal_fiber_sizes_of_equiv _))).1

/-- The convolution of two jointly uniform weighted tuple filtrations is the fold of their coordinatewise convolutions. -/
theorem weighted_digit_tuple_pair_eq_box_fold (hE : IsLocallyUniform (commonRefinement E E')) : digitTupleWeightedFiltration D γ E ⊞₂ digitTupleWeightedFiltration D γ' E' = finsetBoxFold (Finset.range n) fun i =>
    D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E) ⊞₂
      D.specialFiberSingleDigitFiltration (γ' i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → DigitSampleSpace → ZMod p := Sum.elim (fun α ω ↦ E ω α) fun α ω ↦ E' ω α
  have hF : IsLocallyUniform fun ω α ↦ F α ω := by
    convert hE.comp
      (equal_fiber_sizes_of_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, hCone, mem, -, -⟩ := D.flat hF
  refine (hCone.finset_box_fold_pointwise_box (fun i hi ↦ ?_) fun i hi ↦ ?_).symm <;> rw [Finset.mem_range] at hi
  · rw [single_digit_filtration_inverse_equiv D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [single_digit_filtration_inverse_equiv D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem weighted_digit_tuple_le_of_weight_le (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (digitTupleWeightedFiltration (n := n) D γ) (digitTupleWeightedFiltration D γ') := by
  intro E E' hE
  have integerNodeProjectiveConv : IsLocallyUniform fun ω (α : Fin n) ↦ (E ω α, E' ω α) :=
    hE.comp (equal_fiber_sizes_of_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((locally_uniform_pi_iff (E := fun α ω ↦ (E ω α, E' ω α))).1 integerNodeProjectiveConv).1
  rw [weighted_digit_tuple_pair_eq_box_fold D hγ hγ' (CoordinateShears.joint_uniform_swap (joint_uniform_snd_add hE)), weighted_digit_tuple_pair_eq_box_fold D hγ hγ' hE]
  refine finset_box_fold_congr_on fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [single_digit_filtration_inverse_equiv D γ _ hi, single_digit_filtration_inverse_equiv D γ' _ hi, single_digit_filtration_inverse_equiv D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ ↦ h i μ) _ _ (hc ⟨i, hi⟩)

/-- Projecting the convolution of two weighted tuples along an independent additive shift gives the filtration of their pointwise minimum. -/
theorem proj_shifted_digit_tuple_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, γ i μ ≤ ϱ) (hE : IsLocallyUniform (commonRefinement E E')) :
    projFixedOverVariable E (digitTupleWeightedFiltration D γ E' ⊞₂ digitTupleWeightedFiltration D γ' fun ω => E ω + E' ω) = digitTupleWeightedFiltration D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have hInfimumDigitWeights (i) : IsDigitWeight p (δ i) := (hγ' i).min (hγ i).1
  have pb (i) : IsDigitWeight p ((γ' - δ) i) := (hγ' i).subtractProfiles (hInfimumDigitWeights i).1
  have hThirdProfile (i) : IsDigitWeight p ((γ - δ) i) := (hγ i).subtractProfiles (hInfimumDigitWeights i).1
  have pa (i) : IsDigitWeight p (α i) := (hThirdProfile i).smul ϱ⁻¹
  have pc (i) : IsDigitWeight p ((1 - α) i) := (IsDigitWeight.const 1).subtractProfiles (pa i).1
  have hPointwiseCompatibility := locally_uniform_snd_of_pair hE
  have hComplementFiltrationIdentity (u : DigitSampleSpace → Fin n → ZMod p) (hu : IsLocallyUniform u) :
      digitTupleWeightedFiltration D γ' u = digitTupleWeightedFiltration D δ u ⊞₂ digitTupleWeightedFiltration D (γ' - δ) u := by
    rw [← weighted_digit_tuple_add_eq_box D hInfimumDigitWeights pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have hWeightDecompositionIdentity : digitTupleWeightedFiltration D γ E' = digitTupleWeightedFiltration D δ E' ⊞₂ ϱ • digitTupleWeightedFiltration D α E' := by
    have hs : ϱ • digitTupleWeightedFiltration D α E' = digitTupleWeightedFiltration D (ϱ • α) E' :=
      (weighted_digits_add_smul_pairing pa pa ϱ (hPointwiseCompatibility.comp (equal_fiber_sizes_of_equiv _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← weighted_digit_tuple_add_eq_box D hInfimumDigitWeights hThirdProfile hPointwiseCompatibility]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : DigitSampleSpace → Fin n → ZMod p) (hu : IsLocallyUniform u) : digitTupleWeightedFiltration D α u ⊞₂ digitTupleWeightedFiltration D (1 - α) u = kernelPartitionFiltration W u := by
    rw [← weighted_digit_tuple_add_eq_box D pa pc hu, ← weighted_digit_tuple_one_eq_partition D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (hShiftNonneg i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z (i μ) : (γ' - δ) i μ * α i μ = 0 := by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [hWeightDecompositionIdentity, hComplementFiltrationIdentity _ (locally_uniform_snd_of_pair (joint_uniform_add_keep_second hE))]
  refine proj_box_eq_of_indep_inputs (digit_tuple_filtration_regular D pa) (digit_tuple_filtration_regular D pc) (digit_tuple_filtration_regular D hInfimumDigitWeights) (digit_tuple_filtration_regular D pb)
    ⟨fun g u hu ↦ ?_, fun u hu ↦ ?_⟩ (weighted_digit_tuple_le_of_weight_le D pc pc fun _ _ ↦ le_rfl)
    (weighted_digit_tuple_le_of_weight_le D hInfimumDigitWeights hInfimumDigitWeights fun _ _ ↦ le_rfl) (fun u u' hu ↦ ?_) (fun _ hu ↦ weighted_digit_tuple_neg_input D hInfimumDigitWeights hu) compl
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) ϱ hE
  · rw [← hComplementFiltrationIdentity _ hu, ← hComplementFiltrationIdentity _ (hu.renameDigits g)]; exact (digit_tuple_filtration_regular D hγ').eqv g u hu
  · rw [← hComplementFiltrationIdentity _ hu]; exact (digit_tuple_filtration_regular D hγ').replication_bound u hu
  · dsimp only; rw [← hComplementFiltrationIdentity _ (locally_uniform_snd_of_pair hu)]; exact weighted_digit_tuple_le_of_weight_le D hInfimumDigitWeights hγ' (fun i μ ↦ inf_le_left) u u' hu
  · obtain ⟨𝒦, hCone, m⟩ := exists_flat_cone_weighted_digit_tuples D hu
    rw [← compl u hu]; exact (hCone.add _ (m _ pa) _ (m _ pc) _ (m _ hInfimumDigitWeights)).le
  · obtain ⟨𝒦, hCone, m⟩ := exists_flat_cone_weighted_digit_tuples D hu
    rw [← compl u hu, hCone.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (weighted_digits_add_smul_pairing (D := D) (j := n) pb pa 0 (hu.comp (equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change conePairing (digitTupleWeightedFiltration D (γ' - δ) u) (digitTupleWeightedFiltration D α u) = 0 at this
    rw [this, zero_add]

end Shukta.DigitFiltrations.ShiftedDigitProjections

namespace Shukta.DigitFiltrations.ShiftedDigitProjections

open MetricCone CompleteCAT0Space
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

section Seq

variable {Γ : Type} [Fintype Γ]

/-- Requires the tuple indexed by any finite family of distinct positions to be locally uniform. -/
def IsJointlyUniformDigitSequence (E : ℕ → DigitSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsLocallyUniform fun ω α => E (i α) ω

variable {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E)

include hE

theorem IsJointlyUniformDigitSequence.commonRefinement {a b : ℕ} (h : a ≠ b) : IsLocallyUniform (commonRefinement (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ ↦ _)

/-- Witnesses the existence of a sequence of independent renamed copies. -/
theorem IsJointlyUniformDigitSequence.exists_independent_copy_sequence : ∃ g, IsIndependentRenamedCopySequence (E 0) (fun i => E (i + 1)) g := by
  have conj (i : ℕ) : ∃ g : DigitRenamingGroup, renameDigits g (E 0) = E 0 ∧ renameDigits g (E 1) = E (i + 1) := by
    obtain ⟨g, hg⟩ := conj' (hE.commonRefinement one_ne_zero).1 (hE.commonRefinement i.succ_ne_zero).1 fun c ↦
      ((hE.commonRefinement one_ne_zero).2 c).trans ((hE.commonRefinement i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, fun i ↦ (hg i).1, fun i ↦ (hg i).2, fun i ↦ ?_⟩
  refine (indep_coordinate_and_remaining_tuple (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e ↦ e)
    fun ω ω' e ↦ Prod.ext ?_ (funext fun l ↦ ?_)
  · exact congrFun e ⟨0, fun h ↦ by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩

end Seq

section ShiftedProjectionEstimates

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
/-- Barycenters of an equivariant pair filtration over independent copies converge to the projection fixed over the first input. -/
theorem IsJointlyUniformDigitSequence.tendsto_pair_barycenter_to_projection {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E) {z : (DigitSampleSpace → Γ) → (DigitSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : DigitRenamingGroup) L L', IsLocallyUniform (DigitFiltrations.commonRefinement L L') → g • z L L' = z (renameDigits g L) (renameDigits g L')) :
    Tendsto (localSubspaceOrderHom fun i => z (E 0) (E (i + 1))) atTop (𝓝 (projFixedOverVariable (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.exists_independent_copy_sequence
  have h01 := hE.commonRefinement zero_ne_one
  refine ((renamed_copy_averages_converge hg (u := z (E 0) (E 1)) fun g' hg' ↦ ?_).2).congr fun N ↦ FiniteDigitModels.filtration_average_congr_prefix fun i _ ↦ ?_
  · rw [hz g' _ _ h01, show renameDigits g' (E 0) = E 0 from funext fun ω ↦ congrArg Prod.fst (congrFun hg' ω),
      show renameDigits g' (E 1) = E 1 from funext fun ω ↦ congrArg Prod.snd (congrFun hg' ω)]
  rw [hz (g i) _ _ h01, hg.keep i]
  exact congrArg (z _) (hg.move i)

/-- Convolves the filtration at the second input with the scaled partition filtration of the sum of the inputs. -/
def shiftedPartitionBox (c : ℝ≥0) (y : (DigitSampleSpace → Γ) → W.M.F) (L L' : DigitSampleSpace → Γ) : W.M.F :=
  y L' ⊞₂ c • kernelPartitionFiltration W fun ω => L ω + L' ω

theorem rename_shifted_partition_box {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : DigitRenamingGroup) (L L' : DigitSampleSpace → Γ)
    (h : IsLocallyUniform (commonRefinement L L')) :
    g • shiftedPartitionBox c y L L' = shiftedPartitionBox c y (renameDigits g L) (renameDigits g L') := by
  rw [shiftedPartitionBox, shiftedPartitionBox, smul_box_eq, hy g L' (locally_uniform_pair_iff.1 h).2.1, smul_comm,
    smul_partitionFiltration g (show Loc fun ω ↦ L ω + L' ω from h.1.comp fun p ↦ p.1 + p.2)]
  rfl

/-- Barycenters of shifted convolutions over a locally uniform sequence converge to the shifted projection on the initial input. -/
theorem IsJointlyUniformDigitSequence.tendsto_shifted_projection_barycenter {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E) {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (localSubspaceOrderHom fun i => shiftedPartitionBox c y (E 0) (E (i + 1))) atTop (𝓝 (shiftedProjection W c y (E 0))) := by
  convert hE.tendsto_pair_barycenter_to_projection (rename_shifted_partition_box hy c) using 2
  exact shiftedProjection_eq_of_joint_uniform hy c (hE.commonRefinement zero_ne_one)

end ShiftedProjectionEstimates

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

theorem zero_digit_of_zero_residue : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [zmodBaseDigit]

/-- Convolves the weighted second digit tuple with a constant weight filtration of the digitwise sum. -/
def shiftedDigitBox (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  digitTupleWeightedFiltration D β (restrictZModDigitCoordinates p n ∘ L') ⊞₂ digitTupleWeightedFiltration D (fun _ _ => c) fun ω => restrictZModDigitCoordinates p n (L ω) + restrictZModDigitCoordinates p n (L' ω)

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i))

omit [W.IsDense] in
theorem uniform_full_digit_tuple {L L' : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement L L')) :
    IsLocallyUniform (commonRefinement (restrictZModDigitCoordinates p n ∘ L) (restrictZModDigitCoordinates p n ∘ L')) := by
  exact h.comp (equal_fiber_sizes_of_equiv ((restrictZModDigitCoordinates p n).prodCongr (restrictZModDigitCoordinates p n)))

omit [W.IsDense] in
theorem weighted_digit_tuple_comp_equiv (β : ℕ → ℝ → ℝ≥0) (L : DigitSampleSpace → ZMod (p ^ n)) :
    digitTupleWeightedFiltration D β (restrictZModDigitCoordinates p n ∘ L) = weightedDigitFiltration D n β L := by
  simp [digitTupleWeightedFiltration, Function.comp_def]

omit [W.IsDense] in
theorem shifted_digit_box_eq_two_folds (β : ℕ → ℝ → ℝ≥0) (L L' : DigitSampleSpace → ZMod (p ^ n)) : shiftedDigitBox D c β L L' =
    finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (β i) (zmodBaseDigit p i ∘ L')) ⊞₂
      finsetBoxFold (Finset.range n) fun i =>
        D.specialFiberSingleDigitFiltration (fun _ => c) fun ω => zmodBaseDigit p i (L ω) + zmodBaseDigit p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), restrictZModDigitCoordinates p n x i = zmodBaseDigit p i x := fun x i ↦ by
    simpa using (digit_of_inverse_digit_equiv (restrictZModDigitCoordinates p n x) i.2).symm
  rw [shiftedDigitBox]
  congr 1 <;> refine weighted_digit_tuple_eq_box_fold D fun i ↦ congrArg _ (funext fun ω ↦ ?_) <;> simp [e]

include hβ

theorem rename_shifted_digit_box (g : DigitRenamingGroup) (L L' : DigitSampleSpace → ZMod (p ^ n)) (h : IsLocallyUniform (commonRefinement L L')) :
    g • shiftedDigitBox D c β L L' = shiftedDigitBox D c β (renameDigits g L) (renameDigits g L') := by
  have u := uniform_full_digit_tuple h
  rw [shiftedDigitBox, shiftedDigitBox, smul_box_eq]
  exact congrArg₂ _ ((digit_tuple_filtration_regular D hβ).eqv g _ (locally_uniform_snd_of_pair u))
    ((digit_tuple_filtration_regular D fun _ ↦ .const c).eqv g _ (locally_uniform_snd_of_pair (joint_uniform_add_keep_second u)))

/-- Projection of the shifted digit convolution gives the weighted filtration with its weights capped by the shift scalar. -/
theorem proj_shifted_digit_box_eq_capped {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, β i μ ≤ ϱ) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform (commonRefinement L L')) : projFixedOverVariable L (shiftedDigitBox D c β L L') = weightedDigitFiltration D n ((fun _ _ => c) ⊓ β) L := by
  rw [proj_over_eq_of_mutual_determination (Z := L) (Z' := restrictZModDigitCoordinates p n ∘ L) (fun _ _ e ↦ (restrictZModDigitCoordinates p n).injective e)
    fun _ _ e ↦ congrArg (restrictZModDigitCoordinates p n) e, ← weighted_digit_tuple_comp_equiv]
  exact proj_shifted_digit_tuple_eq_inf D hβ (fun _ ↦ .const c) h0 hShiftNonneg (uniform_full_digit_tuple h)

/-- The shifted partition convolution and its digitwise model are ray equivalent under the input comparison. -/
theorem shifted_partition_box_ray_equiv (hp : 3 ≤ p) {x : PrimePowerFiltration W (n + 1)} (hx : Eqv x)
    (tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (n + 1) L) (x L) (weightedDigitFiltration D (n + 1) β L))
    {L L' : DigitSampleSpace → ZMod (p ^ (n + 1))} (h : IsLocallyUniform (commonRefinement L L')) :
    IsReductionCompatible (frameTruncationSum W (n + 1) ![L, L']) (shiftedPartitionBox c x L L') (shiftedDigitBox D c β L L') := by
  have hL := locally_uniform_snd_of_pair (joint_uniform_add_keep_second h)
  have one : ∀ _ : ℕ, IsDigitWeight p 1 := fun _ ↦ .const 1
  have hEquivariantPointFormula : weightedDigitFiltration D (n + 1) (fun _ _ ↦ c) (fun ω ↦ L ω + L' ω) =
      c • kernelPartitionFiltration W (fun ω ↦ L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) ↦ c) = c • fun _ : ℕ ↦ (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (weighted_digits_add_smul_pairing one one c hL).2.1, weighted_digits_one_eq_full hL]
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have hFirstCoordinateCase : windowLogLinearForm (g 0) ![L, L'] = fun ω ↦ L ω + L' ω := by funext ω; simp [windowLogLinearForm, g, Fin.sum_univ_two]
  have l1 : windowLogLinearForm (g 1) ![L, L'] = L' := by funext ω; simp [windowLogLinearForm, g, Fin.sum_univ_two]
  have ch := substitutionPullback (D := D) (FiniteDigitModels.uniform_two_component_function h) g hg ![fun _ _ ↦ c, β]
    (Fin.forall_fin_two.2 ⟨fun _ ↦ IsDigitWeight.const c, hβ⟩)
    ![c • kernelPartitionFiltration W fun ω ↦ L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, hFirstCoordinateCase]; exact (fixed_over_variable_is_closed_cone _).1.smul c _ (partitionFiltration_fixed_by_stabilizer hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.idempotent_fixes_image (locally_uniform_snd_of_pair h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, hFirstCoordinateCase, hEquivariantPointFormula]; simp [IsReductionCompatible, commonRayDistance],
      by simp only [Matrix.cons_val_one, l1]; exact tendsto_of_approximation L' (locally_uniform_snd_of_pair h)⟩) hp
  rw [FiniteDigitModels.finset_box_fold_split_two, FiniteDigitModels.finset_box_fold_split_two] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [shiftedPartitionBox, shifted_digit_box_eq_two_folds, cone_box_comm (x L'), cone_box_comm (finsetBoxFold _ fun i ↦ D.specialFiberSingleDigitFiltration (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [linearCombinationAtDigit, windowLogLinearForm, g, Fin.sum_univ_two, FiniteDigitModels.zero_digit_of_prime_power_one, zero_digit_of_zero_residue]

omit [W.IsDense] in
/-- Opposite compatibility for each digit pair implies opposite compatibility of the shifted digit convolution. -/
theorem shifted_digit_box_opposite_compatible {Ξ oppositeFiltration : W.M.F} (opposite_pairs : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform (commonRefinement L L'))
    (pairwise_split : ∀ i < n, ∀ y, IsFixedOverVariable (commonRefinement (zmodBaseDigit p i ∘ L) (zmodBaseDigit p i ∘ L')) y → ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) :
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (shiftedDigitBox D c β L L') := by
  have cone := (is_fiber_cone_of_opposite_pair W.mass opposite_pairs).cone
  rw [shifted_digit_box_eq_two_folds D c β L L']
  refine cone.box _ (IsBoxCone.finsetBoxFold cone fun i hi ↦ ?_) _ (IsBoxCone.finsetBoxFold cone fun i hi ↦ ?_) <;>
    rw [Finset.mem_range] at hi
  · exact pairwise_split i hi _ (((D.eqv _ (hβ i)).idempotent_fixes_image
      (locally_uniform_snd_of_pair (FiniteDigitModels.uniform_digit_of_lt_length h hi))).mono
      fun _ _ e ↦ congrArg Prod.snd e)
  · exact pairwise_split i hi _ (((D.eqv _ (.const c)).idempotent_fixes_image
      (locally_uniform_snd_of_pair (joint_uniform_add_keep_second (FiniteDigitModels.uniform_digit_of_lt_length h hi)))).mono
      fun _ _ e ↦ congrArg (fun z : ZMod p × ZMod p ↦ z.1 + z.2) e)

omit hβ in
/-- For filtrations fixed over one coordinate, the full frame ray distance equals the ray distance from that coordinate alone. -/
theorem frame_ray_distance_eq_single {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : IsFixedOverVariable (E a) x) (hy : IsFixedOverVariable (E a) y) :
    commonRayDistance (frameTruncationSum W n E) x y = commonRayDistance (truncationSumFiltration W n (E a)) x y := by
  have T α := FiniteDigitModels.truncation_sum_nonnegative_and_fixed (W := W) ((locally_uniform_pi_iff.1 hE).1 α)
  obtain ⟨𝒦, flat, mem, nb⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2 (x := fun α ↦ truncationSumFiltration W n (E α)) T
  rw [frameTruncationSum, ← Finset.insert_erase (Finset.mem_univ a),
    finset_box_fold_insert_of_mem_cone flat (Finset.notMem_erase a _) fun α _ ↦ mem α, cone_box_comm]
  exact relative_dist_box_indep (indep_coordinate_and_remaining_tuple hE a).symm (nb _ (flat.is_box_cone_of_additive_cone.finsetBoxFold fun α _ ↦ mem α))
    ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun β hβ ↦ (T β).2.mono fun _ _ e ↦ congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (T a).2 hx hy

theorem isSplitSurjective_fromRows_left (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, β i μ ≤ ϱ) {x : PrimePowerFiltration W (n + 1)}
    (hx : Eqv x)
    (tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (n + 1) L) (x L) (weightedDigitFiltration D (n + 1) β L))
    {E : ℕ → DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsJointlyUniformDigitSequence E) :
    radialNorm (shiftedProjection W c x (E 0)) ^ 2 +
      commonRayDistance (truncationSumFiltration W (n + 1) (E 0)) (shiftedProjection W c x (E 0))
          (weightedDigitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        radialNorm (weightedDigitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 := locally_uniform_fst_of_pair (hE.commonRefinement zero_ne_one)
  have hy' := hE.tendsto_pair_barycenter_to_projection (rename_shifted_digit_box D c hβ)
  rw [proj_shifted_digit_box_eq_capped D c hβ h0 hShiftNonneg (hE.commonRefinement zero_ne_one)] at hy'
  refine limit_norm_sq_add_ray_dist_sq_le (hE.tendsto_shifted_projection_barycenter hx c) hy' fun N ↦ ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_uniform_indep_of_local Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.exists_lift_of_slice_tuple_mem_up ind.symm
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, pairwise_split⟩ :=
    frame_truncation_has_opposite (W := W) (n := n + 1) (E := fun α : Fin (N + 2) ↦ E α) hU hB
  refine ⟨_, oppositeFiltration, opposite_pairs, fun i hi ↦ ⟨?_, ?_⟩, ?_⟩
  · exact shifted_digit_box_opposite_compatible D c hβ opposite_pairs (hE.commonRefinement (by omega : 0 ≠ i + 1)) fun j hj y hy ↦ pairwise_split j hj y
      (hy.mono fun _ _ e ↦ Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.commonRefinement (by omega : 0 ≠ i + 1)
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx {z : _ → _ → W.M.F}
        (hz : ∀ g : DigitRenamingGroup, g • z (E 0) (E (i + 1)) = z (renameDigits g (E 0)) (renameDigits g (E (i + 1)))) :
          IsFixedOverVariable (fun ω β ↦ E (emb β) ω) (z (E 0) (E (i + 1))) := fun g hg ↦ by
      rw [hz g, show renameDigits g (E 0) = E 0 from funext fun ω ↦ congrFun (congrFun hg ω) 0,
        show renameDigits g (E (i + 1)) = E (i + 1) from funext fun ω ↦ congrFun (congrFun hg ω) 1]
    refine (frame_relative_equiv_iff_subframe (E := fun α : Fin (N + 2) ↦ E α) hU emb (fx fun g ↦ rename_shifted_partition_box hx c g _ _ hp2)
      (fx fun g ↦ rename_shifted_digit_box D c hβ g _ _ hp2)).2 ?_
    convert shifted_partition_box_ray_equiv D c hβ hp hx tendsto_of_approximation hp2 using 2
    funext β
    fin_cases β <;> rfl
  · exact (frame_ray_distance_eq_single hU ⟨0, by omega⟩ ((shiftedProjection_equivariant hx c).idempotent_fixes_image u0)
      ((weighted_digit_filtration_regular fun i ↦ (IsDigitWeight.const c).min (hβ i).1).eqv.idempotent_fixes_image u0)).ge

end Shukta.DigitFiltrations.ShiftedDigitProjections
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ShiftedDigitProjections
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime]

section DigitFiltrationModel
theorem linear_independent_of_covector_separates {d d' : DigitVector p} {φ : DigitCovector p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] :=
  LinearIndependent.pair_iff.2 fun s t e ↦ by
    have := congrArg φ e
    simp [h, h'] at this
    simp_all
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
  (hγ' : IsDigitWeight p γ') {d d' : DigitVector p} {φ φ' : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ')
include hγ hγ' hφ hφ'
theorem box_pair_exchange_identity (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.IsDigitOrthogonal k)
    (hk' : B.IsDigitOrthogonal k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e ↦ h₁ (e ▸ map_zero φ)
  have o := B.opposite_pairs hγ' hφ' h₂
  have K := (is_fiber_cone_of_opposite_pair B.total_valuation_eq_total_mass o).cone
  have hVectorComponentCompatibility := (o.is_split_along_iff_pairing_sum_zero _).2 (by
    rw [B.pairing_F_F_eq_zero_of_independent hγ hγ' (linear_independent_of_covector_separates hd h₃ h₂), B.pairing_F_H_eq_zero_of_annihilates hγ hγ' hφ' hd h₃, add_zero])
  have supportBits := (hk.filtrationEntropyProfile hγ').2.2 d' φ' hφ' h₂
  have hRightDigitOrthogonalFlat := (hk'.filtrationEntropyProfile hγ').2.2 d' φ' hφ' h₂
  rw [← o.box_assoc_of_split_along (K.box _ supportBits _ hVectorComponentCompatibility) hRightDigitOrthogonalFlat, cone_box_comm (k ⊞₂ _) k', ← (B.opposite_pairs hγ hφ h₁).box_assoc_of_split_along
    ((hk'.filtrationEntropyProfile hγ).2.2 d φ hφ h₁) ((hk.filtrationEntropyProfile hγ).2.2 d φ hφ h₁), cone_box_comm k' k,
    o.box_assoc_of_split_along (K.box _ supportBits _ hRightDigitOrthogonalFlat) hVectorComponentCompatibility]
/-- The squared integral of a common lower weight bounds the pairing against the convolution on the second vector and the vector sum. -/
theorem digit_inf_norm_sq_le_shear_pairing (hδ : IsDigitWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ conePairing (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.subtractProfiles hδ.1
  have hb := hγ'.subtractProfiles hδ.1
  have hd : d ≠ 0 := fun e ↦ by simp [e] at h₁
  have li := linear_independent_of_covector_separates hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have hDigitAndSumIndependent := linear_independent_of_covector_separates (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, IsFiniteNonzeroCovector p (![φ, φ' - φ] α) := fun α ↦ by
    fin_cases α
    · exact hφ
    · refine ⟨fun e ↦ by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_reindex_sumSumSumComm ![d + d', d'] ![φ, φ' - φ] hψ fun α β ↦ by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, IsDigitWeight p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε ↦ (mem ε 0 hε).1
  have m₁ : ∀ ε, IsDigitWeight p ε → B.F ε d' ∈ 𝒦 := fun ε hε ↦ (mem ε 1 hε).1
  rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.F_add_weight_eq_box hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.F_add_weight_eq_box hδ hb (show d + d' ≠ 0 from hDigitAndSumIndependent.ne_zero 1),
    box_translate_swap_middle flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), cone_box_comm (B.F δ d'),
    B.vector_basis_shear_box hδ li]
  refine le_trans ?_ ((add_le_add (pairing_sum_le_pairing_box _ _ _) (pairing_sum_le_pairing_box _ _ _)).trans (pairing_sum_le_pairing_box _ _ _))
  rw [B.vector_pairing_eq_basis_pairing hδ hδ hd, B.pairing_F_F_eq_zero_of_independent hδ hδ li, B.pairing_F_F_eq_zero_of_independent hδ ha li, B.pairing_F_F_eq_zero_of_independent hδ hb hDigitAndSumIndependent]
  simp
end DigitFiltrationModel

variable {W : PrimeFiberFilteredSystem p} {j : ℕ}
theorem even_basis_sequence_joint_uniform : IsJointlyUniformDigitSequence fun m => evalEvenResidueVector (residueBasisVector m : PrimePowerCoordinateModule p j) := fun _ _ _ i ↦ even_basis_family_uniform 1 i
/-- For a nonzero coordinate index, a finitary automorphism adds its basis vector to the first basis vector and fixes the added vector. -/
theorem exists_first_basis_shear {m : ℕ} (hm : m ≠ 0) :
    ∃ g : PrimePowerFinitaryAut p j, basisImage g 0 = residueBasisVector 0 + residueBasisVector m ∧ basisImage g m = residueBasisVector m := by
  have e : (fun i ↦ reduceFinsuppModPrime (![residueBasisVector 0 + residueBasisVector m, residueBasisVector m] i : PrimePowerCoordinateModule p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [SuccessorBasisFiltrations.reduce_residue_vector_add, SuccessorBasisFiltrations.reduce_residue_basis_vector]
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame ![residueBasisVector 0 + residueBasisVector m, residueBasisVector m]
    (e ▸ linear_independent_of_covector_separates (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h ↦ by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e ↦ by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem coordinate_span_eq_of_single_shear (g : PrimePowerFinitaryAut p j) {m : ℕ} (g₀ : basisImage g 0 = residueBasisVector 0 + residueBasisVector m) (hMeasurableWitness : basisImage g m = residueBasisVector m) :
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (basisImage 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    hMeasurableWitness, SuccessorBasisFiltrations.identity_basis_image]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem signed_basis_two_nonnegative_terms (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g a)) ⊞₂ t • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g b)) := by
  rw [assembledFiltration, LiftBasisCoordinates.convolution_eq_box_of_support_pair hab, (even_basis_block_is_coordinate g a).top, (even_basis_block_is_coordinate g b).top]
  · simp [LiftBasisCoordinates.signed_filtration_of_nonneg, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (LiftBasisCoordinates.signed_filtration_of_nonneg _ _ 0).trans (MetricCone.zero_smul_cone_point _)
private theorem box_eq_of_common_smul_increase {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k v : (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := by
    rw [cone_box_comm ((c + δ) • w), ← DigitFiltrations.box_ray_shift_add, cone_box_comm (c • v)]
  rw [k, k, e]
section
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
include h hG
theorem full_coord_eventually_shear_matched (g : PrimePowerFinitaryAut p j) (i : ℕ) (c : ℝ≥0) :
    IsEventuallyShearMatched G g (Finsupp.single i c) (c • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i))) :=
  ((SuccessorFiltrationRealization.full_coord_eventually_shear_matched h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
/-- The shifted convolution of a successor lift matches the two standard coordinates with their respective lift and shift weights. -/
theorem shifted_partition_box_shear_matched (hc : c ≠ 0) (le : c ≤ ϱ) :
    IsEventuallyShearMatched G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (shiftedPartitionBox c x (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector m))) := by
  obtain ⟨g, g₀, hMeasurableWitness⟩ := exists_first_basis_shear (p := p) (j := j) hm
  have hu := (hx.lift_eventually_shear_matched h hG g m).box h hG (full_coord_eventually_shear_matched h hG g 0 c)
  rw [hMeasurableWitness, g₀, show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _] at hu
  refine hu.congr h hG ?_
  have hb i : (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have hShiftNonneg := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := constant_weight_models_eq_of_span_eq h hG g 1 _ _ (coordinate_span_eq_of_single_shear g g₀ hMeasurableWitness) c _ _ hb hb
  rw [signed_basis_two_nonnegative_terms g (Ne.symm hm) hc hc, signed_basis_two_nonnegative_terms 1 (Ne.symm hm) hc hc, g₀, hMeasurableWitness, SuccessorBasisFiltrations.identity_basis_image,
    SuccessorBasisFiltrations.identity_basis_image] at key
  rw [signed_basis_two_nonnegative_terms g hm hShiftNonneg hc, signed_basis_two_nonnegative_terms 1 hm hShiftNonneg hc, g₀, hMeasurableWitness, SuccessorBasisFiltrations.identity_basis_image, SuccessorBasisFiltrations.identity_basis_image]
  exact box_eq_of_common_smul_increase le ((cone_box_comm _ _).trans (key.trans (cone_box_comm _ _)))
/-- The graded shifted convolution splits into scaled lower coordinates, two top digit terms, and the graded tail complement. -/
theorem graded_target_shifted_partition_box (le : c ≤ ϱ) : O.gradedTarget (shiftedPartitionBox c x (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector m))) =
    ((ϱ • O.G' (residueBasisVector m) ⊞₂ c • O.G' (residueBasisVector 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.gradedTarget (c • tailComplementFiltration D η l j (evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m))) := by
  obtain ⟨g, g₀, hMeasurableWitness⟩ := exists_first_basis_shear (p := p) (j := j) hm
  have b₀ : reduceFinsuppModPrime (basisImage g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    simp [g₀, SuccessorBasisFiltrations.reduce_residue_vector_add, SuccessorBasisFiltrations.reduce_residue_basis_vector]
  rw [← g₀, show shiftedPartitionBox c x (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector m)) = x (evalEvenResidueVector (residueBasisVector m)) ⊞₂ c • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g 0)) by
    rw [shiftedPartitionBox, g₀, show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _]]
  have hp := (show IsJointlyUniformDigitSequence fun l ↦ evalEvenResidueVector (basisImage g l) from fun _ _ _ i ↦ even_basis_family_uniform g i).commonRefinement
    (a := 0) (b := m) hm.symm
  simp only [hMeasurableWitness] at hp
  have hTransformedFirstInputUniform := locally_uniform_fst_of_pair hp
  have n₀ := SuccessorBasisFiltrations.reduced_basis_image_ne_zero g 0
  have fix := (fixed_over_variable_is_closed_cone (X := W.M.F) (evalEvenResidueVector (basisImage g 0))).1
  have hSuccessorLiftShearMatched := hx.lift_eventually_shear_matched h hG g m
  have i₁ := SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g m
  rw [hMeasurableWitness] at hSuccessorLiftShearMatched i₁
  have hPrependLiftShearMatched : IsEventuallyShearMatched G g (Finsupp.single 0 (c : ℝ)) (c • prependDigitFiltration G (evalEvenResidueVector (basisImage g 0))) :=
    (((O.successor_is_unit_weight_lift h hG).lift_eventually_shear_matched h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (box_product_identities_of_indep (indep_of_joint_local_uniform hp) (((hG.successor_filtration_regular h).replication_bound _ hTransformedFirstInputUniform).smul c)
    (((hG.tail_complement_filtration_regular h).replication_bound _ hTransformedFirstInputUniform).smul c)
    (by rw [← smul_box_distrib, hG.prepend_box_tail_complement_eq_full h hTransformedFirstInputUniform]; exact (partitionFiltration_replication_bound hTransformedFirstInputUniform.1).smul c)
    (fix.smul c _ ((hG.successor_filtration_regular h).eqv.idempotent_fixes_image hTransformedFirstInputUniform)) (fix.smul c _ ((hG.tail_complement_filtration_regular h).eqv.idempotent_fixes_image hTransformedFirstInputUniform))
    (hx.is_equivariant_replication_family.eqv.idempotent_fixes_image (locally_uniform_snd_of_pair hp)) (fixed_over_variable_is_closed_cone _).1.zero).2.2
  rw [box_zero_right, box_zero_right, ← smul_box_distrib, hG.prepend_box_tail_complement_eq_full h hTransformedFirstInputUniform, cone_box_comm (c • prependDigitFiltration G (evalEvenResidueVector (basisImage g 0))),
    cone_box_comm (c • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g 0)))] at A
  have hV := lifted_basis_sum_eq_of_span_eq h hG g 1 {0, m} {0, m} (coordinate_span_eq_of_single_shear g g₀ hMeasurableWitness)
  simp only [basisFiltrationSum, convolution_pair_of_ne (Ne.symm hm), hMeasurableWitness, SuccessorBasisFiltrations.identity_basis_image] at hV
  have hGradedBoxExpansion := (O.embedding_box_on_matched_closure h hG hSuccessorLiftShearMatched.stepBoxUnion_mem_sublattice hPrependLiftShearMatched.stepBoxUnion_mem_sublattice).trans (by
    rw [hx.embed_lift_eval_eq_up_box_line h hG (LiftBasisCoordinates.reduced_standard_basis_ne_zero m), SuccessorBasisFiltrations.reduce_residue_basis_vector,
      ((O.successor_is_unit_weight_lift h hG).smul h hG c).embed_lift_eval_eq_up_box_line h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ ↦ c from funext fun _ ↦ by simp, b₀])
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone
  refine (congrArg O.gradedTarget A.symm).trans ((O.T.embedding_isometric_and_box_of_add ?_).2.trans ?_)
  · filter_upwards [hSuccessorLiftShearMatched.box h hG (full_coord_eventually_shear_matched h hG g 0 c), hSuccessorLiftShearMatched.box h hG hPrependLiftShearMatched, SuccessorBasisFiltrations.eventually_base_pairing_tail_zero h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, cone_pairing_smul_right, e₃, mul_zero, add_zero]
  show O.gradedTarget _ ⊞₂ O.gradedTarget _ = _
  exact congrArg (· ⊞₂ _) (hGradedBoxExpansion.trans ((box_pair_exchange_identity O.Z hx.filtrationEntropyProfile (.const c) (SuccessorBasisFiltrations.coordinate_functional_admissible m)
    (SuccessorBasisFiltrations.coordinate_functional_admissible 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.lifted_vector_is_negligible h hG (LiftBasisCoordinates.reduced_standard_basis_ne_zero m)))
    (cone.smul c _ (O.lifted_vector_is_negligible h hG n₀))).trans (congrArg (· ⊞₂ _)
    (box_eq_of_common_smul_increase (w := O.G' (residueBasisVector m)) (a := O.G' (basisImage g 0)) (b := O.G' (residueBasisVector 0))
      le ((smul_box_distrib c _ _).symm.trans ((congrArg (c • ·)
      ((O.embedding_box_on_matched_closure h hG i₁.stepBoxUnion_mem_sublattice (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g 0).stepBoxUnion_mem_sublattice).symm.trans ((congrArg O.gradedTarget
        ((cone_box_comm _ _).trans (hV.trans (cone_box_comm _ _)))).trans
        (O.embedding_box_on_matched_closure h hG (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG 1 m).stepBoxUnion_mem_sublattice (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG 1 0).stepBoxUnion_mem_sublattice)))).trans
      (smul_box_distrib c _ _)))))))
omit hx hm in
theorem graded_residue_basis_norm_sq (m : ℕ) : radialNorm (O.G' (residueBasisVector m)) ^ 2 = j * windowLogWidth η := by
  rw [← cone_pairing_self]
  exact O.embedded_lift_self_pairing h hG 1 m
theorem eventually_le_rank_bound (le : c ≤ ϱ) :
    c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      conePairing (O.gradedTarget (shiftedPartitionBox c x (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector m))))
        (c • O.G' (residueBasisVector 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (IsDigitWeight.const (p := p) c).min hx.filtrationEntropyProfile.1
  have hEvenBasisPairUniform := (even_basis_sequence_joint_uniform (p := p) (j := j)).commonRefinement hm.symm
  have hDualCompSum : IsLocallyUniform (DigitFiltrations.commonRefinement (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j))) := by
    rw [show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _]
    exact joint_uniform_add_keep_second hEvenBasisPairUniform
  have hScaledLiftEquivariant := (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family
  have residueIndexFintype := (fixed_over_variable_is_closed_cone _).1.smul c _ ((hG.tail_complement_filtration_regular h).eqv.idempotent_fixes_image (locally_uniform_snd_of_pair hDualCompSum))
  have k₀ := O.lifted_vector_is_negligible h hG (LiftBasisCoordinates.reduced_standard_basis_ne_zero 0)
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone
  have hWindowTargetPairingBound := pairing_sum_le_pairing_box (O.G' (residueBasisVector 0)) (ϱ • O.G' (residueBasisVector m)) (c • O.G' (residueBasisVector 0))
  rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_self, graded_residue_basis_norm_sq h hG] at hWindowTargetPairingBound
  have hGradedDigitPairingLower := pairing_sum_le_pairing_box (O.G' (residueBasisVector 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ ↦ c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.filtrationEntropyProfile hx.filtrationEntropyProfile).1 _ (by simp), (k₀.filtrationEntropyProfile (.const c)).1 _ fun e ↦ by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at hGradedDigitPairingLower
  have hShearSupportOrPairing := mul_nonneg ϱ.coe_nonneg ((FiniteDigitModels.lifted_digit_pairing_eq_zero h hG hEvenBasisPairUniform).ge.trans (O.pairing_le_embedding_pairing _ _))
  have hIndependentPairingControl := (pairing_eq_zero_of_indep (indep_of_joint_local_uniform hDualCompSum) (hScaledLiftEquivariant.replication_bound _ (locally_uniform_fst_of_pair hDualCompSum)) (hScaledLiftEquivariant.eqv.idempotent_fixes_image (locally_uniform_fst_of_pair hDualCompSum))
    residueIndexFintype).ge.trans (O.pairing_le_embedding_pairing _ _)
  have hGradedBoxCompatibility := ((cone.box _ (cone.smul ϱ _ (O.lifted_vector_is_negligible h hG (LiftBasisCoordinates.reduced_standard_basis_ne_zero m))) _
    (cone.smul c _ k₀)).filtrationEntropyProfile hδ).1 (Finsupp.single 0 1) (by simp)
  rw [cone_pairing_comm] at hGradedBoxCompatibility
  have hShearedDigitPairingLower := digit_inf_norm_sq_le_shear_pairing O.Z hx.filtrationEntropyProfile (.const c) (SuccessorBasisFiltrations.coordinate_functional_admissible 0) (SuccessorBasisFiltrations.coordinate_functional_admissible m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have hSuccessorBoxPairingLower := O.sum_pairing_le_pairing h hG hδ (residueIndexFintype.mono (Z' := restrictDigitCoordinates (prefixDigitCoordinates _ evenIndexEmbedding _)) fun _ _ e ↦
    digit_linear_form_depends_on_prefix evenIndexEmbedding (Finset.subset_range_sup_succ _) fun n hn ↦ congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : DigitVector p) ≠ 0)
  rw [graded_target_shifted_partition_box h hG hx hm le]
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_smul_right, cone_pairing_comm _ (O.G' _), cone_pairing_comm _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (pairing_sum_le_pairing_box _ _ _) le_rfl).trans (pairing_sum_le_pairing_box _ _ _)) <;> linarith
end
variable {η l : ℝ}

theorem successor_digit_weight_eq_ite {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ truncateAtLevel η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    successorDigitWeight η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - windowIndicator η l μ) = 0 ∧ γ μ * windowIndicator η l μ = γ μ := by
    by_cases hμ : μ ∈ truncateAtLevel η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold successorDigitWeight
  split_ifs <;> simp [h0] <;> omega
theorem const_inf_successor_digit_weight {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ truncateAtLevel η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ successorDigitWeight η l j ϱ γ = successorDigitWeight η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ truncateAtLevel η l, ((fun _ ↦ c) ⊓ γ) μ = 0 := fun μ hμ ↦ by simp [hγ μ hμ]
  funext i μ
  show c ⊓ successorDigitWeight η l j ϱ γ i μ = _
  rw [successor_digit_weight_eq_ite hγ, successor_digit_weight_eq_ite hγ']
  split_ifs <;> by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, Set.indicator_of_mem, Set.indicator_of_notMem, hμ, le]
/-- The squared log measure error of the capped scaled bump from the weighted indicator is at most the squared window center divided by the scale. -/
theorem capped_scaled_bump_l2_error (h : FlatLocus p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • windowBump η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logDigitMeasure p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
  have hw : MeasurableSet (truncateAtLevel η l) := measurableSet_Ioo
  calc _ = ∫ μ in truncateAtLevel η l, (max (l - ρ * windowBump η l μ) 0) ^ 2 ∂logDigitMeasure p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ truncateAtLevel η l
        · simp only [Set.indicator_of_mem hμ, windowIndicator, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * windowBump η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : windowBump η l μ = 0 := by
            by_contra hSideCondition
            exact hμ ((h.bump_le_and_pos_iff_mem μ).2.1 (pos_iff_ne_zero.2 hSideCondition))
          simp [Set.indicator_of_notMem hμ, windowIndicator, hψ]
    _ ≤ _ := h.integral_bump_shortfall_sq_le (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
/-- A positive shift scalar bounded by the lower lift weight produces a lift with the top weight capped at that scalar. -/
theorem lift_shifted_projection_capped (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ truncateAtLevel η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (shiftedProjection W c x) := by
  have hp : 3 ≤ p := by have := h.seven_le_prime; omega
  have hδ : IsDigitWeight p ((fun _ ↦ c) ⊓ β) := (IsDigitWeight.const c).min hx.filtrationEntropyProfile.1
  have h0 : IsLocallyUniform (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) := eval_even_vector_uniform_of_reduction_ne (LiftBasisCoordinates.reduced_standard_basis_ne_zero 0)
  have hm := shiftedProjection_equivariant hx.is_equivariant_replication_family.eqv c
  set Q := shiftedProjection W c x (evalEvenResidueVector (residueBasisVector 0)) with hQ
  set ξ := c • O.G' (residueBasisVector 0) ⊞₂ O.Z.F ((fun _ ↦ c) ⊓ β) (Finsupp.single 0 1)
  have mul_eq_zero_of_ne : conePairing (O.G' (residueBasisVector 0)) (O.Z.F ((fun _ ↦ c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.lifted_vector_is_negligible h hG (LiftBasisCoordinates.reduced_standard_basis_ne_zero 0)).filtrationEntropyProfile hδ).1 _ (by simp)
  have hNormLimit : radialNorm ξ ^ 2 =
      c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ ↦ c) ⊓ β) μ * ((fun _ ↦ c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [radial_norm_sq_box, cone_pairing_smul_left, mul_eq_zero_of_ne, radial_norm_smul, mul_pow, graded_residue_basis_norm_sq h hG, ← cone_pairing_self,
      O.Z.vector_pairing_eq_basis_pairing hδ hδ (by simp)]
    ring
  have up := isSplitSurjective_fromRows_left D c (successor_digit_weight_admissible hx.filtrationEntropyProfile) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ ↦ by
      rw [successor_digit_weight_eq_ite supp]
      split_ifs <;> by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, hμ, hβ]) hx.is_equivariant_replication_family.eqv hx.tendsto_of_approximation even_basis_sequence_joint_uniform
  rw [const_inf_successor_digit_weight supp le, ← hQ, ← degreeDefect, ← cone_pairing_self (degreeDefect ..), successor_digit_pairing h hδ hδ h0,
    ← O.slopeMeasure h hG, ← hNormLimit] at up
  have lim := (even_basis_sequence_joint_uniform).tendsto_shifted_projection_barycenter hx.is_equivariant_replication_family.eqv c
  have mem i : shiftedPartitionBox c x (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector (i + 1))) ∈ shearMatchedClosure G 1 :=
    subset_closure ⟨_, shifted_partition_box_shear_matched h hG hx i.succ_ne_zero hc le⟩
  have cone := shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)
  have hBarycentersMemShearClosure N := (uniform_barycenter_properties _ N).2.2.2 _ (cone.1.is_nonempty_closed_geodesic_convex cone.2) fun i _ ↦ mem i
  have limitMatchingWitness := cone.2.mem_of_tendsto lim (.of_forall hBarycentersMemShearClosure)
  have low : radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget Q) ξ := by
    refine FiniteDigitModels.pairing_lower_bound_of_tendsto (tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N ↦ (embedding_preserves_matched_geometry h hG O.T (hBarycentersMemShearClosure N) limitMatchingWitness).1.symm)) fun N ↦ ?_
    simp only [SuccessorFiltrationRealization.gradedTarget, embedding_preserves_matched_averages h hG O.T mem]
    exact FiniteDigitModels.pairing_lower_bound_barycenter (fun i ↦ hNormLimit.trans_le (eventually_le_rank_bound h hG hx i.succ_ne_zero le)) N
  have hShiftLimitNormPreserved : radialNorm (O.gradedTarget Q) = radialNorm Q := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ Q 0).2
  have invariantWeight := eq_of_norm_sq_sum_le_pairing ((sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1
    (by rw [hShiftLimitNormPreserved]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  rw [← hShiftLimitNormPreserved, invariantWeight, add_le_iff_nonpos_right] at up
  have hShiftLimitRayEquiv := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have hLimitModelEquiv : ∀ L, IsLocallyUniform L →
      IsReductionCompatible (truncationSumFiltration W (j + 1) L) (shiftedProjection W c x L) (degreeDefect D η l j c ((fun _ ↦ c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq h0 hL
    rw [← truncation_sum_equivariant _ g _ h0, ← hm g _ h0, degreeDefect, ← (weighted_digit_filtration_regular (successor_digit_weight_admissible hδ)).eqv g _ h0, IsReductionCompatible,
      common_ray_distance_rename_digits]
    exact hShiftLimitRayEquiv
  have l_sq_le_budget := O.up_is_zero_weight_lift h hG
  refine ⟨hδ, ⟨hm, fun L hL ↦ ?_⟩, shiftedProjection_le_scaled_partition hx.is_equivariant_replication_family.eqv c, fun L hL ↦ ?_, invariantWeight, hLimitModelEquiv⟩
  · simpa using ((hLimitModelEquiv L hL).zmodBaseDigit hL hp (successor_digit_weight_admissible hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq h0 hL
    rw [← hm g _ h0, ← l_sq_le_budget.is_equivariant_replication_family.eqv g _ h0, pairing_smul_eq]
    refine (embedding_preserves_matched_geometry h hG O.T limitMatchingWitness (subset_closure ⟨_, l_sq_le_budget.lift_eventually_shear_matched h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← SuccessorFiltrationRealization.gradedTarget, invariantWeight, cone_pairing_comm]
    exact (pairing_box_left_smul_self (O.G' (residueBasisVector 0)) _ c).trans (by rw [mul_eq_zero_of_ne, graded_residue_basis_norm_sq h hG, add_zero])
end ShiftedDigitProjections
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}
section
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
  [W.IsDense]

/-- Shifting a scaled bump lift at the window center gives the corresponding capped bump lift. -/
theorem SuccessorFiltrationRealization.lift_scaled_bump_shifted_projection (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
    {q : PrimePowerFiltration W (j + 1)} (hq : O.Lift (windowUpperNNReal η l) (windowBump η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • windowBump η l)
      (shiftedProjection W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
  have hR : l ≤ (windowUpperNNReal η l : ℝ) := (show l ≤ windowUpperEndpoint η l by unfold windowUpperEndpoint; nlinarith [h.width_pos, h.scale_at_least_one]).trans (Real.le_coe_toNNReal _)
  refine ShiftedDigitProjections.lift_shifted_projection_capped h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ ↦ ?_)
    (fun μ hμ ↦ ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(windowUpperNNReal η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.bump_le_and_pos_iff_mem μ).1, h.width_lt_one_quarter, h.width_pos]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e ↦ hμ ((h.bump_le_and_pos_iff_mem μ).2.1 e)),
      smul_eq_mul, mul_zero]

end
section
variable {D : SingleDigitFiltrationSystem W} {η l : ℝ}

/-- Relates a filtration to its successor indicator and bump lifts through a uniform squared distance estimate. -/
def IsWindowSuccessorStep (D : SingleDigitFiltrationSystem W) (η l : ℝ) {j : ℕ} (G : PrimePowerFiltration W j) (G' q : PrimePowerFiltration W (j + 1)) : Prop :=
  ∃ O : SuccessorFiltrationRealization D η l G, O.Lift 1 (windowIndicator η l) G' ∧ O.Lift (windowUpperNNReal η l) (windowBump η l) q ∧
    ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, IsLocallyUniform L →
    dist (shiftedProjection W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
structure IsFiniteStepPresentation (D : SingleDigitFiltrationSystem W) (η l : ℝ) where
  G : ∀ j, PrimePowerFiltration W j
  q : ∀ j, PrimePowerFiltration W (j + 1)
  zero : G 0 = fun _ => 0
  good : ∀ j, IsDiscriminantCoprimePrime D η l j (G j)
  step : ∀ j, IsWindowSuccessorStep D η l (G j) (G (j + 1)) (q j)

theorem exists_filtration_representation (h : FlatLocus p η l) : Nonempty (IsFiniteStepPresentation D η l) := by
  have H j (G : PrimePowerFiltration W j) (hG : IsDiscriminantCoprimePrime D η l j G) : ∃ G' q, IsDiscriminantCoprimePrime D η l (j + 1) G' ∧ IsWindowSuccessorStep D η l G G' q := by
    obtain ⟨O⟩ := nonempty_successor_realization h hG
    have hx : O.Lift l.toNNReal (Set.univ.indicator fun _ ↦ l.toNNReal)
        (fun E ↦ l.toNNReal • prependDigitFiltration G E) := by
      simpa [Set.indicator_univ, Pi.smul_def] using (O.successor_is_unit_weight_lift h hG).smul h hG l.toNNReal
    obtain ⟨q, hq, -⟩ := O.exists_window_bump_lift_from_test h hG MeasurableSet.univ (Set.subset_univ _) hx
    have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
    set φ : ℕ → ℝ → ℝ≥0 := fun n ↦ (fun _ ↦ l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • windowBump η l
    have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
        fun E ↦ l.toNNReal⁻¹ • shiftedProjection W l.toNNReal (fun E ↦ ((n : ℝ≥0) + 1) • q E) E := fun n ↦ by
      have := (O.lift_scaled_bump_shifted_projection h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
      rwa [inv_mul_cancel₀ (by simpa using hl)] at this
    refine (SuccessorFiltrationRealization.exists_lift_of_weight_l2_limit h hG lim (isDigitWeight_windowIndicator η l) (squeeze_zero (fun n ↦ integral_nonneg fun μ ↦ sq_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat)).elim fun G' hG' ↦ ?_
    · have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowIndicator η l μ) ^ 2 =
          l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 := fun μ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
          Real.coe_toNNReal _ hl.le]; field_simp
      simp only [eq, integral_const_mul]
      calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left (ShiftedDigitProjections.capped_scaled_bump_l2_error h (by simp)) (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
    refine ⟨G', q, ⟨hG'.is_equivariant_replication_family, fun β E hE ↦ hG'.toActionUnit h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ ↦ le_rfl,
      fun E hE ↦ ?_, fun E hE ↦ ?_, ?_⟩, O, hG', hq, fun ρ hρ L hL ↦ ?_⟩
    · have e : degreeDefect D η l j 1 (windowIndicator η l) E = windowDigitFiltration D η l (j + 1) E := by
        refine finset_box_fold_congr_on fun i hi ↦ congrArg (D.specialFiberSingleDigitFiltration · _) ?_
        have := Finset.mem_range.1 hi
        funext μ
        rw [ShiftedDigitProjections.successor_digit_weight_eq_ite (γ := windowIndicator η l) fun μ hμ ↦ Set.indicator_of_notMem hμ _]
        split_ifs <;> first | omega | rfl | simp
      exact e ▸ hG'.tendsto_of_approximation E hE
    · rw [hG'.totalValuation h hG hE, h.integrals_window_indicator_moments.1]; push_cast; ring
    · exact hG.next_up_le_prepend_of_between h hG'.is_equivariant_replication_family (by simpa using hG'.le)
        (by simpa using (O.scaled_up_is_zero_weight_lift h hG 1).mono h hG hG' le_rfl fun _ _ ↦ bot_le)
        (hG'.mono h hG (O.successor_is_unit_weight_lift h hG) le_rfl fun μ _ ↦ Set.indicator_le (fun _ _ ↦ le_rfl) μ)
    · have a := O.lift_scaled_bump_shifted_projection h hG hq hρ
      have b : O.Lift l.toNNReal (l.toNNReal • windowIndicator η l) fun E ↦ l.toNNReal • G' E := by simpa using hG'.smul h hG l.toNNReal
      rw [a.dist_eq_scaled_dist h hG b hL]
      exact (LiftBasisCoordinates.successor_model_dist_sq_eq_l2 a.filtrationEntropyProfile b.filtrationEntropyProfile hL h).le.trans (ShiftedDigitProjections.capped_scaled_bump_l2_error h hρ)
  choose hParallelToFirstPair q hg hs using H
  let T : ∀ j, {G : PrimePowerFiltration W j // IsDiscriminantCoprimePrime D η l j G} := fun j ↦
    Nat.rec ⟨_, zero_digit_filtration_admissible h⟩ (fun j G ↦ ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j ↦ (T j).1, fun j ↦ q j _ (T j).2, rfl, fun j ↦ (T j).2, fun j ↦ hs j _ (T j).2⟩⟩
end
namespace PrimePowerLiftAssembly
section
variable {i j n : ℕ} {E E' : DigitSampleSpace → ZMod (p ^ n)}

theorem lower_truncation_uniform (h : j ≤ n) (hE : IsLocallyUniform E) : IsLocallyUniform (reducedSubspaceHom p j ∘ E) := hE.comp (equal_fiber_sizes_truncate h)

theorem joint_uniform_reduce_prime_power_pair (h : i ≤ n) (h' : j ≤ n) (hE : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement (reducedSubspaceHom p i ∘ E) (reducedSubspaceHom p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := locally_uniform_pair_iff.1 hE
  exact locally_uniform_pair_iff.2 ⟨h1.comp (equal_fiber_sizes_truncate h), h2.comp (equal_fiber_sizes_truncate h'),
    h3.mono (fun _ _ e ↦ congrArg (reducedSubspaceHom p i) e) fun _ _ e ↦ congrArg (reducedSubspaceHom p j) e⟩

variable {x y : PrimePowerFiltration W j}

theorem lift_lift_eq_lift (h : i ≤ j) (h' : j ≤ n) (x : PrimePowerFiltration W i) : (x.up j).up n = x.up n :=
  funext fun _ ↦ congrArg x (funext fun _ ↦ zmod_truncate_truncate h h' _)

theorem lift_prime_power_equivariant (h : j ≤ n) (hx : IsEquivariantReplicationFamily x) : IsEquivariantReplicationFamily (x.up n) :=
  ⟨hx.eqv.comp (equal_fiber_sizes_truncate h), fun _ hE ↦ hx.replication_bound _ (lower_truncation_uniform h hE)⟩

theorem lift_prime_power_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE ↦
  (congrArg (x · ⊞₂ _) (funext fun _ ↦ zmod_truncate_add h _ _)).trans (le _ _ (joint_uniform_reduce_prime_power_pair h h hE))

theorem lift_prime_power_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := is_unit_truncate_prime_power h β.isUnit
  exact (congrArg x (funext fun _ ↦ by simp [zmod_truncate_mul h, hu])).trans (hx u _ (lower_truncation_uniform h hE))

/-- A prime shear convolution identity at a lower modulus persists upon lifting both filtration families. -/
theorem lift_prime_shear_box_eq (h : j ≤ n)
    (hx : ∀ L L', IsLocallyUniform (commonRefinement L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : IsLocallyUniform (commonRefinement E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' :=
  (congrArg (x · ⊞₂ _) (funext fun _ ↦ by simp [zmod_truncate_add h, zmod_truncate_mul h, zmod_truncate_eq_cast_hom h])).trans (hx _ _ (joint_uniform_reduce_prime_power_pair h h hE))

end
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
  [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {G' q x : PrimePowerFiltration W (j + 1)}

include h hG

/-- The three point test kernel is nonpositive on fixed points and its theta restriction is the indexed bump lift. -/
theorem test_kernel_nonpositive_and_cut_eq (hq : O.Lift (windowUpperNNReal η l) (windowBump η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    IsNonpositiveOnFixedPoints (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    restrictToDigitInterval W (thetaSeries η l)
            (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      indexedStep q (fun E => windowUpperNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_window_bump_lift_from_test h hG hS hA hx
  refine ⟨by simpa using (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (FiniteDigitModels.three_point_card h).ge
    (FiniteDigitModels.six_not_mem_projective_test_nodes h)).2 0, ?_⟩
  rw [e E₁ E₂ hE, indexedStep, indexedStep, hq'.eq_of_same_limit_data h hG hq (ae_eq_refl _) (projective_pair_uniform_and_equivalent hE _).1.joint_uniform_fst]
