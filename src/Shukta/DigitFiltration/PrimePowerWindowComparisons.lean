module

public import Shukta.DigitFiltration.PlaneWindowFourierPairings
public import Shukta.DigitFiltration.WeightedDigitReplication

/-! Constructs finite comparison frames for prime-power lifts, proves a successor shear identity, and approximates supported weights by disjoint geometric windows with paired filtration bounds. -/

section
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
    IsLocallyUniform (commonRefinement (windowLogLinearForm (g 0) ![E₁, E₂]) (windowLogLinearForm (g 1) ![E₁, E₂])) :=
  uniform_comp_bijective h (f := fun x ↦ (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e ↦ by
      simpa [Prod.ext_iff] using Matrix.mulVec_injective_of_isUnit hg (funext (Fin.forall_fin_two.2 $ Prod.ext_iff.1 e)))
section FiltrationSplitting
variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (j + 1))}
/-- For a uniform pair, weighted filtrations transformed by a unit matrix are relatively equivalent to their carryless models using the reduced matrix. -/
theorem pair_matrix_equiv_residue_digit_model (hp : 3 ≤ p) (h : IsLocallyUniform (commonRefinement E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) (hγ' : ∀ i, IsDigitWeight p (γ' i)) :
    IsReductionCompatible (truncationSumFiltration W (j + 1) E₁ ⊞₂ truncationSumFiltration W (j + 1) E₂)
      (weightedDigitFiltration D (j + 1) γ (windowLogLinearForm (g 0) ![E₁, E₂]) ⊞₂ weightedDigitFiltration D (j + 1) γ' (windowLogLinearForm (g 1) ![E₁, E₂]))
      (weightedDigitFiltration D (j + 1) γ (carrylessLinearPairCombination (zmodBaseDigit p 0 (g 0 0)) (zmodBaseDigit p 0 (g 0 1)) E₁ E₂) ⊞₂
        weightedDigitFiltration D (j + 1) γ' (carrylessLinearPairCombination (zmodBaseDigit p 0 (g 1 0)) (zmodBaseDigit p 0 (g 1 1)) E₁ E₂)) := open Fin in by
  obtain ⟨u₀, u₁, -⟩ := locally_uniform_pair_iff.1 $ joint_uniform_of_unit_pair_matrix h hg
  have := substitutionPullback (D := D) (uniform_two_component_function h) g hg ![γ, γ'] (forall_fin_two.2 ⟨hγ, hγ'⟩) _
    (forall_fin_two.2 ⟨(weighted_digit_filtration_regular hγ).eqv.idempotent_fixes_image u₀, (weighted_digit_filtration_regular hγ').eqv.idempotent_fixes_image u₁⟩)
    (fun α ↦ relative_equiv_refl _ _) hp
  simp [frameTruncationSum, finset_box_fold_split_two] at this
  convert this using 2 <;>
  · refine finset_box_fold_congr_on fun i hi ↦ ?_
    rw [digit_carryless_linear_pair_combination _ _ _ _ $ Finset.mem_range.1 hi]
    congr 1
    ext
    simp [linearCombinationAtDigit, windowLogLinearForm, sum_univ_two]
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
  ⟨eval_even_vector_uniform_of_reduction_ne $ reduced_standard_basis_ne_zero l, even_residue_input_eq_coordinate l ▸ modular_digit_realizes_singleton_block SuccessorBasisFiltrations.two_le_succ_prime_power _⟩
theorem even_residue_pair_digit_relation {a b : ℕ} (h : a ≠ b) : DigitFiltrationRelations (evenCoordinatePairSupport p j a b) (commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)) :=
  (even_residue_coordinate_digit_relation a).commonRefinement (even_residue_coordinate_digit_relation b) (Finset.disjoint_singleton.2 fun e ↦ h $ even_residue_coord_eq_iff.1 e)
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
theorem exists_finite_digit_comparison_frame (W : PrimeFiberFilteredSystem p) [W.IsDense] (j d : ℕ) : ∃ Ξ oppositeFiltration, IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration := open Finset DigitProbabilityLemmas in by
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  have hE : IsLocallyUniform fun ω (α : Fin d) ↦ evenResidueInput p j α ω := by
    simpa [even_residue_input_eq_coordinate] using uniform_of_distinct_digit_coordinates hq $ Fin.valEmbedding.trans evenIndexEmbedding
  obtain ⟨oppositeFiltration, opposite_pairs, ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported⟩, ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported⟩, -, hSingleDigitModelCompatible⟩ :=
    frame_truncation_has_opposite (W := W) hE $ by simpa [even_residue_input_eq_coordinate] using prefix_digit_tuple_realizes_block evenIndexEmbedding hq d
  have secondCorePeriod y := compatible_with_invariant_of_opposite (p := y) opposite_pairs ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported.finite_support_of_local_fixedness⟩ ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported.finite_support_of_local_fixedness⟩
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  have C := opposite_compatible_set_is_cone opposite_pairs
  have hCoordinateTupleDigitRelation I : DigitFiltrationRelations I (restrictDigitCoordinates I) := ⟨locally_uniform_restrict_digits I, realizes_base_block_iff_ker_eq.2 $ ker_restrict_digit_coordinates I⟩
  have hCoordinateComplementsCompatible : ∀ I ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d,
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (j + 1) fun α : Fin d ↦ evenResidueInput p j α) oppositeFiltration (kernelPartitionFiltration W $ restrictDigitCoordinates I) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ ↦ (secondCorePeriod _ fun g ↦ partitionFiltration_fixed_by_stabilizer
        (local_restrict_digit_coordinates ∅) g $ Subsingleton.elim _ _).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := mem_image.1 $ hI $ mem_insert_self _ _
      have basisPermutationAction := @even_residue_coordinate_digit_relation p _ j l
      have hd := disjoint_singleton_left.2 hn
      rw [insert_eq, show kernelPartitionFiltration W (restrictDigitCoordinates $ {evenResidueCoordinate p j l} ∪ I) = _ from
        (basisPermutationAction.commonRefinement (hCoordinateTupleDigitRelation I) hd).is.top.trans (partition_joint_eq_box_of_indep $ basisPermutationAction.indep_generated_of_disjoint_supports (hCoordinateTupleDigitRelation I) hd).1]
      exact C.box _ (weighted_digits_one_eq_full (D := D) basisPermutationAction.unitIntervalMeasure ▸ C.finsetBoxFold
        fun i hi ↦ by
          rw [mem_range] at hi
          exact hSingleDigitModelCompatible i hi _ $ ((D.eqv _ $ .const 1).idempotent_fixes_image $ basisPermutationAction.unitIntervalMeasure.comp $ equal_fiber_sizes_base_digit hi).mono
            fun _ _ e ↦ congrFun e ⟨l, mem_range.1 hl⟩) _
        $ ih fun m hm ↦ hI $ mem_insert_of_mem hm
  have hTruncationSumSingletonSupported (α : ℕ) : IsFixedOffCoordinates {evenResidueCoordinate p j α} (truncationSumFiltration W (j + 1) $ evenResidueInput p j α) :=
    (even_residue_coordinate_digit_relation α).fixed_off_of_depends_on (truncation_sum_nonnegative_and_fixed (even_residue_coordinate_digit_relation α).unitIntervalMeasure).2
  refine ⟨_, oppositeFiltration, opposite_pairs, fun x hx ↦ (secondCorePeriod x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy ↦ ?_, fun D γ hγ L hL hShiftNonnegative ↦ C.finsetBoxFold
      fun i hi ↦ by
        rw [mem_range] at hi
        exact hSingleDigitModelCompatible i hi _ $ ((D.eqv _ $ hγ i).idempotent_fixes_image $ hL.comp $ equal_fiber_sizes_base_digit hi).mono $ hShiftNonnegative i hi,
    fun I hI ↦ ?_⟩
  · obtain ⟨𝒦, flat, mem, replication_bound⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2
      (x := fun α : Fin d ↦ truncationSumFiltration W (j + 1) $ evenResidueInput p j α) fun α ↦ truncation_sum_nonnegative_and_fixed $ (locally_uniform_pi_iff.1 hE).1 α
    have cone := flat.is_box_cone_of_additive_cone
    have := IsFlatSubcone.flat_box_interchange flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      $ cone.finsetBoxFold (s := (univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ ↦ mem α
    rw [box_zero_right, box_zero_left] at this
    rw [frameTruncationSum, ← insert_erase $ mem_univ (⟨a, ha⟩ : Fin d), ← insert_erase
      $ mem_erase.2 ⟨fun e ↦ hab (congrArg Fin.val e).symm,
        mem_univ (⟨b, hb⟩ : Fin d)⟩,
      finset_box_fold_insert_of_mem_cone flat (by simp_all) fun i _ ↦ mem i,
      finset_box_fold_insert_of_mem_cone flat (by simp) fun i _ ↦ mem i]
    refine (congrArg (commonRayDistance · x y) this).trans $ relative_dist_unchanged_by_disjoint_box
      (J := ((univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d ↦ evenResidueCoordinate p j (α : ℕ)) ?_
      (replication_bound _ $ cone.finsetBoxFold fun α _ ↦ mem α) ((fixed_off_is_closed_cone _).1.finsetBoxFold fun α ha1 ↦
        (hTruncationSumSingletonSupported α).mono $ singleton_subset_iff.2 $ mem_image_of_mem _ ha1)
      ((fixed_off_is_closed_cone _).1.box _ ((hTruncationSumSingletonSupported a).mono subset_union_left) _
        $ (hTruncationSumSingletonSupported b).mono subset_union_right) hx hy
    simp only [disjoint_left, mem_image, mem_erase, mem_union, mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ $ Fin.ext $ even_residue_coord_eq_iff.1 e, h₁ $ Fin.ext $ even_residue_coord_eq_iff.1 e]
  ·
    rw [(hCoordinateTupleDigitRelation $ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d \ I).complement_eq_partition_box_union disjoint_sdiff,
      union_sdiff_of_subset hI]
    refine C.box _ (hCoordinateComplementsCompatible _ sdiff_subset) _ ?_
    have top := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 $ hCoordinateComplementsCompatible _ subset_rfl
    have p₁ := compatible_of_opposite_pair_member (DigitBlock.opposite_pairs _) $ DigitBlock.compatible_of_block_supported hReferenceTruncationBlockSupported
    have p₂ := compatible_of_opposite_pair_member (DigitBlock.opposite_pairs _) $ DigitBlock.compatible_of_block_supported hReferenceOppositeBlockSupported
    simp [MetricCone.FlatLocus, standard_block_neg_eq_coord_complement,
   show ∀ I, (DigitBlock.replicatedSupport I).top W = kernelPartitionFiltration W (restrictDigitCoordinates I) from fun _ ↦ rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, opposite_pairs.is_split_along_iff_pairing_sum_zero, cone_pairing_comm $ digitSupportComplement W _, cone_pairing_comm $ digitSupportComplement W _]
    rw [cone_pairing_comm $ kernelPartitionFiltration W _, cone_pairing_comm $ kernelPartitionFiltration W _] at top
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
    ((Equiv.bijective _).prodMap $ Equiv.bijective _)

/-- Evaluating the weighted tensor box on an even digit pair convolves the two weighted residue filtrations. -/
theorem tensor_box_even_digit_pair_eq (D : SingleDigitFiltrationSystem W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    subspaceTensorBox (digitTupleWeightedFiltration D γ) (digitTupleWeightedFiltration D γ') (evenDigitTuplePair p j a b) =
      weightedDigitFiltration D (j + 1) γ (evenResidueInput p j a) ⊞₂ weightedDigitFiltration D (j + 1) γ' (evenResidueInput p j b) := by
  simp [subspaceTensorBox, digitTupleWeightedFiltration, evenDigitTuplePair, Function.comp_def]

omit [Fact p.Prime] in
theorem even_pair_support_subset_prefix {a b d : ℕ} (ha : a < d) (hb : b < d) :
    evenCoordinatePairSupport p j a b ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d := by
  simp [evenCoordinatePairSupport, prefixDigitCoordinates, Finset.insert_subset_iff]
  aesop

theorem joint_uniform_add_keep_second {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement e e')) :
    IsLocallyUniform (commonRefinement (fun ω => e ω + e' ω) e') := DigitCombination.joint_uniform_add_keep_second h

variable [W.IsDense] {d : ℕ} {Ξ oppositeFiltration : W.M.F}

theorem IsFiniteDigitComparisonFrame.carryless_pair_sum_opposite_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (kernelPartitionFiltration W $ carrylessLinearPairCombination 1 1 (evenResidueInput p j a) $ evenResidueInput p j b) := by
  have hU := DigitProbabilityLemmas.locally_uniform_fst_of_pair $ carryless_linear_pair_uniform_of_ne one_ne_zero 1
    (@even_residue_pair_digit_relation p _ j _ _ hab).unitIntervalMeasure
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
    IsReductionCompatible Ξ (kernelPartitionFiltration W fun ω ↦ evenResidueInput p j a ω + evenResidueInput p j b ω) (kernelPartitionFiltration W $ carrylessLinearPairCombination 1 1 (evenResidueInput p j a) $ evenResidueInput p j b) := open DigitProbabilityLemmas in by
  have h := @even_residue_pair_digit_relation p _ j a b hab
  have fixed {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (evenResiduePair p j a b)) :=
    h.fixed_off_of_depends_on $ (partitionFiltration_fixed_by_stabilizer (W := W) $ h.unitIntervalMeasure.1.local_of_determined_by hf).mono hf
  refine (R.two a ha b hb hab _ _ (fixed $ determined_by_of_comp _ $ Function.uncurry (· + ·))
    $ fixed fun _ _ h ↦ by grind [carrylessLinearPairCombination]).trans (?_ : IsReductionCompatible _ _ _)
  replace h := h.unitIntervalMeasure
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod $ p ^ (j + 1))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := locally_uniform_pair_iff.1 $ joint_uniform_of_unit_pair_matrix h hg
  have := pair_matrix_equiv_residue_digit_model D hp h hg (γ := fun _ ↦ 1) (γ' := 0) (fun _ ↦ .const 1) fun _ ↦ .const 0
  simp [zero_digit_eq_cast_hom] at this u₀ u₁
  rw [weighted_digit_filtration_zero D u₁, weighted_digit_filtration_zero D $ locally_uniform_fst_of_pair $ carryless_linear_pair_uniform_of_ne one_ne_zero 0 h, box_zero_right, box_zero_right, weighted_digits_one_eq_full u₀, weighted_digits_one_eq_full $ locally_uniform_fst_of_pair $ carryless_linear_pair_uniform_of_ne one_ne_zero 1 h] at this
  convert this using 2
  funext ω
  simp [windowLogLinearForm]

/-- Convolving equivalent base pair filtrations with the corresponding scaled complements preserves equivalence and opposite compatibility. -/
theorem IsFiniteDigitComparisonFrame.pair_complement_box_equiv_and_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m' ∧ m < d ∧ m' < d)
    {u b : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u) (hb : IsFixedOverVariable (evenResiduePair p j 0 1) b) (hScaledFiltrationFixed : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration b)
    (tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u b) (θ : ℝ≥0) :
    IsReductionCompatible Ξ (u ⊞₂ θ • residuePairSumComplement W j m m') (b ⊞₂ θ • digitPairSumComplement W j m m') ∧
      ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (b ⊞₂ θ • digitPairSumComplement W j m m') := open Function in by
  obtain ⟨_, _, hmm, hm, hm'⟩ := hm
  obtain ⟨d0, d1, h0, h1⟩ : 0 < d ∧ 1 < d ∧ 0 ≠ m ∧ 1 ≠ m' := by omega
  let K := @kernelPartitionFiltration _ _ W
  let P := evenResiduePair p j
  let E := restrictZModDigitCoordinates p j.succ
  let F := E.prodCongr E
  let r := fun ω ↦ P 0 1 ω + P m m' ω
  let t := fun ω ↦ evenDigitTuplePair p j 0 1 ω + evenDigitTuplePair p j m m' ω
  have C := opposite_compatible_set_is_cone R.opposite_pairs
  have hs := R.neg _ $ Finset.union_subset (even_pair_support_subset_prefix d0 d1) $ even_pair_support_subset_prefix hm hm'
  have rel := @even_residue_pair_digit_relation p _ j
  have hdj := @even_coordinate_pair_support_disjoint p j 0 1 m m' $ by omega
  have hbase := rel zero_ne_one
  have htbase := @even_digit_pair_filtration_relations p _ j 0 1 zero_ne_one
  have h := hbase.commonRefinement (rel hmm) hdj
  have hi := (rel h0).indep_generated_of_disjoint_supports (rel h1) $ even_coordinate_pair_support_disjoint $ by omega
  have hr := partition_joint_eq_box_of_indep (W := W)
    $ hi.mono (determined_by_of_comp _ $ uncurry (· + ·)) $ determined_by_of_comp _ $ uncurry (· + ·)
  let l a b := carrylessLinearPairCombination (1 : ZMod p) 1 (evenResidueInput p j a) $ evenResidueInput p j b
  have det a b : IsDeterminedBy (l a b) (P a b) := by
    intro _ _ h
    simp_all [l, P, carrylessLinearPairCombination]
  have ht := partition_joint_eq_box_of_indep (W := W) $ hi.mono (det 0 m) $ det 1 m'
  have he := (show K t = _ by
    rw [show t = F ∘ commonRefinement (l 0 m) (l 1 m') by funext ω; simp [t, F, E, l, evenDigitTuplePair, carrylessLinearPairCombination]]
    exact partitionFiltration_eq_of_mutual_factor (determined_by_of_comp _ _) fun _ _ e ↦ F.injective e).trans ht.1
  have hA := R.carryless_pair_sum_opposite_compatible d0 hm h0
  have hB := R.carryless_pair_sum_opposite_compatible d1 hm' h1
  have htc := he.symm ▸ C.box _ hA _ hB
  have hc : IsReductionCompatible Ξ (K r) (K t) := by
    rw [he, show K r = _ from hr.1]
    exact (pairing_le_of_ray_equiv R.opposite_pairs hA hB (R.residue_sum_equiv_carryless_sum hp d0 hm h0)
      $ R.residue_sum_equiv_carryless_sum hp d1 hm' h1).2 (ht.2.trans hr.2.symm).le
  have pair {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (commonRefinement (P 0 1) $ P m m')) :
      conePairing (K Z) (digitSupportComplement W $ evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j m m') = -radialNorm (K Z) ^ 2 := by
    have hloc := h.unitIntervalMeasure.1.local_of_determined_by hf
    have flat := partition_compatible_of_disjoint $ block_support_of_input_fixed h.is
      $ (partitionFiltration_fixed_by_stabilizer (W := W) hloc).mono hf
    rw [MetricCone.FlatLocus, h.is.top, standard_block_neg_eq_coord_complement, cone_pairing_comm $ kernelPartitionFiltration W Z,
      pairing_partition_of_factors_through h.unitIntervalMeasure.1 hf, ← norm_sq_partitionFiltration (W := W) hloc] at flat
    linarith
  have bc := C.smul θ _ $ C.box _ htc _ hs
  have ub := (R.two 0 d0 1 d1 zero_ne_one _ _ (hbase.fixed_off_of_depends_on hu)
      $ hbase.fixed_off_of_depends_on hb).trans tendsto_of_approximation
  let D := (exists_uniform_digit_model (W := W)).some
  obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 hbase.unitIntervalMeasure
  have base := (partition_joint_eq_box_of_indep (W := W) ind).1.symm ▸ C.box _
    (weighted_digits_one_eq_full (D := D) u0 ▸ R.weighted_even_digit_opposite_compatible D (fun _ ↦ .const 1) d0) _
    (weighted_digits_one_eq_full (D := D) u1 ▸ R.weighted_even_digit_opposite_compatible D (fun _ ↦ .const 1) d1)
  have le := pairing_le_of_ray_dist R.opposite_pairs hScaledFiltrationFixed base (x := u)
  obtain ⟨_, B, e⟩ := (exists_common_sum_complement_blocks (W := W) hbase (rel hmm) hdj).1
  obtain ⟨_, B', e'⟩ := (exists_common_sum_complement_blocks (W := W)
    htbase (even_digit_pair_filtration_relations hmm) hdj).1
  have pu := partition_compatible_of_disjoint $ block_support_of_input_fixed B hu
  have pb := partition_compatible_of_disjoint $ block_support_of_input_fixed B' $ hb.mono fun _ _ e ↦ F.injective e
  rw [MetricCone.FlatLocus, B.top, e] at pu
  rw [MetricCone.FlatLocus, B'.top, e', (htbase.is.top (W := W)).symm.trans hbase.is.top] at pb
  rw [ub, zero_mul, add_zero] at le
  refine ⟨(pairing_le_of_ray_equiv R.opposite_pairs hScaledFiltrationFixed bc ub $ relative_equiv_nnreal_smul ((pairing_le_of_ray_equiv R.opposite_pairs htc hs hc $ relative_equiv_refl _ _).2 $ by
    rw [pair (Z := t) (determined_by_of_comp _ fun q : _ × _ ↦ F q.1 + F q.2),
      pair (Z := r) $ determined_by_of_comp _ $ uncurry (· + ·), hc.slopeMeasure.2.1]) θ).2 ?_,
    C.box _ hScaledFiltrationFixed _ bc⟩
  simp [cone_pairing_smul_right]
  simp only [sumInputComplement] at pu pb ⊢
  gcongr
  linarith

omit [W.IsDense] in
/-- Convolving with the scaled residue pair complement preserves fixedness off the union of the two pair supports. -/
theorem complement_box_fixed_off_pair_union {u : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) (boxReplicatedPairComplement j θ u i) :=
  (fixed_off_is_closed_cone _).1.box _
    ((even_residue_pair_digit_relation zero_ne_one).fixed_off_of_depends_on hu |>.mono Finset.subset_union_left) _
    ((fixed_off_is_closed_cone _).1.smul θ _
      $ sum_complement_supported_on_union (even_residue_pair_digit_relation zero_ne_one)
        (even_residue_pair_digit_relation $ by omega) $ even_coordinate_pair_support_disjoint $ by omega)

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
  let V f g := subspaceTensorBox (digitTupleWeightedFiltration (n := j + 1) D f) $ digitTupleWeightedFiltration (n := j + 1) D g
  let w f a := weightedDigitFiltration D j.succ f $ evenResidueInput p j a
  let c : ℕ → ℝ → ℝ≥0 := fun _ _ ↦ θ
  let b := ξ ⊞₂ V (γ ⊓ c) (γ' ⊓ c) (T 0 1)
  have rel := @even_digit_pair_filtration_relations p _ j 0 1 zero_ne_one
  have base := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  have hU := base.unitIntervalMeasure
  have hs {g : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p $ g i) :
      (∀ i, IsDigitWeight p $ (g - c) i) ∧ ∀ i, IsDigitWeight p ((g ⊓ c) i) :=
    ⟨fun i ↦ (h i).subtractProfiles measurable_const, fun i ↦ (h i).min measurable_const⟩
  obtain ⟨ha, hb0⟩ := hs hγ
  obtain ⟨ha', hb0'⟩ := hs hγ'
  have box f g : V f g (T 0 1) = w f 0 ⊞₂ w g 1 := tensor_box_even_digit_pair_eq ..
  have eb : w γ 0 ⊞₂ w γ' 1 = b := by
    have sum (f : ℕ → ℝ → ℝ≥0) : f - c + f ⊓ c = f := by
      funext i μ
      exact tsub_add_min ..
    change _ = ξ ⊞₂ _
    rw [hξ, box (γ ⊓ c) $ γ' ⊓ c]
    simpa only [sum γ, sum γ'] using (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).1
  have fixed {f g} (hf : ∀ i, IsDigitWeight p $ f i) (hg : ∀ i, IsDigitWeight p $ g i) :
      IsFixedOverVariable (T 0 1) (V f g $ T 0 1) :=
    product_filtration_fixed_by_pair (digit_tuple_filtration_regular (n := j + 1) D hf).eqv (digit_tuple_filtration_regular (n := j + 1) D hg).eqv rel.unitIntervalMeasure
  have hxf := hξ.symm ▸ box (γ - c) (γ' - c) ▸ fixed ha ha'
  refine ⟨radialNorm (V (c - γ) (c - γ') $ T 0 1) ^ 2, fun m N ↦ ?_⟩
  obtain ⟨Ξ, oppositeFiltration, R⟩ := exists_finite_digit_comparison_frame W j $ 2 * (m + N) + 4
  let a i := 2 * (m + i) + 2
  let y i := b ⊞₂ θ • digitPairSumComplement W j (a i) (a i + 1)
  let x i := boxReplicatedPairComplement j θ u $ m + i
  have B := ((digit_tuple_weights_complementary D hγ θ).subspaceTensorBox
    $ digit_tuple_weights_complementary D hγ' θ).localSubspaceOrderHom rel
      (J := fun i ↦ evenCoordinatePairSupport p j (a i) $ a i + 1) (w := fun i ↦ T (a i) $ a i + 1)
      (fun i ↦ even_digit_pair_filtration_relations $ by omega)
      (fun i ↦ even_coordinate_pair_support_disjoint $ by aesop)
      (fun i i' h ↦ even_coordinate_pair_support_disjoint $ by grind) hxf (by
        have h1 : ℕ → IsDigitWeight p (1 : ℝ → ℝ≥0) := fun _ ↦ .const 1
        have pair a {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p $ f i) (hg : ∀ i, IsDigitWeight p $ g i) :=
          (weighted_digits_add_smul_pairing (D := D) hf hg 0 (even_residue_coordinate_digit_relation (j := j) a).unitIntervalMeasure).2.2
        obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 hU
        rw [rel.is.top.symm.trans base.is.top, (partition_joint_eq_box_of_indep ind).1,
          ← weighted_digits_one_eq_full u0, ← weighted_digits_one_eq_full u1,
          tensor_box_even_digit_pair_eq, hξ,
          (weighted_pair_add_box_and_pairing D ha ha' h1 h1 hU).2,
          (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).2,
          pair 0 ha h1, pair 1 ha' h1, pair 0 ha hb0, pair 1 ha' hb0']
        simp [mul_add, Finset.mul_sum, ← integral_const_mul]
        have mulCap (a : ℝ≥0) : (θ : ℝ) * (↑(a - θ) * 1) = ↑(a - θ) * ↑(a ⊓ θ) := by
          rcases le_total a θ with h | h <;> simp [h, tsub_eq_zero_of_le, mul_comm]
        aesop) N
  have hxy i (hi : i ≤ N) : IsReductionCompatible Ξ (x i) (y i) ∧
      ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y i) :=
    R.pair_complement_box_equiv_and_compatible hp (by omega) hu
      (eb ▸ box γ γ' ▸ (fixed hγ hγ').mono (determined_by_of_comp _ _))
      (eb ▸ (opposite_compatible_set_is_cone R.opposite_pairs).box _
        (R.weighted_even_digit_opposite_compatible D hγ $ by omega) _
        (R.weighted_even_digit_opposite_compatible D hγ' $ by omega))
      (eb ▸ tendsto_of_approximation) θ
  have A := barycenter_norm_sq_add_ray_dist_sq_le R.opposite_pairs
    (fun i ↦ (hxy (min i N) $ min_le_right ..).2) (fun i ↦ (hxy (min i N) $ min_le_right ..).1) N
  have avg (f : ℕ → W.M.F) := filtration_average_congr_prefix (u := fun i ↦ f $ min i N)
    fun i hi ↦ congrArg f $ min_eq_left hi
  rw [avg x, avg y] at A
  let X := localSubspaceOrderHom x N
  let Y := localSubspaceOrderHom y N
  refine ⟨commonRayDistance Ξ X Y, ray_dist_nonneg .., A.trans B.1, fun z hz ↦ ?_⟩
  unfold evenPairTruncationSum
  rw [← R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz $ rel.fixed_off_of_depends_on hxf]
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
  have tt x : t (t x) = 0 := by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x ↦ by simp [tt])
      (LinearMap.ext fun x ↦ by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn ↦ by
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
  grind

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
    renameDigits (asymptoticSlope _ evenIndexEmbedding g) (commonRefinement (evenResidueInput p j a) $ evenResidueInput p j b) = commonRefinement (evalEvenResidueVector $ basisImage g a) (evalEvenResidueVector $ basisImage g b) := by
  simp [← rename_even_eval_eq_eval_aut]
  rfl

theorem transformed_even_pair_block_is (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    (transformedEvenPairBlock g a b).Is (commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b))) := open DigitBlock in by
  simpa [move, replicatedSupport, transformedEvenPairBlock, rename_digits_pair] using
    DigitProbabilityLemmas.realizes_moved_digit_block (@even_residue_pair_digit_relation p _ j _ _ h).is $ asymptoticSlope _ evenIndexEmbedding g

theorem pair_block_negate_eq_box (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    (transformedEvenPairBlock g a b).negateInput W = (transformedCoordinateBlock evenIndexEmbedding g a).negateInput W ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g b).negateInput W := by
  simp only [DigitBlock.negateInput, transformedEvenPairBlock, evenCoordinatePairSupport]
  rw [complement_union_eq_box_of_disjoint $ by simpa [even_residue_coord_eq_iff] using h]
  exact W.filtration_action_box _ _ _

theorem two_standard_residue_inputs_uniform (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    IsLocallyUniform (commonRefinement (evalEvenResidueVector (basisImage g a)) (evalEvenResidueVector (basisImage g b))) :=
  rename_digits_pair g a b ▸ (even_residue_pair_digit_relation h).unitIntervalMeasure.renameDigits (asymptoticSlope _ evenIndexEmbedding g)

theorem inward_shear_complement_eq_residue_sum (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).negateInput W = residuePairSumComplement W j (2 * i + 2) (2 * i + 3) := by
  have shift_scale_tendsto_atTop := @even_residue_pair_digit_relation p _ j (2 * i + 2) (2 * i + 3) $ by omega
  have hd : Disjoint (evenCoordinatePairSupport p j 0 1) (evenCoordinatePairSupport p j (2 * i + 2) $ 2 * i + 3) :=
    even_coordinate_pair_support_disjoint $ by omega
  have hR : Renaming (asymptoticSlope _ evenIndexEmbedding $ shearFreshIntoBase p j i).1
      (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) := by
    refine (finitary_renaming_on_support_union evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl ↦ ?_).mono ?_
    · simp at hl
      exact (shear_fresh_into_base_images i).2.2 l (by omega) $ by omega
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [evenCoordinatePairSupport, evenResidueCoordinate]
      · simp only [shearFreshIntoBase, shear_transform_apply, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [evenCoordinatePairSupport, evenResidueCoordinate]
  simp [DigitBlock.negateInput, transformedEvenPairBlock]
  rw [shift_scale_tendsto_atTop.complement_eq_partition_box_union hd]
  have scaledConv : asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i) • digitSupportComplement W _ = _ :=
    (DigitBlock.block_complement_eq_of_support_eq (B := ⟨_, _⟩) (B' := DigitBlock.replicatedSupport _) hR.renaming_fixes_coord_and_compl.2).trans $ one_smul _ _
  rw [show ∀ (g : DigitRenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.filtration_action_box, scaledConv,
    smul_partitionFiltration _ shift_scale_tendsto_atTop.is.localExpansion, residuePairSumComplement, sumInputComplement]
  congr 2
  rw [rename_digits_pair, (shear_fresh_into_base_images i).1, (shear_fresh_into_base_images i).2.1]
  ext ω <;> simp [hom_eval_add]

theorem inward_shear_block_is_base_residue_pair (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).Is (evenResiduePair p j 0 1) := by
  have e := (@shear_fresh_into_base_images p j i).2.2
  have := transformed_even_pair_block_is (shearFreshIntoBase p j i) zero_ne_one
  simp_all

/-- The off block setoid agrees with the complement partition of a fresh pair when its images are the base vectors. -/
theorem off_block_setoid_eq_of_pair_images {g : PrimePowerFinitaryAut p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : basisImage g m = residueBasisVector 0)
    (h₁ : basisImage g m' = residueBasisVector 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → basisImage g l = residueBasisVector l) :
    (transformedEvenPairBlock g 0 1).offBlockSetoid = complCoordPartition (evenCoordinatePairSupport p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  set σ := (asymptoticSlope _ evenIndexEmbedding g).1.symm
  have hRenamingFixesNonEven n (hn : ∀ l, evenResidueCoordinate p j l ≠ n) z : σ z n = z n :=
    congrFun ((finitary_renaming_on_prefix_support evenIndexEmbedding hq hd).renaming_inv.1 z) ⟨n, fun hm ↦ by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm
      simp_all⟩
  have activeFiberSum {l l'} (e : basisImage g l = residueBasisVector l') (x y : DigitSampleSpace) :
      σ x (evenResidueCoordinate p j l) = σ y (evenResidueCoordinate p j l) ↔ x (evenResidueCoordinate p j l') = y (evenResidueCoordinate p j l') := by
    rw [← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← even_residue_input_eq_coordinate, ← even_residue_input_eq_coordinate]
    have t := rename_even_eval_eq_eval_aut g $ residueBasisVector l
    rw [show g.1 _ = _ from e] at t
    rw [evenResidueInput, evenResidueInput, ← t]
    rfl
  have hOutsideEvenPairSupport {a b n} (hn : ∀ l, evenResidueCoordinate p j l ≠ n) : n ∉ evenCoordinatePairSupport p j a b := by
    simp [evenCoordinatePairSupport, fun l ↦ (hn l).symm]
  have out {a b l} : evenResidueCoordinate p j l ∉ evenCoordinatePairSupport p j a b ↔ l ≠ a ∧ l ≠ b := by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, evenResidueCoordinate p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl
         simpa [transformedEvenPairBlock, σ, hRenamingFixesNonEven n hl] using congrFun e ⟨n, hOutsideEvenPairSupport hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | hFirstCoordinateCase
    · exact (activeFiberSum h₀ x y).1 $ congrFun e ⟨_, out.2 $ by omega⟩
    rcases eq_or_ne l 1 with rfl | l1
    · exact (activeFiberSum h₁ x y).1 $ congrFun e ⟨_, out.2 $ by omega⟩
    exact (activeFiberSum (h l hFirstCoordinateCase l1 la lb) x y).1 $ congrFun e ⟨_, out.2 ⟨hFirstCoordinateCase, l1⟩⟩
  · obtain ⟨hFirstCoordinateCase, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (activeFiberSum h₀ x y).2 $ congrFun e ⟨_, out.2 $ by omega⟩
    rcases eq_or_ne l m' with rfl | hIndexNeFreshSecond
    · exact (activeFiberSum h₁ x y).2 $ congrFun e ⟨_, out.2 $ by omega⟩
    exact (activeFiberSum (h l hFirstCoordinateCase l1 lm hIndexNeFreshSecond) x y).2 $ congrFun e ⟨_, out.2 ⟨lm, hIndexNeFreshSecond⟩⟩

omit [Fact p.Prime] in
theorem exists_translate_dist_sq_eq_two_norm_sq (I : Finset RichIndex) :
    ∃ m, ∀ i ≥ m, Disjoint (evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) I := open Finset Prod in by
  refine ⟨I.sup snd + 1, fun i hi ↦ disjoint_left.2 fun n hn hI ↦ ?_⟩
  have h₁ : n.2 ≤ I.sup snd := le_sup (f := snd) hI
  simp [evenCoordinatePairSupport] at hn
  rcases hn with rfl | rfl <;> simp only [evenResidueCoordinate, digitCoordinate] at h₁ <;> change 2 * _ ≤ _ at h₁ <;> omega

/-- Assigns a constant real weight to each selected coordinate and zero elsewhere. -/
def constantCoordinateWeights (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem constant_coordinate_weights_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    constantCoordinateWeights s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [constantCoordinateWeights, Finsupp.single_apply]

theorem constant_coordinate_weights_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    constantCoordinateWeights {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  grind [constantCoordinateWeights]

abbrev CoordinateSubspace (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)

omit [Fact p.Prime] in
theorem coordinate_pair_span_eq_of_images_eq {g g' : PrimePowerFinitaryAut p j} {a b a' b' : ℕ} (h : basisImage g a = basisImage g' a') (h' : basisImage g b = basisImage g' b') :
    CoordinateSubspace g {a, b} = CoordinateSubspace g' {a', b'} := by
  simp_all [CoordinateSubspace]

omit [Fact p.Prime] in
theorem mem_coordinate_submodule_iff_support (g : PrimePowerFinitaryAut p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : basisImage g l ∈ CoordinateSubspace g s :=
  by aesop

omit [Fact p.Prime] in
theorem coordinate_span_eq_of_mutual_mem {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, basisImage g l ∈ CoordinateSubspace g' s')
    (h' : ∀ l ∈ s', basisImage g' l ∈ CoordinateSubspace g s) : CoordinateSubspace g s = CoordinateSubspace g' s' :=
  open Submodule in le_antisymm (span_le.2 fun _ ⟨l, hl, e⟩ ↦ e ▸ h l hl)
    $ span_le.2 fun _ ⟨l, hl, e⟩ ↦ e ▸ h' l hl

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
  hx.congr h hG (constant_weight_models_eq_of_span_eq h hG g g' s s' e ϱ _ _ (constant_coordinate_weights_apply s ϱ) $ constant_coordinate_weights_apply s' ϱ)

theorem coordinateMatchedClosure.finiteCoordinateSubmodule (e : CoordinateSubspace g s = CoordinateSubspace g' s') (hx : x ∈ coordinateMatchedClosure G g s ϱ) : x ∈ coordinateMatchedClosure G g' s' ϱ :=
  closure_mono (fun _ hy ↦ eventually_matched_of_coordinate_span_eq h hG e hy) hx

theorem coordinateMatchedClosure.move (hx : x ∈ coordinateMatchedClosure G g s ϱ) (g' : PrimePowerFinitaryAut p j) : asymptoticSlope _ evenIndexEmbedding g' • x ∈ coordinateMatchedClosure G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F $ asymptoticSlope _ evenIndexEmbedding g').continuous hx fun y hy ↦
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
  have := selectedCard h 6 0
  have := selectedCard h 6 2
  have := selectedCard h 6 3
  simp_all [projectiveTestNodes]

theorem four_ne_zero_of_flat_locus (h : FlatLocus p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast selectedCard h 4 0

def recoverAtThreePoints (p : ℕ) (l : ℝ) : ℝ≥0 := ((projectiveTestNodes p).card : ℝ≥0) * l.toNNReal

theorem recover_at_three_points_eq_upper_add (h : FlatLocus p η l) : recoverAtThreePoints p l = windowUpperNNReal η l + thetaSeries η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, recoverAtThreePoints, three_point_card h, thetaSeries, windowUpperNNReal, windowUpperEndpoint]
  push_cast
  repeat rw [Real.coe_toNNReal _ $ by nlinarith [h.scale_at_least_one, h.width_pos, h.width_lt_one_quarter]]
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
theorem exists_three_point_convolution_split (h : FlatLocus p η l) : ∃ mainLineWeight otherLineWeight, IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight :=
  let ⟨a, b, hp, hm, s, hc⟩ := exists_three_point_window_weights h
  ⟨a, b, hp, hm, fun μ hμ ↦ (s μ hμ).imp_right And.left, hc⟩

/-- Multiplying an indicator weight by a window or its complement restricts the weight to the intersection or difference, respectively. -/
theorem indicator_mul_window_and_complement (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ truncateAtLevel η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ truncateAtLevel η l).indicator γ := by
  constructor <;> ext x <;> by_cases x ∈ S <;> by_cases x ∈ truncateAtLevel η l <;> simp [windowIndicator, *]

variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

/-- In the ambient set containing the window, the main weight times the bump equals the bump squared plus the theta contribution. -/
theorem IsThreePointConvolutionSplit.main_weight_mul_bump_eq (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (h : FlatLocus p η l)
    (hA : truncateAtLevel η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator mainLineWeight μ * windowBump η l μ : ℝ) = windowBump η l μ * windowBump η l μ + thetaSeries η l * windowBump η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ truncateAtLevel η l
  · rw [Set.indicator_of_mem $ hA hw, show mainLineWeight μ = windowBump η l μ + thetaSeries η l by
      rw [← hp, tsub_add_cancel_of_le (tsub_pos_iff_lt.1 $ hp ▸ (h.bump_le_and_pos_iff_mem μ).2.2 hw).le]]
    aesop
  · simp [show windowBump η l μ = 0 by simpa [hw] using (h.bump_le_and_pos_iff_mem μ).2]

variable [W.IsDense] (D : SingleDigitFiltrationSystem W)

theorem IsThreePointConvolutionSplit.specialFiberSingleDigitFiltration (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S)
    {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) :
    realPlaceFourierKernel p (projectiveTestNodes p) (fun v => D.specialFiberSingleDigitFiltration (S.indicator fun _ => l.toNNReal) (projectiveLinearDigit e e' v))
        (6 : ZMod p) =
      D.specialFiberSingleDigitFiltration (S.indicator mainLineWeight) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.specialFiberSingleDigitFiltration (S.indicator otherLineWeight) fun ω => 1 * e ω + 2 * e' ω := open Finsupp in by
  obtain ⟨g, hg⟩ : ∃ g : DigitRenamingGroup, ∀ γ, IsDigitWeight p γ → ∀ v, D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) =
      g • (D.B $ .refl ℕ).F γ (projectiveLineVector p (single 0 1) (single 1 1) v) := by
    have hc : IsLocallyUniform (commonRefinement (tensorFunctional p 0) $ tensorFunctional p 1) :=
      (uniform_of_distinct_digit_coordinates (Fact.out : p.Prime).two_le Fin.valEmbedding).comp
        $ equal_fiber_sizes_of_equiv $ finTwoArrowEquiv $ ZMod p
    obtain ⟨g, rfl, rfl⟩ := hc.exists_rename_pair_of_same_law he
    refine ⟨g, fun γ hγ v ↦ ?_⟩
    have line : constraintProjection p (.refl ℕ) (projectiveLineVector p (single 0 1) (single 1 1) v) =
        projectiveLinearDigit (tensorFunctional p 0) (tensorFunctional p 1) v := by
      cases v with
      | infty => exact digit_linear_form_single_one _ 1
      | coe s =>
        simp only [projectiveLineVector, projectiveLinearDigit, hom_eval_add, digit_linear_form_smul, digit_linear_form_single_one, ZMod.natCast_zmod_val]
        rfl
    rw [D.link _ γ _ hγ (by
      cases v with
      | infty => simp [projectiveLineVector]
      | coe s => exact fun h ↦ by simpa [projectiveLineVector] using DFunLike.congr_fun h 0), line, D.eqv γ hγ g _ (locally_uniform_pair_iff.1 (projective_pair_uniform_and_equivalent hc v).1).1]
    cases v <;> rfl
  rw [funext (hg _ $ (IsDigitWeight.const _).nonneg_memLp_indicator hS), ← smul_fiber_eq_fiber_smul, hb.projectiveConvolution _ _ _ _
    (SuccessorBasisFiltrations.linear_independent_distinct_basis_pair zero_ne_one) S hS, smul_box_eq,
    ← hg _ $ hb.hp.nonneg_memLp_indicator hS, ← hg _ $ hb.hm.nonneg_memLp_indicator hS]
  simp [projectiveLinearDigit]

end
section
variable {j : ℕ} {η l : ℝ}

theorem zero_digit_eq_residue_of_val (c : ZMod p) : zmodBaseDigit p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c :=
  DigitFrameOperations.zero_digit_nat_lift_eq c
theorem zero_digit_of_prime_power_one : zmodBaseDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simp [zmodBaseDigit]
theorem reduce_residue_vector_add (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a + b) = reduceFinsuppModPrime a + reduceFinsuppModPrime b :=
  SuccessorBasisFiltrations.reduce_residue_vector_add a b
theorem basis_coordinates_independent (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduceFinsuppModPrime (basisImage g a), reduceFinsuppModPrime (basisImage g b)] := by
  obtain ⟨reduceFinitaryAutomorphism, -, hb, -⟩ := exists_surjective_finitary_mod_prime (p := p) (n := j)
  convert ((SuccessorBasisFiltrations.linear_independent_distinct_basis_pair (p := p) h).map' (reduceFinitaryAutomorphism g).1.toLinearMap $ LinearEquiv.ker _) using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_residue_basis_vector]
theorem reduced_basis_image_ne_zero (g : PrimePowerFinitaryAut p j) (a : ℕ) : reduceFinsuppModPrime (basisImage g a) ≠ 0 :=
  SuccessorBasisFiltrations.reduced_basis_image_ne_zero g a
omit [Fact p.Prime] in
theorem even_eval_determined_by_basis_pair {g : PrimePowerFinitaryAut p j} {a b : ℕ} {x : PrimePowerCoordinateModule p j} (h : x ∈ CoordinateSubspace g {a, b}) :
    IsDeterminedBy (evalEvenResidueVector x) (commonRefinement (evalEvenResidueVector $ basisImage g a) $ evalEvenResidueVector $ basisImage g b) := by
  simp [CoordinateSubspace] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  simp_all [evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
/-- Lifts a prime residue to a prime power ring using its least natural representative. -/
abbrev liftResidueRepresentative (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
/-- Forms the two by two matrix whose rows have slopes six and two lifted to the prime power ring. -/
def testSlopeMatrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, liftResidueRepresentative j (6 : ZMod p); 1, liftResidueRepresentative j (2 : ZMod p)]
theorem is_unit_lifted_test_slope_sub (h : FlatLocus p η l) : IsUnit (liftResidueRepresentative j (6 : ZMod p) - liftResidueRepresentative j (2 : ZMod p)) := by
  rw [is_unit_iff_lowest_digit_ne_zero]
  intro z
  have e := lowest_digit_add (liftResidueRepresentative j (6 : ZMod p) - liftResidueRepresentative j (2 : ZMod p)) $ liftResidueRepresentative j (2 : ZMod p)
  rw [sub_add_cancel, z, zero_add, zero_digit_eq_residue_of_val, zero_digit_eq_residue_of_val] at e
  exact four_ne_zero_of_flat_locus h $ by grind
theorem is_unit_test_slope_matrix (h : FlatLocus p η l) : IsUnit (testSlopeMatrix p j) := open Matrix in by
  rw [isUnit_iff_isUnit_det, testSlopeMatrix, det_fin_two_of]
  convert (is_unit_lifted_test_slope_sub h).neg using 1
  ring
structure Base (g : PrimePowerFinitaryAut p j) : Prop where
  main_line_eq_first_basis : basisImage g 0 + liftResidueRepresentative j (6 : ZMod p) • basisImage g 1 = residueBasisVector 0
  two : basisImage g 0 + liftResidueRepresentative j (2 : ZMod p) • basisImage g 1 = residueBasisVector 1
  sp : CoordinateSubspace g {0, 1} = CoordinateSubspace 1 {0, 1}

/-- Every flat digit window admits a finitary basis realizing the two test slopes in the standard coordinate plane. -/
theorem exists_test_slope_basis (h : FlatLocus p η l) : ∃ g : PrimePowerFinitaryAut p j, Base g := open Finset Submodule SuccessorBasisFiltrations in by
  obtain ⟨u, hu⟩ := is_unit_lifted_test_slope_sub h
  set mainSlopeLift := liftResidueRepresentative j (6 : ZMod p)
  set c2 := liftResidueRepresentative j (2 : ZMod p)
  obtain ⟨Y, hSecondBasisVectorFormula⟩ : ∃ Y : PrimePowerCoordinateModule p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (residueBasisVector 0 - residueBasisVector 1) := by simp
  have hY : (mainSlopeLift - c2) • Y = residueBasisVector 0 - residueBasisVector 1 := by rw [hSecondBasisVectorFormula, smul_smul, ← hu, Units.mul_inv, one_smul]
  have hBasisOrProductIdentity := sub_add_cancel (residueBasisVector 0 : PrimePowerCoordinateModule p j) $ mainSlopeLift • Y
  have e2 : residueBasisVector 0 - mainSlopeLift • Y + c2 • Y = residueBasisVector 1 := by linear_combination (norm := module) -hY
  have w := linear_independent_distinct_basis_pair (p := p) zero_ne_one
  rw [← reduce_residue_basis_vector, ← reduce_residue_basis_vector, ← hBasisOrProductIdentity, ← e2, reduce_residue_vector_add, reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_vector_smul, zero_digit_eq_residue_of_val, zero_digit_eq_residue_of_val] at w
  obtain ⟨g, hNonnegativeOrCompatible, g1⟩ := LiftBasisCoordinates.exists_aut_first_two_of_reduce_indep (a := residueBasisVector 0 - mainSlopeLift • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      $ by simp_all).1
  have e0 : residueBasisVector 0 ∈ CoordinateSubspace (1 : PrimePowerFinitaryAut p j) {0, 1} := mem_coordinate_submodule_iff_support 1 (by simp)
  have hBasisSpanOrCardinality := hSecondBasisVectorFormula ▸ smul_mem _ _ (sub_mem e0 $ mem_coordinate_submodule_iff_support 1 (by simp))
  have hPairingOrBasisIdentity : basisImage g 0 + mainSlopeLift • basisImage g 1 = residueBasisVector 0 := by simp_all
  have s2 : basisImage g 0 + c2 • basisImage g 1 = residueBasisVector 1 := by simp_all
  have m : ∀ c, basisImage g 0 + c • basisImage g 1 ∈ CoordinateSubspace g {0, 1} := fun c ↦
    add_mem (mem_coordinate_submodule_iff_support g $ by simp) $ smul_mem _ c $ mem_coordinate_submodule_iff_support g $ by simp
  refine ⟨g, hPairingOrBasisIdentity, s2, coordinate_span_eq_of_mutual_mem ?_ ?_⟩ <;>
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, identity_basis_image]
  · aesop
  grind
namespace Base
variable {g : PrimePowerFinitaryAut p j} (hg : Base g)
include hg
theorem even_input_zero_eq_main_line_eval : evenResidueInput p j 0 = fun ω => evalEvenResidueVector (basisImage g 0) ω + liftResidueRepresentative j (6 : ZMod p) * evalEvenResidueVector (basisImage g 1) ω := by
  funext ω
  show evalEvenResidueVector (residueBasisVector 0) ω = _
  rw [← hg.main_line_eq_first_basis]
  simp [hom_eval_add, digit_linear_form_smul]
theorem even_input_one_eq_other_line_eval : evenResidueInput p j 1 = fun ω => evalEvenResidueVector (basisImage g 0) ω + liftResidueRepresentative j (2 : ZMod p) * evalEvenResidueVector (basisImage g 1) ω := by
  funext ω
  show evalEvenResidueVector (residueBasisVector 1) ω = _
  rw [← hg.two]
  simp [hom_eval_add, digit_linear_form_smul]
theorem bundle_step_integral_eq_zero : windowLogLinearForm (testSlopeMatrix p j 0) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 0 := by
  rw [hg.even_input_zero_eq_main_line_eval]
  funext ω
  simp [windowLogLinearForm, testSlopeMatrix]
theorem test_matrix_second_row_eq_even_input_one : windowLogLinearForm (testSlopeMatrix p j 1) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 1 := by
  rw [hg.even_input_one_eq_other_line_eval]
  funext ω
  simp [windowLogLinearForm, testSlopeMatrix]
theorem local_of_determined_by : IsDeterminedBy (commonRefinement (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) (evenResiduePair p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), basisImage g l ∈ CoordinateSubspace (1 : PrimePowerFinitaryAut p j) {0, 1} := fun l hl ↦
    hg.sp ▸ mem_coordinate_submodule_iff_support g hl
  intro ω ω' e
  exact Prod.ext (even_eval_determined_by_basis_pair (m 0 (by simp)) ω ω' e) $ even_eval_determined_by_basis_pair (m 1 (by simp)) ω ω' e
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
  uniform_comp_bijective h (((Equiv.prodComm Γ Δ).prodCongr $ Equiv.refl Θ).trans
    $ Equiv.prodAssoc Δ Γ Θ).bijective
/-- Padding by the scaled shift partition makes the convolution invariant under adding the independent shift to the input. -/
theorem box_shift_eq_with_independent_padding [W.IsDense] [AddCommGroup Γ] {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • kernelPartitionFiltration W E) {L A : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement L Y) A))
    {y : W.M.F}
    (hN : IsNonpositiveOnFixedPoints y) (hy : IsFixedOverVariable Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • kernelPartitionFiltration W A = (y ⊞₂ x L) ⊞₂ ϱ • kernelPartitionFiltration W A := by
  obtain ⟨hLeftSubpairUniform, hCompanionInputUniform, i⟩ := locally_uniform_pair_iff.1 h
  have hL := (locally_uniform_pair_iff.1 hLeftSubpairUniform).1
  have hLeftShiftIndep := i.mono (determined_by_pair_left L Y) fun _ _ e ↦ e
  have iY := (locally_uniform_pair_iff.1 $ joint_uniform_rotate_triple h).2.2
  have hShiftPartitionFixedOverPair : IsFixedOverVariable (commonRefinement L A) (ϱ • kernelPartitionFiltration W A) :=
    ((fixed_over_variable_is_closed_cone A).1.smul ϱ _ $ partitionFiltration_fixed_by_stabilizer hCompanionInputUniform.1).mono $ determined_by_pair_right L A
  rw [← (box_dist_assoc_of_indep iY hN hy ((hx.idempotent_fixes_image (locally_uniform_pair_iff.1 $ joint_uniform_add_keep_second $ locally_uniform_pair_iff.2
      ⟨hL, hCompanionInputUniform, hLeftShiftIndep⟩).1).mono fun _ _ e ↦ congrArg (fun z ↦ z.1 + z.2) e) hShiftPartitionFixedOverPair).2,
    ← (box_dist_assoc_of_indep iY hN hy ((hx.idempotent_fixes_image hL).mono $ determined_by_pair_left L A) hShiftPartitionFixedOverPair).2,
    (box_shift_eq_of_le_scaled_partition hx hle hL hLeftShiftIndep fun a ↦ a : x (fun ω ↦ L ω + A ω) ⊞₂ _ = _)]

/-- The padded indexed step is fixed by a renaming that shifts its first input and fixes the second input and padding variable. -/
private theorem indexed_step_box_invariant_under_shift [W.IsDense] {x y : (DigitSampleSpace → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (lx : Le x fun E ↦ ϱ • kernelPartitionFiltration W E) (ly : Le y fun E ↦ ϱ • kernelPartitionFiltration W E)
    {E₁ E₂ A : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform $ commonRefinement (commonRefinement E₁ E₂) A) {τ : DigitRenamingGroup}
    (t11 : renameDigits τ E₁ = fun ω ↦ E₁ ω + A ω) (t21 : renameDigits τ E₂ = E₂) (tileEnd : renameDigits τ A = A)
    v :
    τ • (indexedStep x y E₁ E₂ v ⊞₂ ϱ • kernelPartitionFiltration W A) = indexedStep x y E₁ E₂ v ⊞₂ ϱ • kernelPartitionFiltration W A := by
  obtain ⟨u, hCompanionInputUniform, i⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨l, c, -⟩ := projective_pair_uniform_and_equivalent u v
  obtain ⟨hEvenBasisCoordinateUniform, hSecondComponentMembership, -⟩ := locally_uniform_pair_iff.1 l
  rw [smul_box_eq, smul_comm τ ϱ, smul_partitionFiltration τ hCompanionInputUniform.1, tileEnd, indexedStep, smul_box_eq, hx.eqv τ _ hEvenBasisCoordinateUniform, hy.eqv τ _ hSecondComponentMembership]
  cases v with
  | infty =>
    erw [t11, t21]
    exact box_shift_eq_with_independent_padding hy.eqv ly hE (hx.replication_bound _ hEvenBasisCoordinateUniform) $ hx.eqv.idempotent_fixes_image hEvenBasisCoordinateUniform
  | coe s =>
    have t : renameDigits τ (projectiveLinearDigit (p := p) E₁ E₂ s) = fun ω ↦ projectiveLinearDigit (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω ↦ (congrArg₂ (· + _ * ·) (congrFun t11 ω) $ congrFun t21 ω).trans $ add_right_comm ..
    rw [t, show renameDigits τ (projectiveComplementDigit (p := p) E₁ E₂ s) = _ from t21, cone_box_comm $ x _, cone_box_comm $ x _]
    exact box_shift_eq_with_independent_padding hx.eqv lx (locally_uniform_pair_iff.2 ⟨l, hCompanionInputUniform, i.mono c fun _ _ e ↦ e⟩)
      (hy.replication_bound _ hSecondComponentMembership) $ hy.eqv.idempotent_fixes_image hSecondComponentMembership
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
    $ by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]).unitIntervalMeasure
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem graded_target_basis_pair_sum (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b) = O.gradedTarget (basisFiltrationSum G g {a, b}) := by
  rw [basisFiltrationSum, convolution_pair_of_ne hab,
    O.embedding_box_on_matched_closure h hG (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g a).stepBoxUnion_mem_sublattice (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g b).stepBoxUnion_mem_sublattice]
variable {O}
theorem projectiveConvolution {mainLineWeight otherLineWeight : ℝ → ℝ≥0} (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) {S : Set ℝ} (hS : MeasurableSet S)
    {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ ↦ l.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E ↦ l.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) (6 : ZMod p)) := open Finset Matrix in by
  have hE := two_standard_residue_inputs_uniform g zero_ne_one
  have hy := O.scaled_up_is_zero_weight_lift h hG l.toNNReal
  obtain ⟨hSelectedPairUniform, hThirdInputUniform, hBasePairIndepThird⟩ := locally_uniform_pair_iff.1 $ base_pair_with_third_uniform (p := p) (j := j)
  have ind := hBasePairIndepThird.mono hg.local_of_determined_by fun _ _ e ↦ e
  constructor
  ·
    refine IsFixedOverVariable.mono (fun σ hs1 ↦ ?_) hg.local_of_determined_by
    rw [smul_fiber_eq_fiber_smul]
    exact congrArg (realPlaceFourierKernel p _ · _) (funext fun v ↦
      (product_filtration_fixed_by_pair hx.is_equivariant_replication_family.eqv hy.is_equivariant_replication_family.eqv (projective_pair_uniform_and_equivalent hE v).1).mono (projective_pair_uniform_and_equivalent hE v).2.1 σ hs1)
  ·
    refine eventually_matched_of_coordinate_span_eq h hG hg.sp ?_
    convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p)
      (fun v _ ↦ (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    simp [constant_coordinate_weights_pair zero_ne_one, recoverAtThreePoints, three_point_card h]
  ·
    rw [hx.embedding_preserves_plane_convolution h hG g _ _,
      hb.projectiveConvolution _ _ _ _ (basis_coordinates_independent g zero_ne_one) S hS, hg.main_line_reduction_eq_first_basis, hg.other_line_reduction_eq_second_basis,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 _ _ hg.sp,
      ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    rfl
  ·
    have B (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
      c • pairWindowBaseFiltration D η l j X Y ⊞₂
          endpointDigitPlaneConvolution D η l j (S.indicator fun _ ↦ l.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
        degreeDefect D η l j c (S.indicator mainLineWeight) (carrylessLinearPairCombination 1 6 X Y) ⊞₂ degreeDefect D η l j c (S.indicator otherLineWeight) (carrylessLinearPairCombination 1 2 X Y) := by
      obtain ⟨hX, hY, -⟩ := locally_uniform_pair_iff.1 hE
      have target_block_represents_sample := joint_uniform_swap $ carryless_linear_pair_uniform_of_ne one_ne_zero 2 hE
      have eA : carrylessLinearPairCombination 1 6 X Y = carrylessLinearPairCombination 4 1 Y (carrylessLinearPairCombination 1 2 X Y) := funext fun ω ↦ by
        simp [carrylessLinearPairCombination]
        module
      have hAB := eA ▸ carryless_linear_pair_uniform_of_ne (four_ne_zero_of_flat_locus h) 1 target_block_represents_sample
      obtain ⟨hA, hB, -⟩ := locally_uniform_pair_iff.1 hAB
      set lo := fun i ↦ if i < j then c • windowIndicator η l else 0
      have low : ∀ i, IsDigitWeight p (lo i) := fun i ↦ ((isDigitWeight_windowIndicator η l).smul c).isLeftConst_ite_le _
      have hLowerWindowWeights := fun i : ℕ ↦ (isDigitWeight_windowIndicator (p := p) η l).isLeftConst_ite_le $ i < j
      have hScaledPairBaseExpansion : c • pairWindowBaseFiltration D η l j X Y =
          weightedDigitFiltration D (j + 1) lo (carrylessLinearPairCombination 1 6 X Y) ⊞₂ weightedDigitFiltration D (j + 1) lo (carrylessLinearPairCombination 1 2 X Y) := by
        rw [pairWindowBaseFiltration, windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ ↦ isDigitWeight_windowIndicator η l) hX,
          weighted_digits_up_eq_zero_extend j.le_succ (fun _ ↦ isDigitWeight_windowIndicator η l) hY, smul_box_distrib,
          ← (weighted_digits_add_smul_pairing hLowerWindowWeights hLowerWindowWeights c hX).2.1, ← (weighted_digits_add_smul_pairing hLowerWindowWeights hLowerWindowWeights c hY).2.1]
        rw [show (c • fun i ↦ if i < j then windowIndicator η l else 0) = lo by aesop, eA, weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) target_block_represents_sample (four_ne_zero_of_flat_locus h) 1,
          cone_box_comm $ weightedDigitFiltration D (j + 1) lo Y,
          weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) hE one_ne_zero 2]
      have q0 {γ} (hγ : IsDigitWeight p γ) (i : ℕ) := (hγ.mul $ complement_indicator_admissible η l).isLeftConst_ite_le $ i = 0
      have hTopWindowWeightAdmissible {γ} (hγ : IsDigitWeight p γ) (i : ℕ) := (hγ.mul $ isDigitWeight_windowIndicator η l).isLeftConst_ite_le $ i = j
      have e : ∀ γ, successorDigitWeight η l j c γ = lo + ((fun i ↦ if i = 0 then γ * (1 - windowIndicator η l) else 0) +
          fun i ↦ if i = j then γ * windowIndicator η l else 0) := fun _ ↦ add_assoc _ _ _
      have hp := hb.hp.nonneg_memLp_indicator hS
      have hm := hb.hm.nonneg_memLp_indicator hS
      rw [degreeDefect, degreeDefect, e, e, (weighted_pair_add_box_and_pairing D (δ := _ + _) (δ' := _ + _) low low (fun i ↦ (q0 hp i).add $ hTopWindowWeightAdmissible hp i)
          (fun i ↦ (q0 hm i).add $ hTopWindowWeightAdmissible hm i) hAB).1, (weighted_pair_add_box_and_pairing D (q0 hp) (q0 hm) (hTopWindowWeightAdmissible hp) (hTopWindowWeightAdmissible hm) hAB).1,
        weighted_digits_single_weight D j.succ_pos _ hA, weighted_digits_single_weight D j.succ_pos _ hB,
        weighted_digits_single_weight D j.lt_succ_self _ hA, weighted_digits_single_weight D j.lt_succ_self _ hB, hScaledPairBaseExpansion, endpointDigitPlaneConvolution,
        (indicator_mul_window_and_complement S _).1, (indicator_mul_window_and_complement S _).2,
        hb.specialFiberSingleDigitFiltration D (S := S \ truncateAtLevel η l) (hS.diff measurableSet_Ioo) $ uniform_digit_of_lt_length hE j.succ_pos,
        hb.specialFiberSingleDigitFiltration D (S := S ∩ truncateAtLevel η l) (hS.inter measurableSet_Ioo) $ uniform_digit_of_lt_length hE j.lt_succ_self]
      simp [indicator_mul_window_and_complement, digit_carryless_linear_pair_combination]
    have n1 := (hx.lift_plane_equiv_endpoint_model h hG hE _ (three_point_card h).ge $ six_not_mem_projective_test_nodes h).1
    rw [B _ hE, frameTruncationSum, finset_box_fold_split_two] at n1
    have n2 := pair_matrix_equiv_residue_digit_model D (by linarith [h.seven_le_prime]) hE (is_unit_test_slope_matrix h)
      (γ := successorDigitWeight η l j (recoverAtThreePoints p l) $ S.indicator mainLineWeight)
      (γ' := successorDigitWeight η l j (recoverAtThreePoints p l) $ S.indicator otherLineWeight)
      (successor_digit_weight_admissible $ hb.hp.nonneg_memLp_indicator hS)
      $ successor_digit_weight_admissible $ hb.hm.nonneg_memLp_indicator hS
    rw [hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at n2
    simp only [testSlopeMatrix, of_apply, cons_val_zero, cons_val_one,
      zero_digit_of_prime_power_one, zero_digit_eq_residue_of_val] at n2
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ $ is_unit_test_slope_matrix h).1
    simp only [frameTruncationSum, finset_box_fold_split_two, cons_val_zero, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at e
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n1 $ relative_equiv_symm n2
  ·
    let τ : DigitRenamingGroup := asymptoticSlope _ evenIndexEmbedding $ shearTransform p j (a := 0) (b := 2) (c := 1) (d := 2) $ by omega
    have act (a : PrimePowerCoordinateModule p j) : renameDigits τ (evalEvenResidueVector a) = fun ω ↦ evalEvenResidueVector a ω + (a 0 + a 1) * evenResidueInput p j 2 ω := by
      rw [rename_even_eval_eq_eval_aut, shear_transform_apply]
      funext ω
      simp only [evalEvenResidueVector, hom_eval_add, digit_linear_form_smul]
      ring
    have hLiftedSlopeDiffUnit := is_unit_lifted_test_slope_sub (j := j) h
    have hMainBasisCoordinateSum := congrArg (fun v ↦ v 0 + v 1) hg.main_line_eq_first_basis
    have k2 := congrArg (fun v ↦ v 0 + v 1) hg.two
    generalize liftResidueRepresentative j (6 : ZMod p) = mainSlopeLift at hMainBasisCoordinateSum hLiftedSlopeDiffUnit
    generalize liftResidueRepresentative j (2 : ZMod p) = c2 at k2 hLiftedSlopeDiffUnit
    simp at hMainBasisCoordinateSum k2
    have S1 : basisImage g 1 0 + basisImage g 1 1 = 0 := hLiftedSlopeDiffUnit.mul_right_eq_zero.1 $ by grind
    have S0 : basisImage g 0 0 + basisImage g 0 1 = 1 := by grind
    have t2 : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := by simp_all
    refine ⟨τ, by simp_all, by simp_all, t2, ?_⟩
    have K : realPlaceFourierKernel p (projectiveTestNodes p) (fun _ ↦ l.toNNReal • kernelPartitionFiltration W (evenResidueInput p j 2)) (6 : ZMod p) =
        recoverAtThreePoints p l • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      let B := transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 2
      have := projective_conv_box_smul_common p ((projectiveTestNodes p).map $ primePointEmbedding p) (fun _ ↦ (0 : W.M.F))
        (primePointEmbedding p ((6 : ZMod p) : OnePoint (ZMod p))) B.opposite_pairs (fun _ _ ↦ (opposite_compatible_set_is_cone B.opposite_pairs).zero)
        fun _ ↦ l.toNNReal
      rw [projective_conv_zero, box_zero_left, sum_const, card_map, nsmul_eq_mul, (even_basis_block_is_coordinate 1 2).top] at this
      simpa
    have box := hx.lift_plane_convolution_box_indep h hG hE (projectiveTestNodes p) ind (fun _ ↦ l.toNNReal • kernelPartitionFiltration W (evenResidueInput p j 2))
      (fun _ _ ↦ (fixed_over_variable_is_closed_cone _).1.smul _ _ $ partitionFiltration_fixed_by_stabilizer hThirdInputUniform.1) (6 : ZMod p)
    rw [K] at box
    rw [cone_box_comm $ recoverAtThreePoints p l • _, ← box, smul_fiber_eq_fiber_smul]
    exact congrArg (realPlaceFourierKernel p _ · _) (funext (indexed_step_box_invariant_under_shift hx.is_equivariant_replication_family hy.is_equivariant_replication_family hx.le hy.le
      (locally_uniform_pair_iff.2 ⟨hE, hThirdInputUniform, ind⟩) (by simp_all)
      (by simp_all) t2))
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

theorem embedding_preserves_filtration_norm (O : SuccessorFiltrationRealization D η l G) (u : W.M.F) : radialNorm (O.gradedTarget u) = radialNorm u :=
  O.embedding_preserves_filtration_norm u
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem lifted_prime_power_family_equivariant : IsEquivariantReplicationFamily (G.up (j + 1)) :=
  SuccessorBasisFiltrations.lifted_filtration_regular h hG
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
theorem graded_window_pair_norm_sq : radialNorm (gradedWindowPair O (residueBasisVector 0) $ residueBasisVector 1) ^ 2 =
    windowUpperNNReal η l ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η l μ * windowBump η l μ : ℝ) ∂logDigitMeasure p := by
  have w := @isDigitWeight_windowBump p _ η l
  have e := @reduced_standard_basis_ne_zero p _ j
  erw [radial_norm_sq_box, cone_pairing_smul_left,
    ((digit_orthogonal_of_graded_box O h hG (e 0) $ e 1).filtrationEntropyProfile w).1 _ $ e 0,
    radial_norm_smul, mul_pow, graded_standard_pair_norm_sq O h hG, ← cone_pairing_self,
    O.Z.vector_pairing_eq_basis_pairing w w $ e 0, O.slopeMeasure h hG]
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
omit [Fact p.Prime] h hG in
theorem inward_shear_preserves_base_span (i : ℕ) : CoordinateSubspace (shearFreshIntoBase p j i) {0, 1} = CoordinateSubspace 1 {0, 1} := by
  simp [CoordinateSubspace, basisImage, shearFreshIntoBase, shear_transform_apply]
theorem residue_pair_complement_shear_matched (i : ℕ) : IsEventuallyShearMatched G (shearFreshIntoBase p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (residuePairSumComplement W j (2 * i + 2) (2 * i + 3)) := by
  rw [← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one]
  exact (eventually_matched_negate_coord_block h hG _ _).box h hG $ eventually_matched_negate_coord_block h hG _ _
variable {O} {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η l)
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j)
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η l) u = Φ

theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η l ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O u Φ := open Finset DigitBlock in by
  have P {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
      successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator mainLineWeight) i μ - thetaSeries η l =
          successorDigitWeight η l j (windowUpperNNReal η l) (windowBump η l) i μ ∧
        successorDigitWeight η l j (recoverAtThreePoints p l) (S.indicator otherLineWeight) i μ - thetaSeries η l =
          successorDigitWeight η l j (windowUpperNNReal η l) 0 i μ := by
    obtain ⟨hm, hp⟩ := hb.val μ hμ
    simp [successorDigitWeight]
    by_cases hw : μ ∈ truncateAtLevel η l
    · have hm0 := tsub_eq_zero_of_le hm
      split_ifs <;> simp_all [windowIndicator, hA hw, recover_at_three_points_eq_upper_add h] <;> omega
    · have hSaturateInfSpec : windowBump η l μ = 0 := by simpa [hw] using (h.bump_le_and_pos_iff_mem μ).2
      have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ thetaSeries η l → S.indicator γ μ - thetaSeries η l = 0 := fun γ hγ ↦
        tsub_eq_zero_of_le $ (Set.indicator_le_self' (fun _ _ ↦ bot_le) μ).trans hγ
      split_ifs <;> simp [windowIndicator, hw, ind _ hm, hSaturateInfSpec, ind _ $ by rw [← tsub_eq_zero_iff_le, hp, hSaturateInfSpec]]
  have a := hb.hp.nonneg_memLp_indicator hS
  have a' := hb.hm.nonneg_memLp_indicator hS
  have E i : radialNorm (gradedWindowPair O (residueBasisVector 0) $ residueBasisVector 1) ^ 2 ≤ conePairing (O.gradedTarget $ boxReplicatedPairComplement j (thetaSeries η l) u i) (gradedWindowPair O (residueBasisVector 0) $ residueBasisVector 1) := by
    let g := shearFreshIntoBase p j i
    have M k := mem_shear_closure_of_eventually_matched $ eventually_matched_negate_coord_block h hG g k
    have c k m : conePairing (O.gradedTarget $ (transformedCoordinateBlock evenIndexEmbedding g k).negateInput W) (O.G' $ basisImage g m) =
        if k = m then -(j * windowLogWidth η) else 0 := by
      refine (O.embedding_pairing_on_matched_closure h hG (M k)
        $ mem_shear_closure_of_eventually_matched $ SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g m).trans ?_
      rcases hG.up_filtration_properties h j.le_succ with ⟨⟨a, -⟩, -, -, -, f, -⟩
      split_ifs with e
      · subst m
        have b := SuccessorBasisFiltrations.even_basis_eval_uniform g k
        have q := even_basis_block_is_coordinate g k
        have t := partition_compatible_of_disjoint $ (a.idempotent_fixes_image b).on q.ge
        rw [MetricCone.FlatLocus, q.top, cone_pairing_comm, f _ b, cone_pairing_comm] at t
        linarith
      · exact pairing_block_away_eq_zero (replication_bound _).2 (finitely_supported_top _).2 $
          a.equivariant_other_coord_outside_block g e
    have w := @isDigitWeight_windowBump p _ η l
    have e := @reduced_standard_basis_ne_zero p _ j
    have d := @(digit_orthogonal_of_graded_box O h hG (e 0) $ e 1).filtrationEntropyProfile
    erw [graded_window_pair_norm_sq O h hG, ← O.slopeMeasure h hG, gradedWindowPair,
      O.embedding_box_on_matched_closure h hG
        (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).stepBoxUnion_mem_sublattice
        ((residue_pair_complement_shear_matched h hG i).smul h hG _).stepBoxUnion_mem_sublattice,
      O.embedding_preserves_nnreal_smul, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one,
      O.embedding_box_on_matched_closure h hG (M 0) $ M 1, hu.gradedTarget, cone_pairing_comm]
    grw [← pairing_sum_le_pairing_box, ← OrthogonalFiltrationGeometry.pairing_box_translate_expand,
      ← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box,
      cone_pairing_smul_right $ thetaSeries η l, cone_pairing_comm _ $ _ ⊞₂ _,
      ← OrthogonalFiltrationGeometry.pairing_box_translate_expand]
    simp only [cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, graded_standard_pair_norm_sq O h hG,
      ← @reduce_residue_basis_vector p _ j,
      (d a).1 _ $ e 0, (d a').1 _ $ e 1,
      cone_pairing_comm $ O.Z.F (windowBump η l) _, (d w).1 _ $ e 0,
      O.Z.vector_pairing_eq_basis_pairing a w $ e 0]
    grw [← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box]
    have hm := O.Z.measure_compl_digit_interval
    have E := integral_congr_ae $ Eventually.mono (mem_ae_iff.2 hm) fun _ ↦ hb.main_weight_mul_bump_eq h hA
    rw [integral_add (by simpa using (w.mul w).integrable_of_moment_or_weight hm)
      $ (w.integrable_of_moment_or_weight hm).const_mul _, integral_const_mul] at E
    simp (disch := omega) [← (@shear_fresh_into_base_images p j i).2.2, g, (O.totalValuation h hG w g _ 0).2, c,
      O.Z.pairing_F_F_eq_zero_of_independent a' w $ basis_coordinates_independent g one_ne_zero,
      ↓E, recover_at_three_points_eq_upper_add h]
    linarith
  have M i : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η l)) (boxReplicatedPairComplement j (thetaSeries η l) u i) := by
    refine eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i) ?_
    convert! (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).box h hG
      $ (residue_pair_complement_shear_matched h hG i).smul h hG $ thetaSeries η l
    simp [constant_coordinate_weights_pair zero_ne_one, recover_at_three_points_eq_upper_add h]
    abel
  rcases isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime])
    (successor_digit_weight_admissible a) (successor_digit_weight_admissible a') (thetaSeries η l)
    hu.fix hu.tendsto_of_approximation (ξ := windowPairModel D η l j) $ by
      symm
      congr 1 <;> refine weighted_digits_eq_of_eq_on_interval D
        (fun i ↦ (successor_digit_weight_admissible ?_ i).subtractProfiles measurable_const)
        (successor_digit_weight_admissible ?_) (fun _ hi _ t ↦ ?_) (even_residue_coordinate_digit_relation _).unitIntervalMeasure
      exacts [a, isDigitWeight_windowBump .., (P hi t).1,
        a', .const 0, (P hi t).2]
  with ⟨C, hc⟩
  choose r _ hr hx using hc
  let ξ := gradedWindowPair O (residueBasisVector 0) $ residueBasisVector 1
  let v := boxReplicatedPairComplement j (thetaSeries η l) u
  let b m := localSubspaceOrderHom fun i ↦ v $ m+i
  let δ (N : ℕ) := √(C / (N+1))
  have T : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  have A m := IsEventuallyShearMatched.local_subspace_mem_closed h hG fun i ↦ M $ m+i
  have bound m N : dist (O.gradedTarget $ b m N) ξ ≤ δ N ∧ r m N ≤ δ N := by
    have L := pairing_lower_bound_barycenter (fun i ↦ E $ m+i) N
    erw [← embedding_preserves_matched_averages h hG O.T fun i ↦ (M $ m+i).stepBoxUnion_mem_sublattice] at L
    have H := hr m N
    rw [window_pair_model_norm_sq h, ← graded_window_pair_norm_sq O h hG] at H
    have e := dist_sq_eq_norm_sq_sub_pairing (O.gradedTarget $ b m N) ξ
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
      simpa only [b, v, iso, dist_self] using (tg 0).dist $ tg m
    refine tendsto_nhds_unique ((tm.const_smul g).congr fun N ↦ ?_) tm
    refine (isometry_map_weighted_barycenter _ _ _ (by bound) (by simp
                                                                  field_simp) $ isometry_smul _ g).trans ?_
    congr 1
    funext i
    exact complement_box_fixed_off_pair_union hu.fix _ (m+i) _ I hg $ disjoint_union_left.2 ⟨hd, hm _ $ by omega⟩
  have td := tendsto_iff_dist_tendsto_zero.1 t
  refine ⟨Φ, mem_closure_of_tendsto t $ .of_forall $ A 0,
    tendsto_nhds_unique ((O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _).comp t) $ tg 0,
    F, le_antisymm ?_ (ray_dist_nonneg ..), fun hF ↦ ?_⟩
  · refine ge_of_tendsto' (by simpa using td.add $ T.add T) fun N ↦ (hx 0 N Φ F).trans ?_
    grw [dist_comm, add_assoc, (bound 0 N).2]
  let P := restrictToDigitInterval W (thetaSeries η l) u
  have pc i := (fixed_over_variable_is_closed_cone $ evenResiduePair p j 0 1).elim fun K C ↦ proj_closed_cone_properties K C $ v i
  have eq i := threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix $ thetaSeries η l
  simp [inward_shear_complement_eq_residue_sum, projFixedOverVariable] at eq
  simp [v, boxReplicatedPairComplement, ← eq] at pc
  have L := pairing_lower_bound_of_tendsto t fun N ↦ pairing_lower_bound_barycenter (fun i ↦ (pc $ 0+i).2.1.ge) N
  let R := thetaSeries η l * radialNorm (kernelPartitionFiltration W $ evenResiduePair p j 0 1) + radialNorm u
  have nb i : radialNorm (v i) ≤ R := by
    unfold v boxReplicatedPairComplement R
    rw [← inward_shear_complement_eq_residue_sum, ← (inward_shear_block_is_base_residue_pair i).top,
      (opposite_box_norm_pairing_dist $ block_complement_box_top_zero _).1, ← radial_norm_smul, ← dist_left_box_eq_radial_norm u $ _ • _]
    exact dist_triangle_left _ _ u
  have H : radialNorm Φ ^ 2 ≤ conePairing P Φ := by
    refine le_of_tendsto_of_tendsto' ((t.dist tendsto_const_nhds).pow 2)
      (by simpa using (td.const_mul R).const_add _) fun N ↦ ?_
    erw [← (weighted_barycenter_pairing_bounds _ _ _ (by bound) (by simp
                                                                    field_simp)).2]
    grw [← mul_sum, sum_le_card_nsmul _ _ (conePairing P Φ + R * dist _ Φ) ?_]
    · simp
      field_simp
      rfl
    intro i _
    grw [← (pc $ 0+i).2.2.1 Φ hF, ← nb $ 0+i]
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
    (flat_locus_of_nonzero_digit_coordinate hγ hy' hi) $ flat_locus_of_nonzero_digit_coordinate hγ hy hi, cone_box_comm y' y]
/-- A coordinate separating two independent digit vectors lets the two digit orthogonal parts be convolved together before the digit parts. -/
theorem box_exchange_of_separating_coordinate (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) (hy' : B.IsDigitOrthogonal y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := open FlatLocus in by
  have hn : d' ≠ 0 := by simpa using ind.ne_zero 1
  have a := coordinate_functional_admissible (p := p) i
  have o := B.opposite_pairs hγ a hd
  have f := flat_locus_of_nonzero_digit_coordinate hγ hy hd
  have f' := flat_locus_of_nonzero_digit_coordinate hγ hy' hd
  have q : MetricCone.FlatLocus (B.F γ d) (B.H γ $ Finsupp.lapply i) (B.F γ d') := by
    rw [MetricCone.FlatLocus, cone_pairing_comm, B.pairing_F_F_eq_zero_of_independent hγ hγ ind,
      B.pairing_F_H_eq_zero_of_annihilates hγ hγ a hn hd', add_zero]
  have e := box_assoc_on_compatible_points o (box o f' q) f
  have e' := box_assoc_on_compatible_points o (box o f' f) q
  grind only [cone_box_comm, digit_orthogonal_box_assoc]
end DigitFiltrationModel
theorem compl_coord_partition_rename_disjoint {γ : DigitRenamingGroup} {I J : Finset RichIndex} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : DigitSampleSpace}
    (h : complCoordPartition J a b) : complCoordPartition J (γ.1 a) (γ.1 b) := by
  rw [← PartitionSupport.complCoord_move_disjoint hγ hd.symm]
  simpa only [HasSpliceSupportBounds.partition_move_iff, Equiv.symm_apply_apply] using h
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {u Φ : W.M.F}
theorem ConfigurationConvergence.replication_bound (hΦ : ConfigurationConvergence O u Φ) : IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨_, _, R⟩ := exists_finite_digit_comparison_frame W j 2
  have adm := @successor_digit_weight_admissible p _ η l j $ windowUpperNNReal η l
  have a := adm $ isDigitWeight_windowBump η l
  have b := adm $ .const 0
  have reg := @weighted_digit_filtration_regular p _ W D _ $ j + 1
  have x := reg a
  have y := reg b
  have d := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  simpa using IsReductionCompatible.replication_bound R.opposite_pairs
    (R.opposite_pairs.is_split_along_box (R.weighted_even_digit_opposite_compatible D a two_pos)
      $ R.weighted_even_digit_opposite_compatible D b one_lt_two) ((R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
      $ d.fixed_off_of_depends_on $ product_filtration_fixed_by_pair x.eqv y.eqv d.unitIntervalMeasure).trans hΦ.tendsto_of_approximation)
    (product_filtration_nonnegative x y d.unitIntervalMeasure) R.inv 0
include h hG
theorem act_on_graded_lifted_vector (g : PrimePowerFinitaryAut p j) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    O.T.b.actOnFiltration2 g (O.G' a) = O.G' (g.1 a) := by
  simp only [O.T.ultralimit_embedding_equivariant, even_basis_action_apply, (lifted_prime_power_family_equivariant h hG).eqv.equivariance_eval_even_vector g ha]
theorem ConfigurationConvergence.move (hΦ : ConfigurationConvergence O u Φ) (g : PrimePowerFinitaryAut p j) : asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} (windowUpperNNReal η l) ∧
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • Φ) = gradedWindowPair O (basisImage g 0) (basisImage g 1) ∧ (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
  refine ⟨by simpa using coordinateMatchedClosure.move h hG hΦ.mem_coordinate_matched_closure g, ?_,
    by simpa only [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock, inv_smul_smul] using hΦ.on⟩
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant,
    ← SuccessorFiltrationRealization.gradedTarget, hΦ.gradedTarget]
  simp [gradedWindowPair, ← act_on_graded_lifted_vector h hG g $ reduced_standard_basis_ne_zero _,
  ← O.realization_step_equivariant h hG (isDigitWeight_windowBump η l) g $ reduced_standard_basis_ne_zero 0,
  SubspaceSystemAction.actOnFiltration2, map_filtration_convolution, map_filtration_smul]
theorem lifted_basis_mem_shear_closure (O : SuccessorFiltrationRealization D η l G) (g : PrimePowerFinitaryAut p j) (a : ℕ) :
    G.up (j + 1) (evalEvenResidueVector (basisImage g a)) ∈ shearMatchedClosure G g :=
  mem_shear_closure_of_eventually_matched (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g a)
/-- The graded target of the convolution of four lifted coordinate filtrations is the grouped convolution of their graded basis terms. -/
theorem graded_target_box_of_two_basis_pairs (g : PrimePowerFinitaryAut p j) (a b c d : ℕ) :
    (O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b)) ⊞₂ (O.G' (basisImage g c) ⊞₂ O.G' (basisImage g d)) =
    O.gradedTarget ((G.up (j + 1) (evalEvenResidueVector (basisImage g a)) ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g b))) ⊞₂
      (G.up (j + 1) (evalEvenResidueVector (basisImage g c)) ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g d)))) := by
  have k := (shear_matched_closure_is_closed_cone h hG g).1
  simp (disch := solve_by_elim [lifted_basis_mem_shear_closure h hG O g, k.box]) only
    [O.embedding_box_on_matched_closure h hG]

theorem ConfigurationConvergence.idempotent_fixes_image (hΦ : ConfigurationConvergence O u Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨J, r⟩ := γ.2
  obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j $ J ∪ evenCoordinatePairSupport p j 0 1
  obtain ⟨hJ, h₀⟩ := Finset.disjoint_union_right.1 $ hm m le_rfl
  let σ := baseFreshPairSwap p j m
  let τ := shearFreshIntoBase p j m
  obtain ⟨sa, sb, c, d, f⟩ := @pair_swap_basis_images p j m
  obtain ⟨A, B, fix⟩ := @shear_fresh_into_base_images p j m
  have img {a b} (e : basisImage σ a = residueBasisVector b) :
      basisImage (τ * σ) a = basisImage τ b := congrArg τ.1 e
  have rel := @even_residue_pair_digit_relation p _ j (2 * m + 2) (2 * m + 3) $ by omega
  have s := transformed_even_pair_block_is σ zero_ne_one
  rw [sa, sb] at s
  have hx := (DigitBlock.partition_iff_of_coordPartition (s.symm.trans rel.is) (off_block_setoid_eq_of_pair_images (by omega) c d f) _).1
    (hΦ.move h hG _).2.2
  have t := transformed_even_pair_block_is (τ * σ) zero_ne_one
  simp only [(img sa).trans A, (img sb).trans B, hom_eval_add] at t
  have off := off_block_setoid_eq_of_pair_images (by omega) ((img c).trans $ fix 0 (by omega) $ by omega)
    ((img d).trans $ fix 1 (by omega) $ by omega) fun l a b c d ↦ (img $ f l a b c d).trans $ fix l c d
  have hy := smul_eq_self_of_block_fiber_preserving (hΦ.move h hG _).2.2
    (fun ω ↦ t ▸ by
      simpa only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
        using! (congrFun (congrArg₂ (· + ·) hγ $ Renaming.rename_eq_of_disjoint_support r hJ.symm rel.dependsOn_of_digit_relation) $ γ.1 ω).symm)
    fun a b e ↦ off ▸ compl_coord_partition_rename_disjoint r hJ (off ▸ e)
  have fl : asymptoticSlope _ evenIndexEmbedding (τ * σ) • Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding σ • Φ = Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding σ • Φ :=
    open coordinateMatchedClosure Finset Submodule in by
      let r := 2 * m + 2
      let s := 2 * m + 3
      obtain ⟨a, b, fixed⟩ := @shear_base_into_fresh_images p j m
      have c := fixed r (by omega) $ by omega
      have d := fixed s (by omega) $ by omega
      have f0 := (img sa).trans A
      have f1 := (img sb).trans B
      obtain ⟨ha, ea, -⟩ := hΦ.move h hG $ τ * σ
      obtain ⟨hc, ec, -⟩ := hΦ.move h hG σ
      have x := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (f0.trans a.symm) $ f1.trans b.symm) ha
      have y := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (sa.trans c.symm) $ sb.trans d.symm) hc
      have z := finiteCoordinateSubmodule h hG (g' := 1) (coordinate_pair_span_eq_of_images_eq sa sb) hc
      have hd : Disjoint ({0, 1} : Finset ℕ) {r, s} := by aesop
      let S : Finset ℕ := {0, 1} ∪ {r, s}
      have span : CoordinateSubspace 1 S = CoordinateSubspace (shearBaseIntoFresh p j m) S := by
        apply eq_of_forall_ge_iff
        intro P
        simp only [CoordinateSubspace, span_le, Set.subset_def, Set.forall_mem_image,
          S, Finset.mem_coe, forall_mem_union, forall_mem_insert, mem_singleton, forall_eq, a, b, c, d]
        exact and_congr_left fun ⟨c, d⟩ ↦ and_congr (P.add_mem_iff_left c).symm (P.add_mem_iff_left d).symm
      have mem := hΦ.mem_coordinate_matched_closure
      apply O.embedding_inj_on_matched_closure h hG (mem_closure_of_shear_matched $ box h hG hd x y)
        $ mem_closure_of_shear_matched $ finiteCoordinateSubmodule h hG span $ box h hG hd mem z
      simp (disch := exact mem_closure_of_shear_matched $ by assumption) only
        [O.embedding_box_on_matched_closure h hG, ea, ec, hΦ.gradedTarget, f0, f1]
      rw [sa, sb]
      let g := shearBaseIntoFresh p j m
      have ind (g : PrimePowerFinitaryAut p j) := basis_coordinates_independent g (show 0 ≠ r by omega)
      have li0 := ind 1
      simp [basisImage] at li0
      have li := ind g
      have nz := b ▸ reduced_basis_image_ne_zero g 1
      rw [a, c] at li
      have orth {a b} ha hb :=
        O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _ $ digit_orthogonal_of_graded_box O h hG (a := a) (b := b) ha hb
      have n := @reduced_standard_basis_ne_zero p _ j
      have k := orth (n r) $ n s
      have grad := graded_target_box_of_two_basis_pairs h hG (O := O)
      have e1 := grad g 0 1 r s
      simp (disch := omega) only [g, a, b, fixed, evalEvenResidueVector, hom_eval_add] at e1
      have le := (hG.up_filtration_properties h j.le_succ).2.1
      have u := lifted_prime_power_family_equivariant h hG
      have e := product_filtration_mono u u u.eqv u.eqv le le _ _
        ((even_residue_pair_digit_relation zero_ne_one).commonRefinement
          (even_residue_pair_digit_relation (show r ≠ s by omega))
          $ even_coordinate_pair_support_disjoint $ by omega).unitIntervalMeasure
      have hq1 := @isDigitWeight_windowBump p _ η l
      simp [gradedWindowPair]
      rw [box_exchange_of_separating_coordinate hq1 (orth (by simpa using li.ne_zero 0) nz) k li (i := 0),
        box_exchange_of_separating_coordinate hq1 (orth (n 0) $ n 1) k li0 (i := 0),
        reduce_residue_vector_add, O.Z.vector_basis_shear_box hq1 li0, ← smul_box_distrib, ← smul_box_distrib, e1.trans $ (congrArg O.gradedTarget e).trans (grad 1 0 1 r s).symm] <;>
        first | rfl | simp [reduce_residue_vector_add, reduce_residue_basis_vector]
  have e := congrArg (γ • ·) fl
  rw [smul_box_eq, smul_box_eq, hy, standard_block_on_iff_supported.1 hx γ J r hJ] at e
  have away := hΦ.on.complCoordPartition h₀
  apply dist_eq_zero.1
  rw [← (box_dist_assoc_of_away (hΦ.replication_bound.g _) hx
    (standard_block_outside_iff.2 $ away.g r hJ) $ standard_block_outside_iff.2 away).1,
    cone_box_comm _ $ γ • Φ, cone_box_comm _ Φ, ← e, fl, dist_self]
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
private theorem proj_fixed_left : IsFixedOverVariable (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ) :=
  (proj_closed_cone_properties (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2 Φ).1
include h hG
/-- A converged configuration convolved with the third lifted input equals its swapped configuration convolved with the second lifted input. -/
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second (hΦ : ConfigurationConvergence O u Φ) : Φ ⊞₂ windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 2) =
    asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) := by
  have ub := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have R i := ub.smul (windowUpperNNReal η l) _ $ U i
  have mv := hΦ.move h hG $ coordinateSwapAutomorphism p j 1 2
  have M := coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure
  have s0 : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have s1 : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  have sU := coordinateMatchedClosure.mem_closure_of_shear_matched $ coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) (a' := 0) (b' := 2) s0 s1) mv.1
  have F i := (lifted_prime_power_family_equivariant h hG).eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 1 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 1 2) b) :=
    (box_dist_assoc_of_indep ((even_residue_coordinate_digit_relation 0).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation $ by norm_num) $ by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff])
      ((lifted_prime_power_family_equivariant h hG).replication_bound _ (even_residue_coordinate_digit_relation 0).unitIntervalMeasure) (F 0) ha hb).2
  have k a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    $ O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero a
  have e a b := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    $ digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero a) $ reduced_standard_basis_ne_zero b
  apply O.embedding_inj_on_matched_closure h hG (ub.box _ M _ $ R 2) $ ub.box _ sU _ $ R 1
  rw [O.embedding_box_on_matched_closure h hG M $ R 2, O.embedding_box_on_matched_closure h hG sU $ R 1,
    O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul, hΦ.gradedTarget, mv.2.1, s0, s1, gradedWindowPair, gradedWindowPair, digit_orthogonal_box_assoc (isDigitWeight_windowBump η l) (e 0 1) (k 2) $ reduced_standard_basis_ne_zero 0,
    digit_orthogonal_box_assoc (isDigitWeight_windowBump η l) (e 0 2) (k 1) $ reduced_standard_basis_ne_zero 0, ← smul_box_distrib, ← smul_box_distrib]
  simp [SuccessorFiltrationRealization.G', SuccessorFiltrationRealization.gradedTarget]
  rw [← (embedding_preserves_matched_geometry h hG O.T (U 0) $ U 1).2.1, ← (embedding_preserves_matched_geometry h hG O.T (ub.box _ (U 0) _ $ U 1) $ U 2).2.1,
    ← (embedding_preserves_matched_geometry h hG O.T (U 0) $ U 2).2.1, ← (embedding_preserves_matched_geometry h hG O.T (ub.box _ (U 0) _ $ U 2) $ U 1).2.1,
    ← c ((F 1).mono $ determined_by_pair_left _ _) $ (F 2).mono $ determined_by_pair_right _ _, cone_box_comm $ G.up _ $ evenResidueInput p j 1,
    c ((F 2).mono $ determined_by_pair_right _ _) $ (F 1).mono $ determined_by_pair_left _ _]
theorem ConfigurationConvergence.split (hΦ : ConfigurationConvergence O u Φ) : Φ = windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := open Prod in by
  set g := asymptoticSlope _ evenIndexEmbedding $ coordinateSwapAutomorphism p j 1 2
  have n := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) $ windowUpperNNReal η l
  have A i := n.replication_bound _ (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have B i := n.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have e4 : renameDigits g (evenResidueInput p j 0) = evenResidueInput p j 0 := by rw [rename_even_eval_eq_eval_aut]
                                                                                   exact congrArg evalEvenResidueVector $ coordinate_swap_apply_basis 1 2 0
  have e5 : renameDigits g (evenResidueInput p j 1) = evenResidueInput p j 2 := by rw [rename_even_eval_eq_eval_aut]
                                                                                   exact congrArg evalEvenResidueVector $ coordinate_swap_apply_basis 1 2 1
  have hComplementSupported : IsFixedOverVariable (evenResiduePair p j 0 2) (g • Φ) := by
    have := (hΦ.idempotent_fixes_image h hG).smul g
    rwa [show renameDigits g (evenResiduePair p j 0 1) = commonRefinement (renameDigits g $ evenResidueInput p j 0) (renameDigits g $ evenResidueInput p j 1) from rfl, e4, e5]
      at this
  have hLimitFixedOverSwappedPair : IsFixedOverVariable (evenResiduePair p j 1 0) Φ :=
    (hΦ.idempotent_fixes_image h hG).mono fun _ _ e ↦ Prod.ext (congrArg snd e) $ congrArg fst e
  calc Φ = projFixedOverVariable (evenResiduePair p j 1 0) (windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 2) ⊞₂ Φ) := by
        rw [proj_box_eq_proj_right_of_indep ((even_residue_coordinate_digit_relation 2).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation one_ne_zero) $ by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff])
          (fun _ _ e ↦ e)
          (A 2) (B 2) hLimitFixedOverSwappedPair, projFixedOverVariable, proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) hLimitFixedOverSwappedPair]
    _ = projFixedOverVariable (evenResiduePair p j 1 0) (windowUpperNNReal η l • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ g • Φ) := by
        rw [cone_box_comm, hΦ.box_lifted_third_eq_swap_box_second h hG, cone_box_comm]
    _ = _ := by
        rw [proj_joint_box_of_indep ((even_residue_coordinate_digit_relation 1).indep_generated_of_disjoint_supports (even_residue_pair_digit_relation $ by norm_num) $ by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff])
          (determined_by_pair_left _ _) (A 1) (B 1) hComplementSupported, ← e4, ← smul_proj_over_variable, e4,
          proj_fixed_left g e4]
theorem ConfigurationConvergence.lift (hΦ : ConfigurationConvergence O u Φ) {a a' : ℝ → ℝ≥0} (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l) a a' u) :
    O.Lift (windowUpperNNReal η l) (windowBump η l) (extendOnVariableOrbit (evenResidueInput p j 0) $ projFixedOverVariable (evenResidueInput p j 0) Φ) := open Prod IsDigitWeight in by
  have sp := hΦ.split h hG
  set y := projFixedOverVariable (evenResidueInput p j 0) Φ
  have hq1 := isDigitWeight_windowBump (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 (even_residue_pair_digit_relation (p := p) (j := j) zero_ne_one).unitIntervalMeasure
  have hLeftFiltrationGenerated : IsFixedOverVariable (evenResidueInput p j 0) y := proj_fixed_left
  obtain ⟨eqv, hOrbitExtensionAtBase⟩ := orbit_extension_equivariant_of_uniform u₀ hLeftFiltrationGenerated
  set q := extendOnVariableOrbit (evenResidueInput p j 0) y
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) $ windowUpperNNReal η l
  have a1 := hScaledLiftEquivariant.replication_bound _ u₁
  have b1 := hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁
  have hResultingRelation := (lifted_prime_power_family_equivariant h hG).eqv
  have cf {Γ : Type} (Z : DigitSampleSpace → Γ) := (fixed_over_variable_is_closed_cone (X := W.M.F) Z).1
  have ny : IsNonpositiveOnFixedPoints y := by
    rw [nonpositive_on_fixed_iff_proj_eq_zero, ← (invariant_part_box_of_indep ind.symm a1 b1 hLeftFiltrationGenerated).1, ← sp, ← nonpositive_on_fixed_iff_proj_eq_zero]
    exact hΦ.replication_bound
  have is_equivariant_replication_family : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL ↦ by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, hOrbitExtensionAtBase]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have hSpecialFiberCompatible a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η l) _
    $ O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero a
  have hLiftPairingFormula : ∀ L, IsLocallyUniform L → conePairing (q L) (G.up (j + 1) L) = windowUpperNNReal η l * (j * windowLogWidth η) := fun L hL ↦ by
    obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, ← hResultingRelation g _ u₀, pairing_smul_eq, hOrbitExtensionAtBase,
      ← indep_box_pairing_eq_right ind.symm a1 b1 hLeftFiltrationGenerated $ hResultingRelation.idempotent_fixes_image u₀, ← sp,
      ← (embedding_preserves_matched_geometry h hG O.T (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) $ U 0).2.2]
    have k := O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero 0
    change conePairing (O.gradedTarget Φ) (O.G' $ residueBasisVector 0) = _
    rw [hΦ.gradedTarget, gradedWindowPair, cone_pairing_comm, MetricCone.FlatLocus.pairing_sum_le_pairing_box (O.Z.opposite_pairs hq1 (coordinate_functional_admissible 0) (d := reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) $ by simp [reduce_residue_basis_vector]) (flat_locus_of_nonzero_digit_coordinate hq1 (O.Z.is_fiber_cone_digit_orthogonal.cone.smul _ _
        $ digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) $ reduced_standard_basis_ne_zero 1) $ by simp [reduce_residue_basis_vector])
        $ flat_locus_of_nonzero_digit_coordinate hq1 k $ by simp [reduce_residue_basis_vector], (k.filtrationEntropyProfile hq1).1 _ $ reduced_standard_basis_ne_zero 0, cone_pairing_smul_right,
      cone_box_comm,
      pairing_left_box, embedding_preserves_filtration_norm, lifted_digit_norm_sq h hG u₀,
      show conePairing (O.G' $ residueBasisVector 0) (O.G' $ residueBasisVector 1) = _ from (embedding_preserves_matched_geometry h hG O.T (U 0) $ U 1).2.2]
    simp [show conePairing (G.up (j + 1) $ evenResidueInput p j 0) (G.up (j + 1) $ evenResidueInput p j 1) = 0 from
      lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun E ↦ windowUpperNNReal η l • kernelPartitionFiltration W E := by
    obtain ⟨τ, t0, t1, t2, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i₂⟩ := locally_uniform_pair_iff.1 $ base_pair_with_third_uniform (p := p) (j := j)
    have pl := IsFixedOverVariable.fixed_over_finite_digits_of_local (Z := commonRefinement (evenResiduePair p j 0 1) $ evenResidueInput p j 2) ((cf _).box _
        (((cf _).smul (recoverAtThreePoints p l) _ $ partitionFiltration_fixed_by_stabilizer secondTableWidth.1).mono $ determined_by_pair_right _ _) _ $ hu.fix.mono $ determined_by_pair_left _ _)
      base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ pl $ thetaSeries η l
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i₂.symm hu.fix $ recover_at_three_points_eq_upper_add h ▸ le_add_self, recover_at_three_points_eq_upper_add h,
      add_tsub_cancel_right, hΦ.cut $ hΦ.idempotent_fixes_image h hG, sp, ← hOrbitExtensionAtBase, smul_box_eq, smul_box_eq, smul_comm, smul_comm τ,
      smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u₀,
      hResultingRelation τ _ u₁, t0, t1, t2, cone_box_comm, cone_box_comm $ _ • kernelPartitionFiltration W _] at e
    have u3 : IsLocallyUniform (commonRefinement (commonRefinement (evenResidueInput p j 1) fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) $ evenResidueInput p j 2) :=
      uniform_comp_bijective base_pair_with_third_uniform (f := fun x ↦ ((x.1.2, x.1.1 + x.2), x.2))
        $ Function.bijective_iff_has_inverse.2
        ⟨fun x ↦ ((x.1.2 - x.2, x.1.1), x.2), fun _ ↦ by simp, fun _ ↦ by simp⟩
    have hSecondBaseInputUniform := (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 u3).1).2.1
    obtain ⟨-, hRotatedPairUniform, i₁⟩ := locally_uniform_pair_iff.1 $ joint_uniform_rotate_triple $ base_pair_with_third_uniform (p := p) (j := j)
    have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 0 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 0 2) b) :=
      box_dist_assoc_of_indep i₁ a1 b1 ha hb
    have f2 := ((cf _).smul (windowUpperNNReal η l) _ $ partitionFiltration_fixed_by_stabilizer secondTableWidth.1).mono $ determined_by_pair_right (evenResidueInput p j 0) _
    have f0 := (eqv.idempotent_fixes_image u₀).mono $ determined_by_pair_left _ $ evenResidueInput p j 2
    have f1 := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono $ determined_by_of_comp (evenResiduePair p j 0 2) fun x ↦ x.1 + x.2
    have base : (q fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ⊞₂ windowUpperNNReal η l • kernelPartitionFiltration W (evenResidueInput p j 2) =
        q (evenResidueInput p j 0) ⊞₂ windowUpperNNReal η l • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f1 _ f2) $ (cf _).box _ f0 _ f2).1, (c f1 f2).2,
        (c f0 f2).2,
        ← e, dist_eq_zero, cone_box_comm _ $ q _, cone_box_comm _ $ q _]
      exact (box_shift_eq_with_independent_padding hScaledLiftEquivariant.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul $ windowUpperNNReal η l) u3 (is_equivariant_replication_family.replication_bound _ hSecondBaseInputUniform)
        $ eqv.idempotent_fixes_image hSecondBaseInputUniform).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_renaming_of_fiber_card_eq hRotatedPairUniform hE
    obtain rfl : renameDigits g (evenResidueInput p j 0) = E := funext fun ω ↦ congrArg fst $ congrFun hg ω
    obtain rfl : renameDigits g (evenResidueInput p j 2) = E' := funext fun ω ↦ congrArg snd $ congrFun hg ω
    have := congrArg (g • ·) base
    simp [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u₀, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨hq1, is_equivariant_replication_family, le, hLiftPairingFormula, ?_, fun L hL ↦ ?_⟩
  · have e : O.gradedTarget Φ = windowUpperNNReal η l • O.G' (residueBasisVector 1) ⊞₂ O.gradedTarget y := by
      rw [← O.T.embedding_preserves_nnreal_smul, sp]
      exact O.embedding_box_on_matched_closure h hG ((shear_matched_closure_is_closed_cone h hG 1).1.smul _ _ $ U 1)
        $ hOrbitExtensionAtBase ▸ mem_shear_closure_of_eventually_matched (eventually_matched_single_of_pairing h hG 1 0 eqv le hLiftPairingFormula)
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off {x : W.M.F} (hx : IsFixedOverVariable (evenResidueInput p j 0) x) : (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W x := by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 $ ((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hx).complCoordPartition $ by simp [even_residue_coord_eq_iff]
    have par {x} hx := (compatible_of_opposite_pair_member (x := x) opposite_pairs hx).flat_locus_smul_directions $ windowUpperNNReal η l
    rw [hΦ.gradedTarget, gradedWindowPair, smul_box_distrib, ← digit_orthogonal_box_assoc hq1 (hSpecialFiberCompatible 0) (hSpecialFiberCompatible 1) $ reduced_standard_basis_ne_zero 0, cone_box_comm _ $ O.gradedTarget y] at e
    rw [hOrbitExtensionAtBase, ← reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← MetricCone.FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs $ windowUpperNNReal η l)
      (par (pairwise_split _ $ off hLeftFiltrationGenerated).1) $ par $ (opposite_compatible_set_is_cone opposite_pairs).box _
        ((opposite_compatible_set_is_cone opposite_pairs).smul _ _ (pairwise_split _ $ off $ hResultingRelation.idempotent_fixes_image u₀).1) _
        (O.weighted_line_compatible_with_erase h hG hq1 1 1 (reduced_standard_basis_ne_zero 0)).1, dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_renaming_of_fiber_card_eq u₀ hL
    have p₁ := weighted_digit_filtration_regular (D := D) (j := j + 1)
      $ successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η l) hq1
    have p₂ := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := windowUpperNNReal η l) $ const (p := p) 0
    rw [← eqv g _ u₀, ← truncation_sum_equivariant _ g _ u₀, degreeDefect, ← p₁.eqv g _ u₀, hOrbitExtensionAtBase]
    refine ray_equiv_rename_digits g $ le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t ↦ ?_) hΦ.tendsto_of_approximation.le) $ ray_dist_nonneg _ _ _
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have x₀ := (cf _).smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₀).2
    have x1 := (cf _).smul t _ (truncation_sum_nonnegative_and_fixed (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, IsNonpositiveOnFixedPoints a → IsFixedOverVariable (evenResidueInput p j 1) a → IsNonpositiveOnFixedPoints (a ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 1)) →
        IsFixedOverVariable (evenResidueInput p j 0) b →
          projFixedOverVariable (evenResidueInput p j 0) ((a ⊞₂ b) ⊞₂ t • evenPairTruncationSum W j) = b ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 0) :=
      fun hAtomlessLaw fa na' fb ↦ by
        have secondFixedFiltrationWitness := (cf _).box _ fb _ x₀
        rw [evenPairTruncationSum, cone_box_comm $ truncationSumFiltration W _ _, smul_box_distrib,
          (box_product_identities_of_indep ind.symm hAtomlessLaw ((truncation_sum_nonnegative_and_fixed u₁).1.smul t) na' fa x1 fb x₀).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e ↦ e) na' ((cf _).box _ fa _ x1) secondFixedFiltrationWitness, projFixedOverVariable,
          proj_eq_self_of_mem_closed_convex ((cf _).is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2) secondFixedFiltrationWitness]
    rw [← pr a1 b1 (((((O.up_is_zero_weight_lift h hG).smul h hG $ windowUpperNNReal η l).tendsto_of_approximation _ u₁).zmodBaseDigit u₁ hp
        $ successor_digit_weight_admissible $ (const 0).smul _).1 t) hLeftFiltrationGenerated,
      ← pr ((weighted_digit_filtration_regular p₂).replication_bound _ u₁) ((weighted_digit_filtration_regular (D := D) p₂).eqv.idempotent_fixes_image u₁)
        (((relative_equiv_refl _ _).zmodBaseDigit u₁ hp p₂).1 t) $ p₁.eqv.idempotent_fixes_image u₀, ← sp,
      cone_box_comm $ weightedDigitFiltration D _ _ $ evenResidueInput p j 1]
    exact ((lipschitzWith_proj_closed_convex $ (cf _).is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2).dist_le_mul _ _).trans_eq $ one_mul _
end
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} [W.IsDense]
/-- A successor lift with a constant weight on a containing set yields a bump lift through restriction of the three point convolution. -/
theorem _root_.Shukta.DigitFiltrations.SuccessorFiltrationRealization.exists_window_bump_lift_from_test (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : truncateAtLevel η l ⊆ S) {x : PrimePowerFiltration W $ j + 1}
    (hx : O.Lift l.toNNReal (S.indicator fun _ ↦ l.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η l) (windowBump η l) q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η l)
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E ↦ l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E ↦ windowUpperNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open ProjectiveLiftEstimates in by
  obtain ⟨mainLineWeight, otherLineWeight, hb⟩ := exists_three_point_convolution_split h
  obtain ⟨g, hg⟩ := exists_test_slope_basis h
  have hu := projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := exists_limit_of_valuation_cauchy h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE ↦ ?_⟩
  have h₀ := two_standard_residue_inputs_uniform g (a := 0) (b := 1) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := h₀.exists_rename_pair_of_same_law hE
  have hG' := (lifted_prime_power_family_equivariant h hG).eqv.smul
  rw [← rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (hG' _) h₀, ← hq.lift_box_eq_projective_pair h hG h₀ _ (is_unit_test_slope_matrix h) (6 : ZMod p)
    (show zmodBaseDigit p 0 (liftResidueRepresentative j (6 : ZMod p)) = 6 * zmodBaseDigit p 0 1 by
      rw [zero_digit_of_prime_power_one, mul_one]
      exact zero_digit_eq_residue_of_val 6), hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one,
    (orbit_extension_equivariant_of_uniform (locally_uniform_pair_iff.1 (locally_uniform_pair_iff.1 base_pair_with_third_uniform).1).1 proj_fixed_left).2,
    show indexedStep x _ (renameDigits σ _) (renameDigits σ _) = fun v ↦ σ • indexedStep x _ _ _ v from
    funext fun v ↦ (rename_projective_filtration_pair hx.is_equivariant_replication_family.eqv (hG' _) h₀ σ v).symm, ← smul_fiber_eq_fiber_smul,
    ← smul_restrictToDigitInterval _ $ hu.fix.fixed_over_finite_digits_of_local (locally_uniform_pair_iff.1 base_pair_with_third_uniform).1.1,
    hΦ.cut $ hΦ.idempotent_fixes_image h hG, cone_box_comm, ← hΦ.split h hG]

end Shukta.DigitFiltrations.FiniteDigitModels
namespace Shukta.DigitFiltrations.ShiftedDigitProjections
open MetricCone CompleteCAT0Space


theorem eq_of_norm_sq_sum_le_pairing {X : Type} [MetricSpace X] [MetricCone X] {x y : X} (h : radialNorm x ≤ radialNorm y) (h' : radialNorm y ^ 2 ≤ conePairing x y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing (by nlinarith [pow_le_pow_left₀ (radial_norm_nonneg x) h 2])

section ValuedFiltration

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}


theorem pairing_box_left_smul_self (x y : M.F) (c : ℝ≥0) : conePairing x (c • x ⊞₂ y) = c * radialNorm x ^ 2 + conePairing x y := by
  rw [(two_generator_cone_is_additive x y).add (c • x) ⟨c, 0, by simp⟩ y ⟨0, 1, by simp⟩
    x ⟨1, 0, by simp⟩, cone_pairing_smul_right, cone_pairing_self]

/-- Compatible comparison frames for every finite prefix yield a squared norm and ray distance bound for the two barycenter limits. -/
theorem limit_norm_sq_add_ray_dist_sq_le {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (localSubspaceOrderHom x) atTop $ 𝓝 x₀)
    (hy : Tendsto (localSubspaceOrderHom y) atTop $ 𝓝 y₀)
    (h : ∀ N, ∃ prefixComparisonRay disjointShiftFiltration, ValuedFiltration.IsOppositeFiltration prefixComparisonRay disjointShiftFiltration ∧ (∀ i ≤ N, ValuedFiltration.IsSplitAlongFiltration prefixComparisonRay disjointShiftFiltration (y i) ∧ IsReductionCompatible prefixComparisonRay (x i) (y i)) ∧
      commonRayDistance Ξ x₀ y₀ ≤ commonRayDistance prefixComparisonRay x₀ y₀) : radialNorm x₀ ^ 2 + commonRayDistance Ξ x₀ y₀ ^ 2 ≤ radialNorm y₀ ^ 2 := by
  have key N : radialNorm (localSubspaceOrderHom x N) ^ 2 +
      max (commonRayDistance Ξ x₀ y₀ - dist x₀ (localSubspaceOrderHom x N) - dist (localSubspaceOrderHom y N) y₀) 0 ^ 2 ≤ radialNorm (localSubspaceOrderHom y N) ^ 2 := by
    obtain ⟨prefixComparisonRay, disjointShiftFiltration, ho, hk, hle⟩ := h N
    have b := barycenter_norm_sq_add_ray_dist_sq_le ho (fun i ↦ (hk _ $ min_le_right i N).1)
      (fun i ↦ (hk _ $ min_le_right i N).2) N
    have e (z : ℕ → M.F) : localSubspaceOrderHom (fun i ↦ z $ min i N) N = localSubspaceOrderHom z N :=
      FiniteDigitModels.filtration_average_congr_prefix fun i hi ↦ by simp_all
    rw [e x, e y] at b
    have hm : max (commonRayDistance Ξ x₀ y₀ - dist x₀ (localSubspaceOrderHom x N) - dist (localSubspaceOrderHom y N) y₀) 0 ≤
        commonRayDistance prefixComparisonRay (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) := max_le (by
          linarith [ray_dist_triangle prefixComparisonRay x₀ (localSubspaceOrderHom x N) y₀, ray_dist_triangle prefixComparisonRay (localSubspaceOrderHom x N) (localSubspaceOrderHom y N) y₀,
            ray_dist_le_dist prefixComparisonRay x₀ $ localSubspaceOrderHom x N, ray_dist_le_dist prefixComparisonRay (localSubspaceOrderHom y N) y₀]) $ ray_dist_nonneg _ _ _
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    $ (((tendsto_const_nhds.sub $ tendsto_const_nhds.dist hx).sub $ hy.dist tendsto_const_nhds).max
      tendsto_const_nhds).pow 2)
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left $ ray_dist_nonneg Ξ x₀ y₀] at this

end ValuedFiltration

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem indep_of_joint_local_uniform {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) : Indep E E' :=
  (locally_uniform_pair_iff.1 h).2.2

alias locally_uniform_fst_of_pair := DigitProbabilityLemmas.locally_uniform_fst_of_pair

alias locally_uniform_snd_of_pair := DigitProbabilityLemmas.locally_uniform_snd_of_pair

theorem joint_uniform_add_keep_second [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement E fun ω ↦ E ω + E' ω) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem joint_uniform_snd_add [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform $ commonRefinement E E') :
    IsLocallyUniform (commonRefinement E' fun ω ↦ E ω + E' ω) :=
  CoordinateShears.joint_uniform_swap (DigitCombination.joint_uniform_add_keep_second h)

theorem indep_coordinate_and_remaining_tuple {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → Γ}
    (h : IsLocallyUniform fun ω α ↦ E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) ↦ E β ω :=
  indep_of_joint_local_uniform (DigitProbabilityLemmas.locally_uniform_comp_equiv h $ Equiv.piSplitAt a fun _ ↦ Γ)

end Vars

theorem common_ray_distance_rename_digits {K : Type} [Field K] {W : FilteredSubspaceSystem K} (g : DigitRenamingGroup) (Ξ x y : W.M.F) : commonRayDistance (g • Ξ) (g • x) (g • y) = commonRayDistance Ξ x y := by
  simp [commonRayDistance, FilteredSubspaceSystem.smul_eq_act_on_filtration]
  congr 1
  funext t
  rw [← W.filtration_action_nnreal_smul, ← W.filtration_action_box, ← W.filtration_action_box, (W.filtration_action_isometry g).dist_eq]

section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

/-- Pairing a filtration fixed over the first input with an independent joint partition reduces to pairing with the first partition. -/
private theorem pairing_joint_partition_eq_left {Δ Θ : Type} {Z : DigitSampleSpace → Δ} {Z' : DigitSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : IsFixedOverVariable Z y) :
    conePairing y (kernelPartitionFiltration W $ commonRefinement Z Z') = conePairing y (kernelPartitionFiltration W Z) := by
  rw [(partition_joint_eq_box_of_indep h).1, cone_box_comm, cone_pairing_comm,
    DigitCombination.pairing_box_right_of_indep h.symm (partitionFiltration_replication_bound h.2.1) (partitionFiltration_fixed_by_stabilizer h.2.1) (partitionFiltration_fixed_by_stabilizer h.1) hy, cone_pairing_comm]

theorem exists_extension_with_compatible_pair {a c : (DigitSampleSpace → Γ) → W.M.F} (ha : IsEquivariantReplicationFamily a) (hc : IsEquivariantReplicationFamily c) (flat : Le c c)
    (compl : ∀ E, IsLocallyUniform E → a E ⊞₂ c E = kernelPartitionFiltration W E) {E E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform $ commonRefinement E E') :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, IsFixedOverVariable E v → MetricCone.FlatLocus (a E') a' v) ∧
      (∀ x, IsFixedOverVariable E' x → IsNonpositiveOnFixedPoints x → conePairing x (kernelPartitionFiltration W E') ≤ conePairing x (a E') + conePairing x (c E') → MetricCone.FlatLocus (a E') a' x) ∧
      ∀ b, IsFixedOverVariable (fun ω ↦ E ω + E' ω) b → IsNonpositiveOnFixedPoints b →
        conePairing b (kernelPartitionFiltration W fun ω ↦ E ω + E' ω) ≤ conePairing b (c fun ω ↦ E ω + E' ω) → MetricCone.FlatLocus (a E') a' b := open FiniteDigitModels in by
  obtain ⟨u1, hSecondComponentWitness, ind⟩ := locally_uniform_pair_iff.1 hE
  have hSumIndepSecondOfJointUniform := (indep_of_joint_local_uniform $ joint_uniform_snd_add hE).symm
  obtain ⟨Z, -, i0⟩ := exists_uniform_indep_of_local Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up i0.symm
  obtain ⟨B₁, hB₁, hFirstLiftOffBlock⟩ := u1.exists_lift_of_slice_tuple_mem_up ind
  obtain ⟨B₂, hB₂, hSecondLiftOffBlock⟩ := hSecondComponentWitness.exists_lift_of_slice_tuple_mem_up ind.symm
  obtain ⟨B₃, hComplementLiftWitness, hSumLiftOffBlock⟩ := hSecondComponentWitness.exists_lift_of_slice_tuple_mem_up hSumIndepSecondOfJointUniform.symm
  obtain ⟨B₄, hFirstSumLiftSupport, hFirstSumLiftOffBlock⟩ := u1.exists_lift_of_slice_tuple_mem_up $ indep_of_joint_local_uniform $ joint_uniform_add_keep_second hE
  have fc := hc.eqv.idempotent_fixes_image hSecondComponentWitness
  have fa := ha.eqv.idempotent_fixes_image hSecondComponentWitness
  have hPartitionFiltrationFixed := partitionFiltration_fixed_by_stabilizer (W := W) u1.1
  have hPartitionComparison := partitionFiltration_replication_bound (W := W) u1.1
  have hBlockSupportOfFactor {y : W.M.F} {Δ : Type} {Z : DigitSampleSpace → Δ} (hy : IsFixedOverVariable Z y) (h : IsDeterminedBy Z (commonRefinement E E')) :=
    (hy.mono h).on hB.ge
  have fst := determined_by_pair_left E E'
  have snd := determined_by_pair_right E E'
  have zero {B' : DigitBlock} {F : (DigitSampleSpace → Γ) → W.M.F} {e y} (hF : IsEquivariantReplicationFamily F) (he : IsLocallyUniform e) (h : B'.Is e)
      (hy : DigitBlock.IsOffDivisor W B' y) :=
    (cone_pairing_comm _ _).trans $ pairing_block_away_eq_zero (hF.replication_bound e he) ((hF.eqv.idempotent_fixes_image he).on h.ge) hy
  set setupCost := kernelPartitionFiltration W E ⊞₂ c E' with hxc
  have top : a E' ⊞₂ setupCost = DigitBlock.top W B := by
    rw [hB.top, (partition_joint_eq_box_of_indep ind).1, ← compl E' hSecondComponentWitness, hxc,
      cone_box_comm, ← (box_dist_assoc_of_away hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge)
      (fc.complCoordPartition hFirstLiftOffBlock) $ fa.complCoordPartition hFirstLiftOffBlock).2, cone_box_comm $ c E']
  have cm := complementPair ⟨ha.replication_bound E' hSecondComponentWitness, hBlockSupportOfFactor fa snd⟩
    ⟨replication_bound_box_away hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge) (fc.complCoordPartition hFirstLiftOffBlock)
      $ hc.replication_bound E' hSecondComponentWitness, (block_fixed_set_is_closed_cone B).1.box _ (hBlockSupportOfFactor hPartitionFiltrationFixed fst) _ $ hBlockSupportOfFactor fc snd⟩ top
  refine ⟨_, cm.1, fun v statusFlagWeight ↦ ?_, fun x hx hParallelToFirstPair hle ↦ ?_, fun b hb nb hle ↦ ?_⟩
  · rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 v $ hBlockSupportOfFactor statusFlagWeight fst, hB.top, pairing_joint_partition_eq_left ind statusFlagWeight]
    linarith [zero ha hSecondComponentWitness hB₂ $ statusFlagWeight.complCoordPartition hSecondLiftOffBlock,
      zero hc hSecondComponentWitness hB₂ $ statusFlagWeight.complCoordPartition hSecondLiftOffBlock, pairing_sum_le_pairing_box v (kernelPartitionFiltration W E) $ c E']
  · rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 x $ hBlockSupportOfFactor hx snd, hB.top,
      partitionFiltration_eq_of_mutual_factor (Z' := commonRefinement E' E) (fun _ _ e ↦ by simp_all) fun _ _ e ↦ by simp_all,
      pairing_joint_partition_eq_left ind.symm hx]
    linarith [(cone_pairing_comm _ _).trans $ pairing_block_away_eq_zero hPartitionComparison (hPartitionFiltrationFixed.on hB₁.ge) $ hx.complCoordPartition hFirstLiftOffBlock, pairing_sum_le_pairing_box x (kernelPartitionFiltration W E) $ c E']
  · have hu := hBlockSupportOfFactor hb fun _ _ ↦ congrArg fun z : Γ × Γ ↦ z.1 + z.2
    have split : setupCost = a E ⊞₂ (c (fun ω ↦ E ω + E' ω) ⊞₂ c E') := by
      rw [flat E E' hE, hxc, ← compl E u1, cone_box_comm $ a E,
        cone_box_comm $ c E ⊞₂ a E, cone_box_comm $ a E, cone_box_comm (c E) $ c E',
        (box_dist_assoc_of_away (hc.replication_bound E' hSecondComponentWitness) (fc.on hB₂.ge)
      ((hc.eqv.idempotent_fixes_image u1).complCoordPartition hSecondLiftOffBlock) $ (ha.eqv.idempotent_fixes_image u1).complCoordPartition hSecondLiftOffBlock).2]
    rw [← cm.1.is_split_along_iff_flat_locus, cm.2.2.2 b hu, hB.top,
      partitionFiltration_eq_of_mutual_factor (Z' := commonRefinement (fun ω ↦ E ω + E' ω) E')
        (fun _ _ e ↦ by
          aesop)
        fun _ _ e ↦ by simp_all,
      pairing_joint_partition_eq_left hSumIndepSecondOfJointUniform hb, ← hxc, split]
    linarith [zero ha hSecondComponentWitness hComplementLiftWitness $ hb.complCoordPartition hSumLiftOffBlock,
      zero hc hSecondComponentWitness hComplementLiftWitness $ hb.complCoordPartition hSumLiftOffBlock,
      zero ha u1 hFirstSumLiftSupport $ hb.complCoordPartition hFirstSumLiftOffBlock,
      pairing_sum_le_pairing_box b (a E) $ c (fun ω ↦ E ω + E' ω) ⊞₂ c E',
      pairing_sum_le_pairing_box b (c fun ω ↦ E ω + E' ω) $ c E']

/-- Projection of a convolution over independent inputs is computed from the corresponding fixed over variable components. -/
theorem proj_box_eq_of_indep_inputs {a c x b : (DigitSampleSpace → Γ) → W.M.F} (ha : IsEquivariantReplicationFamily a) (hc : IsEquivariantReplicationFamily c) (hx : IsEquivariantReplicationFamily x) (hb : IsEquivariantReplicationFamily b)
    (hxb : IsEquivariantReplicationFamily fun E ↦ x E ⊞₂ b E) (flat : Le c c) (hSourceFamilyFlat : Le x x) (le : Le x fun E ↦ x E ⊞₂ b E)
    (neg : ∀ E, IsLocallyUniform E → x (fun ω ↦ -E ω) = x E) (compl : ∀ E, IsLocallyUniform E → a E ⊞₂ c E = kernelPartitionFiltration W E)
    (add : ∀ E, IsLocallyUniform E → conePairing (x E) (kernelPartitionFiltration W E) ≤ conePairing (x E) (a E) + conePairing (x E) (c E))
    (disjoint_base_supports : ∀ E, IsLocallyUniform E → conePairing (b E) (kernelPartitionFiltration W E) ≤ conePairing (b E) (c E)) (ϱ : ℝ≥0) {E E' : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform $ commonRefinement E E') :
    projFixedOverVariable E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω ↦ E ω + E' ω) ⊞₂ b fun ω ↦ E ω + E' ω)) = x E := by
  obtain ⟨a', opposite_pairs, p₁, p₂, p₃⟩ := exists_extension_with_compatible_pair ha hc flat compl hE
  obtain ⟨v₁, v₂, i₀⟩ := locally_uniform_pair_iff.1 hE
  obtain ⟨-, v₃, i₁⟩ := locally_uniform_pair_iff.1 $ joint_uniform_add_keep_second hE
  have i₂ := indep_of_joint_local_uniform $ joint_uniform_snd_add hE
  set T : DigitSampleSpace → Γ := fun ω ↦ E ω + E' ω with hT
  have fa := (fixed_over_variable_is_closed_cone E').1.smul ϱ _ $ ha.eqv.idempotent_fixes_image v₂
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [cone_box_comm, (box_dist_assoc_of_indep i₂.symm (hxb.replication_bound _ v₃) (hxb.eqv.idempotent_fixes_image v₃) (hx.eqv.idempotent_fixes_image v₂) fa).2,
      cone_box_comm _ $ x E']
  have selectTaggedRow : MetricCone.FlatLocus (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(box_dist_assoc_of_indep i₂ (hx.replication_bound _ v₂) (hx.eqv.idempotent_fixes_image v₂) (hx.eqv.idempotent_fixes_image v₃) $ hb.eqv.idempotent_fixes_image v₃).2,
      cone_box_comm $ x E', hSourceFamilyFlat E E' hE]
    exact ((p₁ _ $ hx.eqv.idempotent_fixes_image v₁).box opposite_pairs
      $ p₂ _ (hx.eqv.idempotent_fixes_image v₂) (hx.replication_bound _ v₂) $ add _ v₂).box opposite_pairs
      $ p₃ _ (hb.eqv.idempotent_fixes_image v₃) (hb.replication_bound _ v₃) $ disjoint_base_supports _ v₃
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω ↦ -E ω) T $ DigitProbabilityLemmas.locally_uniform_comp_equiv (joint_uniform_add_keep_second hE) $ (Equiv.neg Γ).prodCongr $ Equiv.refl Γ
  have K := fixed_over_variable_is_closed_cone (X := W.M.F) E
  rw [projFixedOverVariable, proj_eq_of_pairing_eq_on_cone K.1 K.2 (z' := x E) fun v statusFlagWeight ↦ ?_]
  · exact proj_eq_self_of_mem_closed_convex (K.1.is_nonempty_closed_geodesic_convex K.2) $ hx.eqv.idempotent_fixes_image v₁
  rw [re, cone_pairing_comm, (selectTaggedRow.flat_locus_smul_directions ϱ).pairing_sum_le_pairing_box (smul_box_eq_zero_of_box_eq_zero opposite_pairs ϱ) $ (p₁ v statusFlagWeight).flat_locus_smul_directions ϱ, sh,
    cone_pairing_comm v, cone_pairing_comm v, pairing_eq_zero_of_indep i₀.symm ((ha.replication_bound _ v₂).smul ϱ) fa statusFlagWeight, add_zero,
    cone_box_comm, DigitCombination.pairing_box_right_of_indep i₁.symm (hxb.replication_bound _ v₃) (hxb.eqv.idempotent_fixes_image v₃) (hx.eqv.idempotent_fixes_image v₁) statusFlagWeight]

end
section
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

private theorem single_digit_filtration_inverse_equiv (D : SingleDigitFiltrationSystem W) (γ : ℕ → ℝ → ℝ≥0) E {i : ℕ}
    (hi : i < n) :
    D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E) = D.specialFiberSingleDigitFiltration (γ i) fun ω ↦ E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ ↦ digit_of_inverse_digit_equiv _ hi)

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
  (hγ' : ∀ i, IsDigitWeight p (γ' i)) {E E' : DigitSampleSpace → Fin n → ZMod p}

omit [W.IsDense] in
theorem weighted_digit_tuple_eq_box_fold {E : DigitSampleSpace → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.specialFiberSingleDigitFiltration (γ i) (fun ω ↦ E ω i) = u i) :
    digitTupleWeightedFiltration D γ E = finsetBoxFold (Finset.range n) u :=
  finset_box_fold_congr_on fun i hi ↦ (single_digit_filtration_inverse_equiv D γ E $ Finset.mem_range.1 hi).trans $ h ⟨i, _⟩

theorem weighted_digit_tuple_one_eq_partition (hE : IsLocallyUniform E) : digitTupleWeightedFiltration D (fun _ ↦ 1) E = kernelPartitionFiltration W E := by
  rw [digitTupleWeightedFiltration, weighted_digits_one_eq_full $ hE.comp $ equal_fiber_sizes_of_equiv _]
  unfold kernelPartitionFiltration
  congr 2
  aesop

/-- The weighted filtrations of a fixed locally uniform digit tuple lie in a common flat subcone. -/
theorem exists_flat_cone_weighted_digit_tuples (hE : IsLocallyUniform E) : ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsDigitWeight p $ γ i) → digitTupleWeightedFiltration D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, hCone, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω ↦ E ω α) hE
  exact ⟨𝒦, hCone, fun γ hγ ↦ hCone.is_box_cone_of_additive_cone.finsetBoxFold fun i hi ↦
    (single_digit_filtration_inverse_equiv D γ E $ Finset.mem_range.1 hi).symm ▸ mem _ _ (hγ i)⟩

include hγ

include hγ'

theorem weighted_digit_tuple_add_eq_box (hE : IsLocallyUniform E) : digitTupleWeightedFiltration D (γ + γ') E = digitTupleWeightedFiltration D γ E ⊞₂ digitTupleWeightedFiltration D γ' E :=
  (weighted_digits_add_smul_pairing hγ hγ' 0 (hE.comp $ equal_fiber_sizes_of_equiv _)).1

/-- The convolution of two jointly uniform weighted tuple filtrations is the fold of their coordinatewise convolutions. -/
theorem weighted_digit_tuple_pair_eq_box_fold (hE : IsLocallyUniform $ commonRefinement E E') : digitTupleWeightedFiltration D γ E ⊞₂ digitTupleWeightedFiltration D γ' E' = finsetBoxFold (Finset.range n) fun i ↦
    D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E) ⊞₂
      D.specialFiberSingleDigitFiltration (γ' i) (zmodBaseDigit p i ∘ (restrictZModDigitCoordinates p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → DigitSampleSpace → ZMod p := Sum.elim (fun α ω ↦ E ω α) fun α ω ↦ E' ω α
  have hF : IsLocallyUniform fun ω α ↦ F α ω := by
    convert hE.comp
      (equal_fiber_sizes_of_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) $ ZMod p).symm) using 1
    aesop
  obtain ⟨𝒦, hCone, mem, -, -⟩ := D.flat hF
  refine (hCone.finset_box_fold_pointwise_box (fun i hi ↦ ?_) fun i hi ↦ ?_).symm <;> simp at hi <;>
    rw [single_digit_filtration_inverse_equiv D _ _ hi] <;> aesop

theorem weighted_digit_tuple_le_of_weight_le (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (digitTupleWeightedFiltration (n := n) D γ) (digitTupleWeightedFiltration D γ') := by
  intro E E' hE
  rw [weighted_digit_tuple_pair_eq_box_fold D hγ hγ' $ CoordinateShears.joint_uniform_swap $ joint_uniform_snd_add hE, weighted_digit_tuple_pair_eq_box_fold D hγ hγ' hE]
  refine finset_box_fold_congr_on fun i hi ↦ ?_
  simp at hi
  simp only [single_digit_filtration_inverse_equiv D _ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ ↦ h i μ) _ _ $ (((locally_uniform_pi_iff (E := fun α ω ↦ (E ω α, E' ω α))).1 $ hE.comp $ equal_fiber_sizes_of_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm).1) ⟨i, hi⟩

/-- Projecting the convolution of two weighted tuples along an independent additive shift gives the filtration of their pointwise minimum. -/
theorem proj_shifted_digit_tuple_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, γ i μ ≤ ϱ) (hE : IsLocallyUniform $ commonRefinement E E') :
    projFixedOverVariable E (digitTupleWeightedFiltration D γ E' ⊞₂ digitTupleWeightedFiltration D γ' fun ω ↦ E ω + E' ω) = digitTupleWeightedFiltration D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hd1
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with ha1
  have hInfimumDigitWeights (i) : IsDigitWeight p (δ i) := (hγ' i).min (hγ i).1
  have pb (i) : IsDigitWeight p ((γ' - δ) i) := (hγ' i).subtractProfiles (hInfimumDigitWeights i).1
  have hThirdProfile (i) : IsDigitWeight p ((γ - δ) i) := (hγ i).subtractProfiles (hInfimumDigitWeights i).1
  have pa (i) : IsDigitWeight p (α i) := (hThirdProfile i).smul ϱ⁻¹
  have pc (i) : IsDigitWeight p ((1 - α) i) := (IsDigitWeight.const 1).subtractProfiles (pa i).1
  have hPointwiseCompatibility := locally_uniform_snd_of_pair hE
  have hComplementFiltrationIdentity (u : DigitSampleSpace → Fin n → ZMod p) (hu : IsLocallyUniform u) :
      digitTupleWeightedFiltration D γ' u = digitTupleWeightedFiltration D δ u ⊞₂ digitTupleWeightedFiltration D (γ' - δ) u := by
    rw [← weighted_digit_tuple_add_eq_box D hInfimumDigitWeights pb hu]
    simp_all
  have hWeightDecompositionIdentity : digitTupleWeightedFiltration D γ E' = digitTupleWeightedFiltration D δ E' ⊞₂ ϱ • digitTupleWeightedFiltration D α E' := by
    have hs : ϱ • digitTupleWeightedFiltration D α E' = digitTupleWeightedFiltration D (ϱ • α) E' :=
      (weighted_digits_add_smul_pairing pa pa ϱ $ hPointwiseCompatibility.comp $ equal_fiber_sizes_of_equiv _).2.1.symm
    rw [hs, ha1, smul_inv_smul₀ h0, ← weighted_digit_tuple_add_eq_box D hInfimumDigitWeights hThirdProfile hPointwiseCompatibility]
    simp_all
  have compl (u : DigitSampleSpace → Fin n → ZMod p) (hu : IsLocallyUniform u) : digitTupleWeightedFiltration D α u ⊞₂ digitTupleWeightedFiltration D (1 - α) u = kernelPartitionFiltration W u := by
    rw [← weighted_digit_tuple_add_eq_box D pa pc hu, ← weighted_digit_tuple_one_eq_partition D hu]
    congr 1
    funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr
                        exact tsub_le_self.trans $ hShiftNonneg i μ
      _ = 1 := inv_mul_cancel₀ h0
  have z (i μ) : (γ' - δ) i μ * α i μ = 0 := by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hd1, ha1, h]
  rw [hWeightDecompositionIdentity, hComplementFiltrationIdentity _ $ locally_uniform_snd_of_pair $ joint_uniform_add_keep_second hE]
  refine proj_box_eq_of_indep_inputs (digit_tuple_filtration_regular D pa) (digit_tuple_filtration_regular D pc) (digit_tuple_filtration_regular D hInfimumDigitWeights) (digit_tuple_filtration_regular D pb)
    ⟨fun g u hu ↦ ?_, fun u hu ↦ ?_⟩ (weighted_digit_tuple_le_of_weight_le D pc pc fun _ _ ↦ le_rfl)
    (weighted_digit_tuple_le_of_weight_le D hInfimumDigitWeights hInfimumDigitWeights fun _ _ ↦ le_rfl) (fun u u' hu ↦ ?_) (fun u hu ↦ finset_box_fold_congr_on fun i hi ↦ by
      simp at hi
      simp only [single_digit_filtration_inverse_equiv D δ _ hi]
      simpa using D.toActionUnit (hInfimumDigitWeights i) ((((locally_uniform_pi_iff (E := fun α ω ↦ u ω α)).1 hu).1) ⟨i, hi⟩) (c := -1) $ neg_ne_zero.2 one_ne_zero) compl
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) ϱ hE
  · rw [← hComplementFiltrationIdentity _ hu, ← hComplementFiltrationIdentity _ $ hu.renameDigits g]
    exact (digit_tuple_filtration_regular D hγ').eqv g u hu
  · rw [← hComplementFiltrationIdentity _ hu]
    exact (digit_tuple_filtration_regular D hγ').replication_bound u hu
  · dsimp only
    rw [← hComplementFiltrationIdentity _ $ locally_uniform_snd_of_pair hu]
    exact weighted_digit_tuple_le_of_weight_le D hInfimumDigitWeights hγ' (fun i μ ↦ inf_le_left) u u' hu
  · obtain ⟨𝒦, hCone, m⟩ := exists_flat_cone_weighted_digit_tuples D hu
    rw [← compl u hu]
    exact (hCone.add _ (m _ pa) _ (m _ pc) _ $ m _ hInfimumDigitWeights).le
  · obtain ⟨𝒦, hCone, m⟩ := exists_flat_cone_weighted_digit_tuples D hu
    rw [← compl u hu, hCone.add _ (m _ pa) _ (m _ pc) _ $ m _ pb]
    have := (weighted_digits_add_smul_pairing (D := D) (j := n) pb pa 0 (hu.comp $ equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm)).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change conePairing (digitTupleWeightedFiltration D (γ' - δ) u) (digitTupleWeightedFiltration D α u) = 0 at this
    simp_all

end
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

section Seq

variable {Γ : Type} [Fintype Γ]

/-- Requires the tuple indexed by any finite family of distinct positions to be locally uniform. -/
def IsJointlyUniformDigitSequence (E : ℕ → DigitSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsLocallyUniform fun ω α => E (i α) ω

variable {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E)

include hE

theorem IsJointlyUniformDigitSequence.commonRefinement {a b : ℕ} (h : a ≠ b) : IsLocallyUniform (commonRefinement (E a) $ E b) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv (hE (Fin 2) ⟨![a, b], by simp_all⟩) (piFinTwoEquiv fun _ ↦ _)

/-- Witnesses the existence of a sequence of independent renamed copies. -/
theorem IsJointlyUniformDigitSequence.exists_independent_copy_sequence : ∃ g, IsIndependentRenamedCopySequence (E 0) (fun i ↦ E $ i + 1) g := open Prod Fin in by
  have conj (i : ℕ) : ∃ g, renameDigits g (E 0) = E 0 ∧ renameDigits g (E 1) = E (i + 1) := by
    obtain ⟨g, hg⟩ := conj' (hE.commonRefinement one_ne_zero).1 (hE.commonRefinement i.succ_ne_zero).1 fun c ↦
      ((hE.commonRefinement one_ne_zero).2 c).trans ((hE.commonRefinement i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (snd ∘ ·) hg, congrArg (fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, fun i ↦ (hg i).1, fun i ↦ (hg i).2, fun i ↦ ?_⟩
  refine (indep_coordinate_and_remaining_tuple (hE (Fin $ i + 2) valEmbedding) $ last $ i + 1).mono (fun _ _ ↦ id)
    fun ω ω' e ↦ Prod.ext ?_ (funext fun l ↦ ?_)
  · exact congrFun e ⟨0, fun h ↦ by simp_all⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h ↦ by simp_all⟩

end Seq

section ShiftedProjectionEstimates

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
/-- Barycenters of an equivariant pair filtration over independent copies converge to the projection fixed over the first input. -/
theorem IsJointlyUniformDigitSequence.tendsto_pair_barycenter_to_projection {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E) {z : (DigitSampleSpace → Γ) → (DigitSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : DigitRenamingGroup) L L', IsLocallyUniform (DigitFiltrations.commonRefinement L L') → g • z L L' = z (renameDigits g L) (renameDigits g L')) :
    Tendsto (localSubspaceOrderHom fun i ↦ z (E 0) $ E $ i + 1) atTop (𝓝 $ projFixedOverVariable (E 0) $ z (E 0) $ E 1) := open Prod in by
  obtain ⟨g, hg⟩ := hE.exists_independent_copy_sequence
  have h01 := hE.commonRefinement zero_ne_one
  refine ((renamed_copy_averages_converge hg (u := z (E 0) $ E 1) fun g' hg' ↦ ?_).2).congr fun N ↦ FiniteDigitModels.filtration_average_congr_prefix fun i _ ↦ ?_
  · rw [hz g' _ _ h01, show renameDigits g' (E 0) = E 0 from funext fun ω ↦ congrArg fst $ congrFun hg' ω,
      show renameDigits g' (E 1) = E 1 from funext fun ω ↦ congrArg snd $ congrFun hg' ω]
  rw [hz (g i) _ _ h01, hg.keep i]
  exact congrArg (z _) $ hg.move i

/-- Convolves the filtration at the second input with the scaled partition filtration of the sum of the inputs. -/
def shiftedPartitionBox (c : ℝ≥0) (y : (DigitSampleSpace → Γ) → W.M.F) (L L' : DigitSampleSpace → Γ) : W.M.F :=
  y L' ⊞₂ c • kernelPartitionFiltration W fun ω ↦ L ω + L' ω

theorem rename_shifted_partition_box {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : DigitRenamingGroup) (L L' : DigitSampleSpace → Γ)
    (h : IsLocallyUniform $ commonRefinement L L') :
    g • shiftedPartitionBox c y L L' = shiftedPartitionBox c y (renameDigits g L) (renameDigits g L') := by
  unfold shiftedPartitionBox
  rw [smul_box_eq, hy g L' (locally_uniform_pair_iff.1 h).2.1, smul_comm,
    smul_partitionFiltration g (show Loc fun ω ↦ L ω + L' ω from h.1.comp fun p ↦ p.1 + p.2)]
  rfl

/-- Barycenters of shifted convolutions over a locally uniform sequence converge to the shifted projection on the initial input. -/
theorem IsJointlyUniformDigitSequence.tendsto_shifted_projection_barycenter {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E) {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (localSubspaceOrderHom fun i ↦ shiftedPartitionBox c y (E 0) $ E $ i + 1) atTop (𝓝 $ shiftedProjection W c y $ E 0) := by
  convert hE.tendsto_pair_barycenter_to_projection (rename_shifted_partition_box hy c) using 2
  exact shiftedProjection_eq_of_joint_uniform hy c $ hE.commonRefinement zero_ne_one

end ShiftedProjectionEstimates

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

theorem zero_digit_of_zero_residue : zmodBaseDigit p 0 (0 : ZMod $ p ^ (n + 1)) = 0 := by
  simp [zmodBaseDigit]

/-- Convolves the weighted second digit tuple with a constant weight filtration of the digitwise sum. -/
def shiftedDigitBox (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  digitTupleWeightedFiltration D β (restrictZModDigitCoordinates p n ∘ L') ⊞₂ digitTupleWeightedFiltration D (fun _ _ ↦ c) fun ω ↦ restrictZModDigitCoordinates p n (L ω) + restrictZModDigitCoordinates p n (L' ω)

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i))

theorem uniform_full_digit_tuple {L L' : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform $ commonRefinement L L') :
    IsLocallyUniform (commonRefinement (restrictZModDigitCoordinates p n ∘ L) $ restrictZModDigitCoordinates p n ∘ L') := h.comp (equal_fiber_sizes_of_equiv $ (restrictZModDigitCoordinates p n).prodCongr $ restrictZModDigitCoordinates p n)

omit [W.IsDense] in
theorem weighted_digit_tuple_comp_equiv (β : ℕ → ℝ → ℝ≥0) (L : DigitSampleSpace → ZMod (p ^ n)) :
    digitTupleWeightedFiltration D β (restrictZModDigitCoordinates p n ∘ L) = weightedDigitFiltration D n β L := by
  simp [digitTupleWeightedFiltration, Function.comp_def]

omit [W.IsDense] in
theorem shifted_digit_box_eq_two_folds (β : ℕ → ℝ → ℝ≥0) (L L' : DigitSampleSpace → ZMod (p ^ n)) : shiftedDigitBox D c β L L' =
    finsetBoxFold (Finset.range n) (fun i ↦ D.specialFiberSingleDigitFiltration (β i) $ zmodBaseDigit p i ∘ L') ⊞₂
      finsetBoxFold (Finset.range n) fun i ↦
        D.specialFiberSingleDigitFiltration (fun _ ↦ c) fun ω ↦ zmodBaseDigit p i (L ω) + zmodBaseDigit p i (L' ω) := by
  have e (x : ZMod (p ^ n)) (i : Fin n) : restrictZModDigitCoordinates p n x i = zmodBaseDigit p i x := by aesop
  rw [shiftedDigitBox]
  congr 1 <;> refine weighted_digit_tuple_eq_box_fold D fun i ↦ congrArg _ (funext fun ω ↦ ?_) <;> simp [e]

include hβ

theorem rename_shifted_digit_box (g : DigitRenamingGroup) (L L' : DigitSampleSpace → ZMod (p ^ n)) (h : IsLocallyUniform $ commonRefinement L L') :
    g • shiftedDigitBox D c β L L' = shiftedDigitBox D c β (renameDigits g L) (renameDigits g L') := by
  have u := uniform_full_digit_tuple h
  unfold shiftedDigitBox
  rw [smul_box_eq]
  exact congrArg₂ _ ((digit_tuple_filtration_regular D hβ).eqv g _ $ locally_uniform_snd_of_pair u)
    $ (digit_tuple_filtration_regular D fun _ ↦ .const c).eqv g _ $ locally_uniform_snd_of_pair $ joint_uniform_add_keep_second u

/-- Projection of the shifted digit convolution gives the weighted filtration with its weights capped by the shift scalar. -/
theorem proj_shifted_digit_box_eq_capped {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, β i μ ≤ ϱ) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform $ commonRefinement L L') : projFixedOverVariable L (shiftedDigitBox D c β L L') = weightedDigitFiltration D n ((fun _ _ ↦ c) ⊓ β) L := by
  rw [proj_over_eq_of_mutual_determination (Z := L) (Z' := restrictZModDigitCoordinates p n ∘ L) (fun _ _ e ↦ (restrictZModDigitCoordinates p n).injective e)
    fun _ _ ↦ congrArg $ restrictZModDigitCoordinates p n, ← weighted_digit_tuple_comp_equiv]
  exact proj_shifted_digit_tuple_eq_inf D hβ (fun _ ↦ .const c) h0 hShiftNonneg $ uniform_full_digit_tuple h

/-- The shifted partition convolution and its digitwise model are ray equivalent under the input comparison. -/
theorem shifted_partition_box_ray_equiv (hp : 3 ≤ p) {x : PrimePowerFiltration W $ n + 1} (hx : Eqv x)
    (tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (n + 1) L) (x L) (weightedDigitFiltration D (n + 1) β L))
    {L L' : DigitSampleSpace → ZMod (p ^ (n + 1))} (h : IsLocallyUniform $ commonRefinement L L') :
    IsReductionCompatible (frameTruncationSum W (n + 1) ![L, L']) (shiftedPartitionBox c x L L') (shiftedDigitBox D c β L L') := open Fin FiniteDigitModels in by
  have hL := locally_uniform_snd_of_pair $ joint_uniform_add_keep_second h
  have one (_ : ℕ) : IsDigitWeight p 1 := .const 1
  have hEquivariantPointFormula : weightedDigitFiltration D (n + 1) (fun _ _ ↦ c) (fun ω ↦ L ω + L' ω) =
      c • kernelPartitionFiltration W fun ω ↦ L ω + L' ω := by
    rw [show (fun (_ : ℕ) (_ : ℝ) ↦ c) = c • fun _ : ℕ ↦ (1 : ℝ → ℝ≥0) by aesop,
      (weighted_digits_add_smul_pairing one one c hL).2.1, weighted_digits_one_eq_full hL]
  let g : Matrix (Fin 2) (Fin 2) (ZMod $ p ^ (n + 1)) := !![1, 1; 0, 1]
  have hFirstCoordinateCase : windowLogLinearForm (g 0) ![L, L'] = fun ω ↦ L ω + L' ω := by funext ω
                                                                                            simp [windowLogLinearForm, g]
  have l1 : windowLogLinearForm (g 1) ![L, L'] = L' := by funext ω
                                                          simp [windowLogLinearForm, g]
  have ch := substitutionPullback (D := D) (uniform_two_component_function h) g (by simp [g, Matrix.isUnit_iff_isUnit_det]) ![fun _ _ ↦ c, β]
    (forall_fin_two.2 ⟨fun _ ↦ .const c, hβ⟩)
    ![c • kernelPartitionFiltration W fun ω ↦ L ω + L' ω, x L']
    (forall_fin_two.2
      ⟨by simp only [hFirstCoordinateCase]
          exact (fixed_over_variable_is_closed_cone _).1.smul c _ $ partitionFiltration_fixed_by_stabilizer hL.1,
        by simp only [l1]
           exact hx.idempotent_fixes_image $ locally_uniform_snd_of_pair h⟩)
    (forall_fin_two.2 ⟨by simp [hFirstCoordinateCase, hEquivariantPointFormula, IsReductionCompatible, commonRayDistance],
      by simp only [l1]
         exact tendsto_of_approximation L' $ locally_uniform_snd_of_pair h⟩) hp
  simp [finset_box_fold_split_two] at ch
  rw [shiftedPartitionBox, shifted_digit_box_eq_two_folds, cone_box_comm $ x L', cone_box_comm $ finsetBoxFold _ fun i ↦ D.specialFiberSingleDigitFiltration (β i) _]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [linearCombinationAtDigit, windowLogLinearForm, g, sum_univ_two, zero_digit_of_prime_power_one, zero_digit_of_zero_residue]

omit [W.IsDense] in
/-- Opposite compatibility for each digit pair implies opposite compatibility of the shifted digit convolution. -/
theorem shifted_digit_box_opposite_compatible {Ξ oppositeFiltration : W.M.F} (opposite_pairs : ValuedFiltration.IsOppositeFiltration Ξ oppositeFiltration) {L L' : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform $ commonRefinement L L')
    (pairwise_split : ∀ i < n, ∀ y, IsFixedOverVariable (commonRefinement (zmodBaseDigit p i ∘ L) $ zmodBaseDigit p i ∘ L') y → ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration y) :
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (shiftedDigitBox D c β L L') := open FiniteDigitModels in by
  have cone := (is_fiber_cone_of_opposite_pair W.mass opposite_pairs).cone
  rw [shifted_digit_box_eq_two_folds D c β L L']
  refine cone.box _ (cone.finsetBoxFold fun i hi ↦ ?_) _ $ cone.finsetBoxFold fun i hi ↦ ?_ <;>
    simp at hi
  · exact pairwise_split i hi _ $ ((D.eqv _ $ hβ i).idempotent_fixes_image
      $ locally_uniform_snd_of_pair $ uniform_digit_of_lt_length h hi).mono
      fun _ _ ↦ congrArg Prod.snd
  · exact pairwise_split i hi _ $ ((D.eqv _ $ .const c).idempotent_fixes_image
      $ locally_uniform_snd_of_pair $ joint_uniform_add_keep_second $ uniform_digit_of_lt_length h hi).mono
      fun _ _ e ↦ congrArg (fun z ↦ z.1 + z.2) e

omit hβ in
/-- For filtrations fixed over one coordinate, the full frame ray distance equals the ray distance from that coordinate alone. -/
theorem frame_ray_distance_eq_single {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω)
    (a : σ) {x y : W.M.F} (hx : IsFixedOverVariable (E a) x) (hy : IsFixedOverVariable (E a) y) :
    commonRayDistance (frameTruncationSum W n E) x y = commonRayDistance (truncationSumFiltration W n $ E a) x y := open Finset in by
  have T α := FiniteDigitModels.truncation_sum_nonnegative_and_fixed (W := W) $ (locally_uniform_pi_iff.1 hE).1 α
  obtain ⟨𝒦, flat, mem, nb⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2 T
  rw [frameTruncationSum, ← insert_erase $ mem_univ a,
    finset_box_fold_insert_of_mem_cone flat (notMem_erase a _) fun α _ ↦ mem α, cone_box_comm]
  exact relative_dist_box_indep (indep_coordinate_and_remaining_tuple hE a).symm (nb _ $ flat.is_box_cone_of_additive_cone.finsetBoxFold fun α _ ↦ mem α)
    ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun β hβ ↦ (T β).2.mono fun _ _ e ↦ congrFun e ⟨β, ne_of_mem_erase hβ⟩) (T a).2 hx hy

theorem isSplitSurjective_fromRows_left (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, β i μ ≤ ϱ) {x : PrimePowerFiltration W (n + 1)}
    (hx : Eqv x)
    (tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (n + 1) L) (x L) (weightedDigitFiltration D (n + 1) β L))
    {E : ℕ → DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsJointlyUniformDigitSequence E) :
    radialNorm (shiftedProjection W c x (E 0)) ^ 2 +
      commonRayDistance (truncationSumFiltration W (n + 1) (E 0)) (shiftedProjection W c x (E 0))
          (weightedDigitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        radialNorm (weightedDigitFiltration D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 := locally_uniform_fst_of_pair $ hE.commonRefinement zero_ne_one
  have hy' := hE.tendsto_pair_barycenter_to_projection $ rename_shifted_digit_box D c hβ
  rw [proj_shifted_digit_box_eq_capped D c hβ h0 hShiftNonneg $ hE.commonRefinement zero_ne_one] at hy'
  refine limit_norm_sq_add_ray_dist_sq_le (hE.tendsto_shifted_projection_barycenter hx c) hy' fun N ↦ ?_
  have hU := hE (Fin $ N + 2) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_uniform_indep_of_local Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.exists_lift_of_slice_tuple_mem_up ind.symm
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, pairwise_split⟩ :=
    frame_truncation_has_opposite (W := W) (n := n + 1) (E := fun α : Fin (N + 2) ↦ E α) hU hB
  refine ⟨_, oppositeFiltration, opposite_pairs, fun i hi ↦ ⟨?_, ?_⟩, ?_⟩
  · exact shifted_digit_box_opposite_compatible D c hβ opposite_pairs (hE.commonRefinement i.succ_ne_zero.symm) fun j hj y hy ↦ pairwise_split j hj y
      $ hy.mono fun _ _ e ↦ Prod.ext (congrFun e ⟨0, by omega⟩) $ congrFun e ⟨i + 1, by omega⟩
  · have hp2 := hE.commonRefinement i.succ_ne_zero.symm
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      simp⟩
    have fx {z : _ → _ → W.M.F}
        (hz : ∀ g : DigitRenamingGroup, g • z (E 0) (E $ i + 1) = z (renameDigits g $ E 0) (renameDigits g $ E $ i + 1)) :
          IsFixedOverVariable (fun ω β ↦ E (emb β) ω) (z (E 0) $ E $ i + 1) := fun g hg ↦ by
      rw [hz g, show renameDigits g (E 0) = E 0 from funext fun ω ↦ congrFun (congrFun hg ω) 0,
        show renameDigits g (E $ i + 1) = E (i + 1) from funext fun ω ↦ congrFun (congrFun hg ω) 1]
    refine (frame_relative_equiv_iff_subframe (E := fun α : Fin (N + 2) ↦ E α) hU emb (fx fun g ↦ rename_shifted_partition_box hx c g _ _ hp2)
      $ fx fun g ↦ rename_shifted_digit_box D c hβ g _ _ hp2).2 ?_
    convert shifted_partition_box_ray_equiv D c hβ hp hx tendsto_of_approximation hp2 using 2
    funext β
    fin_cases β <;> rfl
  · exact (frame_ray_distance_eq_single hU ⟨0, by omega⟩ ((shiftedProjection_equivariant hx c).idempotent_fixes_image u0)
      $ (weighted_digit_filtration_regular fun i ↦ (IsDigitWeight.const c).min (hβ i).1).eqv.idempotent_fixes_image u0).ge

end
open SuccessorBasisFiltrations LiftBasisCoordinates
variable {p : ℕ} [Fact p.Prime]

section DigitFiltrationModel
theorem linear_independent_of_covector_separates {d d' : DigitVector p} {φ : DigitCovector p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] :=
  LinearIndependent.pair_iff.2 fun s t e ↦ by
    have := congrArg φ e
    simp at this
    simp_all
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
  (hγ' : IsDigitWeight p γ') {d d' : DigitVector p} {φ φ' : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ')
include hγ hγ' hφ hφ'
theorem box_pair_exchange_identity (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.IsDigitOrthogonal k)
    (hk' : B.IsDigitOrthogonal k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := by aesop
  have o := B.opposite_pairs hγ' hφ' h₂
  have K := (is_fiber_cone_of_opposite_pair B.total_valuation_eq_total_mass o).cone
  have hVectorComponentCompatibility := (o.is_split_along_iff_pairing_sum_zero _).2 $ by
    rw [B.pairing_F_F_eq_zero_of_independent hγ hγ' $ linear_independent_of_covector_separates hd h₃ h₂, B.pairing_F_H_eq_zero_of_annihilates hγ hγ' hφ' hd h₃, add_zero]
  have supportBits := (hk.filtrationEntropyProfile hγ').2.2 d' φ' hφ' h₂
  have hRightDigitOrthogonalFlat := (hk'.filtrationEntropyProfile hγ').2.2 d' φ' hφ' h₂
  rw [← o.box_assoc_of_split_along (K.box _ supportBits _ hVectorComponentCompatibility) hRightDigitOrthogonalFlat, cone_box_comm (k ⊞₂ _) k', ← (B.opposite_pairs hγ hφ h₁).box_assoc_of_split_along
    ((hk'.filtrationEntropyProfile hγ).2.2 d φ hφ h₁) $ (hk.filtrationEntropyProfile hγ).2.2 d φ hφ h₁, cone_box_comm k' k,
    o.box_assoc_of_split_along (K.box _ supportBits _ hRightDigitOrthogonalFlat) hVectorComponentCompatibility]
/-- The squared integral of a common lower weight bounds the pairing against the convolution on the second vector and the vector sum. -/
theorem digit_inf_norm_sq_le_shear_pairing (hd2 : IsDigitWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ conePairing (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.subtractProfiles hd2.1
  have hb := hγ'.subtractProfiles hd2.1
  have hd : d ≠ 0 := by aesop
  have li := linear_independent_of_covector_separates hd h₃ (show φ' d' ≠ 0 by simp_all)
  have hDigitAndSumIndependent := linear_independent_of_covector_separates (d' := d + d') hd h₃ $ by simp [h₃, h₄]
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_reindex_sumSumSumComm ![d + d', d'] ![φ, φ' - φ] (fun α ↦ by
    fin_cases α
    · simp_all
    · refine ⟨fun e ↦ by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp_all) fun α β ↦ by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m0 : ∀ ε, IsDigitWeight p ε → B.F ε (d + d') ∈ 𝒦 := by simp_all
  have m1 : ∀ ε, IsDigitWeight p ε → B.F ε d' ∈ 𝒦 := by simp_all
  rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.F_add_weight_eq_box hd2 ha (show d' ≠ 0 from li.ne_zero 1),
    B.F_add_weight_eq_box hd2 hb (show d + d' ≠ 0 from hDigitAndSumIndependent.ne_zero 1),
    flat.box_translate_swap_middle (m1 δ hd2) (m1 _ ha) (m0 δ hd2) $ m0 _ hb, cone_box_comm $ B.F δ d',
    B.vector_basis_shear_box hd2 li]
  refine le_trans ?_ ((add_le_add (pairing_sum_le_pairing_box _ _ _) $ pairing_sum_le_pairing_box _ _ _).trans $ pairing_sum_le_pairing_box _ _ _)
  rw [B.vector_pairing_eq_basis_pairing hd2 hd2 hd, B.pairing_F_F_eq_zero_of_independent hd2 hd2 li, B.pairing_F_F_eq_zero_of_independent hd2 ha li, B.pairing_F_F_eq_zero_of_independent hd2 hb hDigitAndSumIndependent]
  simp
end DigitFiltrationModel

variable {W : PrimeFiberFilteredSystem p} {j : ℕ}
theorem even_basis_sequence_joint_uniform : IsJointlyUniformDigitSequence fun m ↦ evalEvenResidueVector (residueBasisVector m : PrimePowerCoordinateModule p j) := fun _ _ _ i ↦ even_basis_family_uniform 1 i
/-- For a nonzero coordinate index, a finitary automorphism adds its basis vector to the first basis vector and fixes the added vector. -/
theorem exists_first_basis_shear {m : ℕ} (hm : m ≠ 0) :
    ∃ g : PrimePowerFinitaryAut p j, basisImage g 0 = residueBasisVector 0 + residueBasisVector m ∧ basisImage g m = residueBasisVector m := open Finsupp in by
  have e : (fun i ↦ reduceFinsuppModPrime (![residueBasisVector 0 + residueBasisVector m, residueBasisVector m] i : PrimePowerCoordinateModule p j)) =
      ![single 0 1 + single m 1, single m 1] := by
    funext i
    fin_cases i <;> simp [reduce_residue_vector_add, reduce_residue_basis_vector]
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame ![residueBasisVector 0 + residueBasisVector m, residueBasisVector m]
    (e ▸ linear_independent_of_covector_separates (φ := lapply m - lapply 0)
      (fun h ↦ by simpa [hm] using DFunLike.congr_fun h 0) (by simp_all)
      (by simp_all))
    ⟨![0, m], fun a b e ↦ by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  aesop
private theorem coordinate_span_eq_of_single_shear (g : PrimePowerFinitaryAut p j) {m : ℕ} (g01 : basisImage g 0 = residueBasisVector 0 + residueBasisVector m) (hMeasurableWitness : basisImage g m = residueBasisVector m) :
    Submodule.span (ZMod $ p ^ (j + 1)) (basisImage g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod $ p ^ (j + 1)) (basisImage 1 '' ({0, m} : Finset ℕ)) := open Set Submodule in by
  simp [Finset.coe_singleton, image_insert_eq, image_singleton, g01, hMeasurableWitness, identity_basis_image]
  refine span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem signed_basis_two_nonnegative_terms (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g a) ⊞₂ t • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g b) := open Finsupp in by
  rw [assembledFiltration, convolution_eq_box_of_support_pair hab, (even_basis_block_is_coordinate g a).top, (even_basis_block_is_coordinate g b).top]
  · simp [signed_filtration_of_nonneg, hab]
  · exact support_add.trans
      $ Finset.union_subset_union support_single_subset support_single_subset
  · simp_all [realizeFiltration]
private theorem box_eq_of_common_smul_increase {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k v : (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := by
    rw [cone_box_comm $ (c + δ) • w, ← DigitFiltrations.box_ray_shift_add, cone_box_comm $ c • v]
  simp_all
section
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
include h hG
theorem full_coord_eventually_shear_matched (g : PrimePowerFinitaryAut p j) (i : ℕ) (c : ℝ≥0) :
    IsEventuallyShearMatched G g (Finsupp.single i c) (c • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g i)) :=
  ((SuccessorFiltrationRealization.full_coord_eventually_shear_matched h hG g i).smul h hG c).congr h hG (congrArg _ $ by simp)
include hx hm
/-- The shifted convolution of a successor lift matches the two standard coordinates with their respective lift and shift weights. -/
theorem shifted_partition_box_shear_matched (hc : c ≠ 0) (le : c ≤ ϱ) :
    IsEventuallyShearMatched G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) $ evalEvenResidueVector $ residueBasisVector m) := open Finsupp in by
  obtain ⟨g, g0, hMeasurableWitness⟩ := exists_first_basis_shear (p := p) (j := j) hm
  have hu := (hx.lift_eventually_shear_matched h hG g m).box h hG $ full_coord_eventually_shear_matched h hG g 0 c
  rw [hMeasurableWitness, g0, show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _] at hu
  refine hu.congr h hG ?_
  have hb i : (single 0 (c : ℝ) + single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := by
    aesop
  have hShiftNonneg := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := constant_weight_models_eq_of_span_eq h hG g 1 _ _ (coordinate_span_eq_of_single_shear g g0 hMeasurableWitness) c _ _ hb hb
  rw [signed_basis_two_nonnegative_terms g (Ne.symm hm) hc hc, signed_basis_two_nonnegative_terms 1 (Ne.symm hm) hc hc, g0, hMeasurableWitness, identity_basis_image,
    identity_basis_image] at key
  rw [signed_basis_two_nonnegative_terms g hm hShiftNonneg hc, signed_basis_two_nonnegative_terms 1 hm hShiftNonneg hc, g0, hMeasurableWitness, identity_basis_image, identity_basis_image]
  exact box_eq_of_common_smul_increase le $ (cone_box_comm _ _).trans $ key.trans $ cone_box_comm _ _
/-- The graded shifted convolution splits into scaled lower coordinates, two top digit terms, and the graded tail complement. -/
theorem graded_target_shifted_partition_box (le : c ≤ ϱ) : O.gradedTarget (shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) $ evalEvenResidueVector $ residueBasisVector m) =
    ((ϱ • O.G' (residueBasisVector m) ⊞₂ c • O.G' (residueBasisVector 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ ↦ c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.gradedTarget (c • tailComplementFiltration D η l j (evalEvenResidueVector $ residueBasisVector 0 + residueBasisVector m)) := open Finsupp in by
  obtain ⟨g, g0, hMeasurableWitness⟩ := exists_first_basis_shear (p := p) (j := j) hm
  have b0 : reduceFinsuppModPrime (basisImage g 0) = single 0 1 + single m 1 := by
    simp [g0, reduce_residue_vector_add, reduce_residue_basis_vector]
  rw [← g0, show shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) (evalEvenResidueVector $ residueBasisVector m) = x (evalEvenResidueVector $ residueBasisVector m) ⊞₂ c • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g 0) by
    rw [shiftedPartitionBox, g0, show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _]]
  have hp := (show IsJointlyUniformDigitSequence fun l ↦ evalEvenResidueVector (basisImage g l) from fun _ _ _ i ↦ even_basis_family_uniform g i).commonRefinement hm.symm
  simp [hMeasurableWitness] at hp
  have hTransformedFirstInputUniform := locally_uniform_fst_of_pair hp
  have n0 := reduced_basis_image_ne_zero g 0
  have fix := (fixed_over_variable_is_closed_cone (X := W.M.F) $ evalEvenResidueVector $ basisImage g 0).1
  have hSuccessorLiftShearMatched := hx.lift_eventually_shear_matched h hG g m
  have U := SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG
  have i₁ := U g m
  rw [hMeasurableWitness] at hSuccessorLiftShearMatched i₁
  have hPrependLiftShearMatched : IsEventuallyShearMatched G g (single 0 (c : ℝ)) (c • prependDigitFiltration G (evalEvenResidueVector $ basisImage g 0)) :=
    (((O.successor_is_unit_weight_lift h hG).lift_eventually_shear_matched h hG g 0).smul h hG c).congr h hG $ congrArg _ $ by simp
  have A := (box_product_identities_of_indep (indep_of_joint_local_uniform hp) (((hG.successor_filtration_regular h).replication_bound _ hTransformedFirstInputUniform).smul c)
    (((hG.tail_complement_filtration_regular h).replication_bound _ hTransformedFirstInputUniform).smul c)
    (by rw [← smul_box_distrib, hG.prepend_box_tail_complement_eq_full h hTransformedFirstInputUniform]
        exact (partitionFiltration_replication_bound hTransformedFirstInputUniform.1).smul c)
    (fix.smul c _ $ (hG.successor_filtration_regular h).eqv.idempotent_fixes_image hTransformedFirstInputUniform) (fix.smul c _ $ (hG.tail_complement_filtration_regular h).eqv.idempotent_fixes_image hTransformedFirstInputUniform)
    (hx.is_equivariant_replication_family.eqv.idempotent_fixes_image $ locally_uniform_snd_of_pair hp) (fixed_over_variable_is_closed_cone _).1.zero).2.2
  rw [box_zero_right, box_zero_right, ← smul_box_distrib, hG.prepend_box_tail_complement_eq_full h hTransformedFirstInputUniform, cone_box_comm $ c • prependDigitFiltration G (evalEvenResidueVector $ basisImage g 0),
    cone_box_comm $ c • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g 0)] at A
  have hV := lifted_basis_sum_eq_of_span_eq h hG g 1 {0, m} {0, m} (coordinate_span_eq_of_single_shear g g0 hMeasurableWitness)
  simp [basisFiltrationSum, FiniteDigitModels.convolution_pair_of_ne $ Ne.symm hm, hMeasurableWitness, identity_basis_image] at hV
  have hGradedBoxExpansion := (O.embedding_box_on_matched_closure h hG hSuccessorLiftShearMatched.stepBoxUnion_mem_sublattice hPrependLiftShearMatched.stepBoxUnion_mem_sublattice).trans $ by
    rw [hx.embed_lift_eval_eq_up_box_line h hG $ reduced_standard_basis_ne_zero m, reduce_residue_basis_vector,
      ((O.successor_is_unit_weight_lift h hG).smul h hG c).embed_lift_eval_eq_up_box_line h hG n0, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ ↦ c from funext fun _ ↦ by simp, b0]
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone
  refine (congrArg O.gradedTarget A.symm).trans $ (O.T.embedding_isometric_and_box_of_add ?_).2.trans ?_
  · filter_upwards [hSuccessorLiftShearMatched.box h hG $ full_coord_eventually_shear_matched h hG g 0 c, hSuccessorLiftShearMatched.box h hG hPrependLiftShearMatched, eventually_base_pairing_tail_zero h hG g 0]
      with n e1 e21 e3
    rw [A, e1.2, ← e21.2, cone_pairing_smul_right, e3, mul_zero, add_zero]
  exact congrArg (· ⊞₂ _) $ hGradedBoxExpansion.trans $ (box_pair_exchange_identity O.Z hx.filtrationEntropyProfile (.const c) (coordinate_functional_admissible m)
    (coordinate_functional_admissible 0) (d := single m 1) (d' := single 0 1 + single m 1)
    (by simp) (by simp_all) (by simp_all) (cone.smul ϱ _ $ O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero m)
    $ cone.smul c _ $ O.lifted_vector_is_negligible h hG n0).trans $ congrArg (· ⊞₂ _)
    $ box_eq_of_common_smul_increase (w := O.G' $ residueBasisVector m) (a := O.G' $ basisImage g 0) (b := O.G' $ residueBasisVector 0)
      le $ (smul_box_distrib c _ _).symm.trans $ (congrArg (c • ·)
      $ (O.embedding_box_on_matched_closure h hG i₁.stepBoxUnion_mem_sublattice (U g 0).stepBoxUnion_mem_sublattice).symm.trans $ (congrArg O.gradedTarget
        $ (cone_box_comm _ _).trans $ hV.trans $ cone_box_comm _ _).trans
        $ O.embedding_box_on_matched_closure h hG (U 1 m).stepBoxUnion_mem_sublattice (U 1 0).stepBoxUnion_mem_sublattice).trans
      $ smul_box_distrib c _ _
omit hx hm in
theorem graded_residue_basis_norm_sq (m : ℕ) : radialNorm (O.G' $ residueBasisVector m) ^ 2 = j * windowLogWidth η := by
  rw [← cone_pairing_self]
  exact O.embedded_lift_self_pairing h hG 1 m
theorem eventually_le_rank_bound (le : c ≤ ϱ) :
    c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ ↦ c) ⊓ β) μ * ((fun _ ↦ c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      conePairing (O.gradedTarget $ shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) $ evalEvenResidueVector $ residueBasisVector m)
        (c • O.G' (residueBasisVector 0) ⊞₂ O.Z.F ((fun _ ↦ c) ⊓ β) (Finsupp.single 0 1)) := open Finsupp in by
  have hd1 := (IsDigitWeight.const (p := p) c).min hx.filtrationEntropyProfile.1
  have hEvenBasisPairUniform := (even_basis_sequence_joint_uniform (p := p) (j := j)).commonRefinement hm.symm
  have hDualCompSum : IsLocallyUniform (commonRefinement (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) $ evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j)) := by
    rw [show evalEvenResidueVector (residueBasisVector 0 + residueBasisVector m : PrimePowerCoordinateModule p j) = _ from hom_eval_add evenIndexEmbedding _ _]
    exact joint_uniform_add_keep_second hEvenBasisPairUniform
  have hScaledLiftEquivariant := (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family
  have residueIndexFintype := (fixed_over_variable_is_closed_cone _).1.smul c _ $ (hG.tail_complement_filtration_regular h).eqv.idempotent_fixes_image $ locally_uniform_snd_of_pair hDualCompSum
  have k0 := O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero 0
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone
  have hWindowTargetPairingBound := pairing_sum_le_pairing_box (O.G' $ residueBasisVector 0) (ϱ • O.G' (residueBasisVector m)) $ c • O.G' (residueBasisVector 0)
  rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_self, graded_residue_basis_norm_sq h hG] at hWindowTargetPairingBound
  have hGradedDigitPairingLower := pairing_sum_le_pairing_box (O.G' $ residueBasisVector 0) (O.Z.F β $ single m 1)
    $ O.Z.F (fun _ ↦ c) $ single 0 1 + single m 1
  rw [(k0.filtrationEntropyProfile hx.filtrationEntropyProfile).1 _ $ by simp, (k0.filtrationEntropyProfile $ .const c).1 _ fun e ↦ by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at hGradedDigitPairingLower
  have hShearSupportOrPairing := mul_nonneg ϱ.coe_nonneg $ (FiniteDigitModels.lifted_digit_pairing_eq_zero h hG hEvenBasisPairUniform).ge.trans $ O.pairing_le_embedding_pairing _ _
  have hIndependentPairingControl := (pairing_eq_zero_of_indep (indep_of_joint_local_uniform hDualCompSum) (hScaledLiftEquivariant.replication_bound _ $ locally_uniform_fst_of_pair hDualCompSum) (hScaledLiftEquivariant.eqv.idempotent_fixes_image $ locally_uniform_fst_of_pair hDualCompSum)
    residueIndexFintype).ge.trans $ O.pairing_le_embedding_pairing _ _
  have hGradedBoxCompatibility := ((cone.box _ (cone.smul ϱ _ $ O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero m) _
    $ cone.smul c _ k0).filtrationEntropyProfile hd1).1 (single 0 1) $ by simp
  rw [cone_pairing_comm] at hGradedBoxCompatibility
  have hShearedDigitPairingLower := digit_inf_norm_sq_le_shear_pairing O.Z hx.filtrationEntropyProfile (.const c) (coordinate_functional_admissible 0) (coordinate_functional_admissible m) hd1
    inf_le_right inf_le_left (d := single 0 1) (d' := single m 1) (by simp)
    (by simp_all) (by simp_all) $ by simp
  have hSuccessorBoxPairingLower := O.sum_pairing_le_pairing h hG hd1 (residueIndexFintype.mono (Z' := restrictDigitCoordinates $ prefixDigitCoordinates _ evenIndexEmbedding _) fun _ _ e ↦
    digit_linear_form_depends_on_prefix evenIndexEmbedding (Finset.subset_range_sup_succ _) fun n hn ↦ congrFun e ⟨n, hn⟩)
    (by simp : (single 0 1 : DigitVector p) ≠ 0)
  rw [graded_target_shifted_partition_box h hG hx hm le]
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_smul_right, cone_pairing_comm _ $ O.G' _, cone_pairing_comm _ $ O.Z.F _ _, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (pairing_sum_le_pairing_box _ _ _) le_rfl).trans $ pairing_sum_le_pairing_box _ _ _) <;> linarith
end
variable {η l : ℝ}

theorem successor_digit_weight_eq_ite {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ truncateAtLevel η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    successorDigitWeight η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - windowIndicator η l μ) = 0 ∧ γ μ * windowIndicator η l μ = γ μ := by
    by_cases hμ : μ ∈ truncateAtLevel η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    simp_all
  unfold successorDigitWeight
  aesop
theorem const_inf_successor_digit_weight {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ truncateAtLevel η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ ↦ c) ⊓ successorDigitWeight η l j ϱ γ = successorDigitWeight η l j c ((fun _ ↦ c) ⊓ γ) := open Set in by
  funext i μ
  show c ⊓ successorDigitWeight η l j ϱ γ i μ = _
  rw [successor_digit_weight_eq_ite hγ, successor_digit_weight_eq_ite fun μ hμ ↦ by simp_all]
  split_ifs <;> by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, indicator_of_mem, indicator_of_notMem, hμ, le]
/-- The squared log measure error of the capped scaled bump from the weighted indicator is at most the squared window center divided by the scale. -/
theorem capped_scaled_bump_l2_error (h : FlatLocus p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ ↦ l.toNNReal) ⊓ ρ • windowBump η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logDigitMeasure p
      ≤ l ^ 2 / ρ := open Set in by
  have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
  have hw : MeasurableSet (truncateAtLevel η l) := measurableSet_Ioo
  calc _ = ∫ μ in truncateAtLevel η l, (max (l - ρ * windowBump η l μ) 0) ^ 2 ∂logDigitMeasure p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ truncateAtLevel η l
        · simp [indicator_of_mem hμ, windowIndicator]
          grind
        · have hq1 : windowBump η l μ = 0 := by
            by_contra hSideCondition
            exact hμ $ (h.bump_le_and_pos_iff_mem μ).2.1 $ pos_iff_ne_zero.2 hSideCondition
          simp [indicator_of_notMem hμ, windowIndicator, hq1]
    _ ≤ _ := h.integral_bump_shortfall_sq_le $ by simp_all
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
/-- A positive shift scalar bounded by the lower lift weight produces a lift with the top weight capped at that scalar. -/
theorem lift_shifted_projection_capped (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ truncateAtLevel η l, β μ = 0) :
    O.Lift c ((fun _ ↦ c) ⊓ β) (shiftedProjection W c x) := by
  have hp : 3 ≤ p := by have := h.seven_le_prime
                        omega
  have hd1 : IsDigitWeight p ((fun _ ↦ c) ⊓ β) := (IsDigitWeight.const c).min hx.filtrationEntropyProfile.1
  have h0 : IsLocallyUniform (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) := eval_even_vector_uniform_of_reduction_ne $ reduced_standard_basis_ne_zero 0
  have hm := shiftedProjection_equivariant hx.is_equivariant_replication_family.eqv c
  set Q := shiftedProjection W c x (evalEvenResidueVector $ residueBasisVector 0) with hQ
  set ξ := c • O.G' (residueBasisVector 0) ⊞₂ O.Z.F ((fun _ ↦ c) ⊓ β) (Finsupp.single 0 1)
  have mul_eq_zero_of_ne : conePairing (O.G' $ residueBasisVector 0) (O.Z.F ((fun _ ↦ c) ⊓ β) $ Finsupp.single 0 1) = 0 :=
    ((O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero 0).filtrationEntropyProfile hd1).1 _ $ by simp
  have hNormLimit : radialNorm ξ ^ 2 =
      c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ ↦ c) ⊓ β) μ * ((fun _ ↦ c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [radial_norm_sq_box, cone_pairing_smul_left, mul_eq_zero_of_ne, radial_norm_smul, mul_pow, graded_residue_basis_norm_sq h hG, ← cone_pairing_self,
      O.Z.vector_pairing_eq_basis_pairing hd1 hd1 $ by simp]
    ring
  have up := isSplitSurjective_fromRows_left D c (successor_digit_weight_admissible hx.filtrationEntropyProfile) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ ↦ by
      rw [successor_digit_weight_eq_ite supp]
      split_ifs <;> by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, hμ, hβ]) hx.is_equivariant_replication_family.eqv hx.tendsto_of_approximation even_basis_sequence_joint_uniform
  rw [const_inf_successor_digit_weight supp le, ← hQ, ← degreeDefect, ← cone_pairing_self $ degreeDefect .., successor_digit_pairing h hd1 hd1 h0,
    ← O.slopeMeasure h hG, ← hNormLimit] at up
  have lim := even_basis_sequence_joint_uniform.tendsto_shifted_projection_barycenter hx.is_equivariant_replication_family.eqv c
  have mem i : shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) (evalEvenResidueVector $ residueBasisVector $ i + 1) ∈ shearMatchedClosure G 1 :=
    subset_closure ⟨_, shifted_partition_box_shear_matched h hG hx i.succ_ne_zero hc le⟩
  have cone := shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)
  have hBarycentersMemShearClosure N := (uniform_barycenter_properties _ N).2.2.2 _ (cone.1.is_nonempty_closed_geodesic_convex cone.2) fun i _ ↦ mem i
  have limitMatchingWitness := cone.2.mem_of_tendsto lim $ .of_forall hBarycentersMemShearClosure
  have low : radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget Q) ξ := by
    refine FiniteDigitModels.pairing_lower_bound_of_tendsto (tendsto_iff_dist_tendsto_zero.2
      $ (tendsto_iff_dist_tendsto_zero.1 lim).congr fun N ↦ (embedding_preserves_matched_geometry h hG O.T (hBarycentersMemShearClosure N) limitMatchingWitness).1.symm) fun N ↦ ?_
    simp [embedding_preserves_matched_averages h hG O.T mem]
    exact FiniteDigitModels.pairing_lower_bound_barycenter (fun i ↦ hNormLimit.trans_le $ eventually_le_rank_bound h hG hx i.succ_ne_zero le) N
  have hShiftLimitNormPreserved : radialNorm (O.gradedTarget Q) = radialNorm Q := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ Q 0).2
  have invariantWeight := eq_of_norm_sq_sum_le_pairing ((sq_le_sq₀ (radial_norm_nonneg _) $ radial_norm_nonneg _).1
    (by rw [hShiftLimitNormPreserved]
        nlinarith)) low
  rw [← hShiftLimitNormPreserved, invariantWeight, add_le_iff_nonpos_right] at up
  have hShiftLimitRayEquiv := (pow_eq_zero_iff two_ne_zero).1 $ le_antisymm up $ sq_nonneg _
  have hLimitModelEquiv L (hL : IsLocallyUniform L) :
      IsReductionCompatible (truncationSumFiltration W (j + 1) L) (shiftedProjection W c x L) (degreeDefect D η l j c ((fun _ ↦ c) ⊓ β) L) := by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq h0 hL
    rw [← truncation_sum_equivariant _ g _ h0, ← hm g _ h0, degreeDefect, ← (weighted_digit_filtration_regular $ successor_digit_weight_admissible hd1).eqv g _ h0, IsReductionCompatible,
      common_ray_distance_rename_digits]
    simpa
  have l_sq_le_budget := O.up_is_zero_weight_lift h hG
  refine ⟨hd1, ⟨hm, fun L hL ↦ ?_⟩, shiftedProjection_le_scaled_partition hx.is_equivariant_replication_family.eqv c, fun L hL ↦ ?_, invariantWeight, hLimitModelEquiv⟩
  · simpa using ((hLimitModelEquiv L hL).zmodBaseDigit hL hp $ successor_digit_weight_admissible hd1).1 0
  · obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq h0 hL
    rw [← hm g _ h0, ← l_sq_le_budget.is_equivariant_replication_family.eqv g _ h0, pairing_smul_eq]
    refine (embedding_preserves_matched_geometry h hG O.T limitMatchingWitness $ subset_closure ⟨_, l_sq_le_budget.lift_eventually_shear_matched h hG 1 0⟩).2.2.symm.trans ?_
    rw [← SuccessorFiltrationRealization.gradedTarget, invariantWeight, cone_pairing_comm]
    exact (pairing_box_left_smul_self (O.G' $ residueBasisVector 0) _ c).trans $ by rw [mul_eq_zero_of_ne, graded_residue_basis_norm_sq h hG, add_zero]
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
  have hR : l ≤ (windowUpperNNReal η l : ℝ) := (show l ≤ windowUpperEndpoint η l by unfold windowUpperEndpoint
                                                                                    nlinarith [h.width_pos]).trans $ Real.le_coe_toNNReal _
  refine ShiftedDigitProjections.lift_shifted_projection_capped h hG (hq.smul h hG ρ) (by simp_all) ?_ (fun μ ↦ ?_)
    fun μ hμ ↦ ?_
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  · exact mul_le_mul_of_nonneg_left
      (by nlinarith [(h.bump_le_and_pos_iff_mem μ).1, h.width_lt_one_quarter, h.width_pos]) bot_le
  · simp [nonpos_iff_eq_zero.1 $ not_lt.1 fun e ↦ hμ $ (h.bump_le_and_pos_iff_mem μ).2.1 e]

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

theorem exists_filtration_representation (h : FlatLocus p η l) : Nonempty (IsFiniteStepPresentation D η l) := open Set in by
  have H j G (hG : IsDiscriminantCoprimePrime D η l j G) : ∃ G' q, IsDiscriminantCoprimePrime D η l (j + 1) G' ∧ IsWindowSuccessorStep D η l G G' q := by
    obtain ⟨O⟩ := nonempty_successor_realization h hG
    obtain ⟨q, hq, -⟩ := O.exists_window_bump_lift_from_test h hG MeasurableSet.univ (subset_univ _) $ by
      simpa [Pi.smul_def] using (O.successor_is_unit_weight_lift h hG).smul h hG l.toNNReal
    have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
    set φ : ℕ → ℝ → ℝ≥0 := fun n ↦ (fun _ ↦ l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • windowBump η l
    have lim (n : ℕ) : O.Lift 1 (l.toNNReal⁻¹ • φ n)
        fun E ↦ l.toNNReal⁻¹ • shiftedProjection W l.toNNReal (fun E ↦ ((n : ℝ≥0) + 1) • q E) E := by
      have := (O.lift_scaled_bump_shifted_projection h hG hq (ρ := (n : ℝ≥0) + 1) $ by simp).smul h hG l.toNNReal⁻¹
      aesop
    refine (SuccessorFiltrationRealization.exists_lift_of_weight_l2_limit h hG lim (isDigitWeight_windowIndicator η l) $ squeeze_zero (fun n ↦ integral_nonneg fun μ ↦ sq_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat).elim fun G' hG' ↦ ?_
    · have eq μ : (((l.toNNReal⁻¹ • φ n) μ : ℝ) - windowIndicator η l μ) ^ 2 =
          l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 := by
        simp [Real.coe_toNNReal _ hl.le]
        field_simp
      simp only [eq, integral_const_mul]
      calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left (ShiftedDigitProjections.capped_scaled_bump_l2_error h $ by simp) (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by push_cast
                                    field_simp
    refine ⟨G', q, ⟨hG'.is_equivariant_replication_family, fun β E hE ↦ hG'.toActionUnit h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ ↦ le_rfl,
      fun E hE ↦ ?_, fun E hE ↦ ?_, ?_⟩, O, hG', hq, fun ρ hρ L hL ↦ ?_⟩
    · have e : degreeDefect D η l j 1 (windowIndicator η l) E = windowDigitFiltration D η l (j + 1) E := by
        refine finset_box_fold_congr_on fun i hi ↦ congrArg (D.specialFiberSingleDigitFiltration · _) ?_
        funext μ
        rw [ShiftedDigitProjections.successor_digit_weight_eq_ite (γ := windowIndicator η l) fun μ hμ ↦ indicator_of_notMem hμ _]
        grind
      exact e ▸ hG'.tendsto_of_approximation E hE
    · rw [hG'.totalValuation h hG hE, h.integrals_window_indicator_moments.1]
      push_cast
      ring
    · exact hG.next_up_le_prepend_of_between h hG'.is_equivariant_replication_family (by simpa using hG'.le)
        (by simpa using (O.scaled_up_is_zero_weight_lift h hG 1).mono h hG hG' le_rfl fun _ _ ↦ bot_le)
        $ hG'.mono h hG (O.successor_is_unit_weight_lift h hG) le_rfl fun μ _ ↦ indicator_le (fun _ _ ↦ le_rfl) μ
    · have a := O.lift_scaled_bump_shifted_projection h hG hq hρ
      have b : O.Lift l.toNNReal (l.toNNReal • windowIndicator η l) fun E ↦ l.toNNReal • G' E := by simpa using hG'.smul h hG l.toNNReal
      rw [a.dist_eq_scaled_dist h hG b hL]
      exact (LiftBasisCoordinates.successor_model_dist_sq_eq_l2 a.filtrationEntropyProfile b.filtrationEntropyProfile hL h).le.trans $ ShiftedDigitProjections.capped_scaled_bump_l2_error h hρ
  choose hParallelToFirstPair q hg hs using H
  let T j : {G : PrimePowerFiltration W j // IsDiscriminantCoprimePrime D η l j G} :=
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
  exact locally_uniform_pair_iff.2 ⟨lower_truncation_uniform h h1, lower_truncation_uniform h' h2,
    h3.mono (fun _ _ ↦ congrArg $ reducedSubspaceHom p i) fun _ _ ↦ congrArg $ reducedSubspaceHom p j⟩

variable {x y : PrimePowerFiltration W j}

theorem lift_lift_eq_lift (h : i ≤ j) (h' : j ≤ n) (x : PrimePowerFiltration W i) : (x.up j).up n = x.up n :=
  funext fun _ ↦ congrArg x (funext fun _ ↦ zmod_truncate_truncate h h' _)

theorem lift_prime_power_equivariant (h : j ≤ n) (hx : IsEquivariantReplicationFamily x) : IsEquivariantReplicationFamily (x.up n) :=
  ⟨hx.eqv.comp $ equal_fiber_sizes_truncate h, fun _ hE ↦ hx.replication_bound _ $ lower_truncation_uniform h hE⟩

theorem lift_prime_power_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE ↦
  (congrArg (x · ⊞₂ _) (funext fun _ ↦ zmod_truncate_add h _ _)).trans $ le _ _ $ joint_uniform_reduce_prime_power_pair h h hE

theorem lift_prime_power_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := is_unit_truncate_prime_power h β.isUnit
  exact (congrArg x (funext fun _ ↦ by simp [zmod_truncate_mul h, hu])).trans $ hx u _ $ lower_truncation_uniform h hE

/-- A prime shear convolution identity at a lower modulus persists upon lifting both filtration families. -/
theorem lift_prime_shear_box_eq (h : j ≤ n)
    (hx : ∀ L L', IsLocallyUniform (commonRefinement L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : IsLocallyUniform (commonRefinement E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' :=
  (congrArg (x · ⊞₂ _) (funext fun _ ↦ by simp [zmod_truncate_add h, zmod_truncate_mul h, zmod_truncate_eq_cast_hom h])).trans (hx _ _ $ joint_uniform_reduce_prime_power_pair h h hE)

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
      indexedStep q (fun E => windowUpperNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open FiniteDigitModels in by
  obtain ⟨q', hq', e⟩ := O.exists_window_bump_lift_from_test h hG hS hA hx
  refine ⟨by simpa using (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (three_point_card h).ge
    $ six_not_mem_projective_test_nodes h).2 0, ?_⟩
  rw [e E₁ E₂ hE, indexedStep, indexedStep, hq'.eq_of_same_limit_data h hG hq (ae_eq_refl _) (projective_pair_uniform_and_equivalent hE _).1.joint_uniform_fst]
end PrimePowerLiftAssembly
end DigitFiltrations
end Shukta
end
end
end
end

section
@[expose] public section

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone NNReal PrimePowerFiltration PrimePowerLiftAssembly

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

def spliceConfig {n} (x y : PrimePowerFiltration W n) (α : ℝ≥0) : PrimePowerFiltration W n := fun E ↦ (1 - α) • x E ⊞₂ α • y E

abbrev PrimePowerFiltration.mul {n} (c : ℝ≥0) (x : PrimePowerFiltration W n) : PrimePowerFiltration W n := c • x

/-- Bundles the lifted prime power levels, prepended digit families, bump lifts, and their uniform estimates at a fixed ambient size. -/
structure FiniteFiltrationAssembly (D : SingleDigitFiltrationSystem W) (n : ℕ) (η l : ℝ) where
  G : ℕ → PrimePowerFiltration W n
  f : ℕ → PrimePowerFiltration W n
  q : ℕ → PrimePowerFiltration W n
  lifted_level_zero : ∀ E, G 0 E = 0
  lifted_filtration_regular : ∀ j ≤ n, IsEquivariantReplicationFamily (G j)
  lifted_level_congr_mod : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  lifted_level_unit_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → G j (fun ω ↦ β * E ω) = G j E
  lifted_levels_monotone : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  lifted_level_le_partition : ∀ j ≤ n, Le (G j) (kernelPartitionFiltration W)
  lifted_level_pairing_and_norm : ∀ j ≤ n, ∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G j E) = j * windowLogWidth η ∧ radialNorm (G j E) ^ 2 = j * windowLogWidth η
  lifted_level_ray_equiv_weighted : ∀ j ≤ n, ∀ E, IsLocallyUniform E →
    IsReductionCompatible (truncationSumFiltration W n E) (G j E) (weightedDigitFiltration D n (fun i ↦ if i < j then windowIndicator η l else 0) E)
  lifted_level_prime_shear_box : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    G (j + 1) (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  successor_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (f j)
  prepend_digit_le_full : ∀ j < n, Le (f j) (kernelPartitionFiltration W)
  prepend_digit_norm_sq : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (f j E) ^ 2 = Real.log p + j * windowLogWidth η
  prepend_digit_congr_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  prepend_digit_flat : ∀ j < n, Le (f j) (f j)
  prepend_digit_box_prime_shear : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') → f j (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  successor_level_le_prepend : ∀ j < n, Le (G (j + 1)) (f j)
  bump_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (q j)
  bump_filtration_congr_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  bump_filtration_unit_invariant : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → q j (fun ω ↦ β * E ω) = q j E
  bump_filtration_flat : ∀ j < n, Le (q j) (q j)
  bump_filtration_le_scaled_partition : ∀ j < n, Le (q j) fun E ↦ windowUpperNNReal η l • kernelPartitionFiltration W E
  bump_filtration_norm_le : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (q j E) ≤ 2 * l * √(n + 1)
  bump_filtration_prime_shear_box : ∀ j < n, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    q j (fun ω ↦ L ω + p * L' ω) ⊞₂ windowUpperNNReal η l • G j L' = q j L ⊞₂ windowUpperNNReal η l • G j L'
  splice_regular_and_order_bounds : ∀ j < n, ∀ α ≤ 1, IsEquivariantReplicationFamily (spliceConfig (G j) (G (j + 1)) α) ∧ Le (spliceConfig (G j) (G (j + 1)) α) (kernelPartitionFiltration W) ∧
    Le (G j) (spliceConfig (G j) (G (j + 1)) α)
  splice_pairing_eq_level_add_product : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, IsLocallyUniform E →
    conePairing (spliceConfig (G j) (G (j + 1)) α E) (spliceConfig (G j) (G (j + 1)) α' E) = (j + α * α') * windowLogWidth η
  splice_prime_shear_box : ∀ j < n, ∀ α ≤ 1, ∀ L L', IsLocallyUniform (commonRefinement L L') →
    spliceConfig (G j) (G (j + 1)) α (fun ω ↦ L ω + p * L' ω) ⊞₂ G j L' = spliceConfig (G j) (G (j + 1)) α L ⊞₂ G j L'
  finite_digit_box_gaussian_moments : ∀ j < n, ∀ α ≤ 1, ∀ E E', IsLocallyUniform (commonRefinement E E') → HasGaussianEvenMomentBounds (spliceConfig (G j) (G (j + 1)) α E) ∧ HasGaussianEvenMomentBounds (q j E) ∧
    HasGaussianEvenMomentBounds (spliceConfig (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasGaussianEvenMomentBounds (q j E ⊞₂ windowUpperNNReal η l • G j E')
  test_kernel_additive_nonpositive_cut : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
    let X := indexedStep (mul l.toNNReal x) (mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : DigitSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (commonRefinement E₁ E₂) Z → (∀ v ∈ C, IsFixedOverVariable Z (y v)) →
      realPlaceFourierKernel p C (fun v ↦ X v ⊞₂ y v) s = realPlaceFourierKernel p C X s ⊞₂ realPlaceFourierKernel p C y s) ∧
    IsNonpositiveOnFixedPoints (realPlaceFourierKernel p (projectiveTestNodes p) X (6 : ZMod p)) ∧
    restrictToDigitInterval W (thetaSeries η l) (realPlaceFourierKernel p (projectiveTestNodes p) X (6 : ZMod p)) = indexedStep (q j) (mul (windowUpperNNReal η l) (G j)) E₁ E₂ (6 : ZMod p)
  bump_shift_regular_and_dist_le : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → IsEquivariantReplicationFamily (shiftedProjection W l.toNNReal (mul ρ (q j))) ∧ ∀ E, IsLocallyUniform E →
    dist (shiftedProjection W l.toNNReal (mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  proj_prime_shift_eq_prepend : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : DigitSampleSpace → ZMod (p ^ n), IsLocallyUniform (commonRefinement E E') →
    projFixedOverVariable E (c • kernelPartitionFiltration W (fun ω ↦ E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  splice_fourier_kernel_estimates : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsLocallyUniform (commonRefinement E₁ E₂) →
    2 * Real.exp (windowLogWidth η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v ↦ c • indexedStep (spliceConfig (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    radialNorm (realPlaceFourierKernel p C x s) ^ 2 = C.card ^ 2 * radialNorm (x s) ^ 2 - 2 * C.card * α * lo η l * (windowUpperEndpoint η l - lo η l) +
      (windowUpperEndpoint η l ^ 2 - lo η l ^ 2) ∧
    dist (realPlaceFourierKernel p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = windowUpperEndpoint η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • realPlaceFourierKernel p C x s)
      (indexedStep (spliceConfig (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (spliceConfig (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowLogWidth η) / C.card
  bump_fourier_dist_le : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, IsLocallyUniform (commonRefinement E₁ E₂) → 3 ≤ C.card →
    let Φ := indexedStep (q j) (mul (windowUpperNNReal η l) (G j)) E₁ E₂
    dist (realPlaceFourierKernel p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowLogWidth η)

private theorem IsFiniteStepPresentation.lift_prime_power_mono [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) (T : IsFiniteStepPresentation D η l) {n j j'}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction hj with
  | refl => exact PrimePowerLiftAssembly.lift_prime_power_mono hn (T.good j).flat
  | @step i hji ih =>
    have hi := Nat.le_of_succ_le hn
    have regular {k} (hk : k ≤ n) := lift_prime_power_equivariant hk (T.good k).is_equivariant_replication_family
    rcases T.step i with ⟨O, hG', -⟩
    apply Le.trans (regular (Nat.le_trans hji hi)).eqv (regular hi) (regular hn).eqv (ih hi)
    rw [← lift_lift_eq_lift i.le_succ hn]
    apply PrimePowerLiftAssembly.lift_prime_power_mono hn
    apply (O.up_is_zero_weight_lift h (T.good i)).mono h (T.good i) hG' le_rfl
    simp

namespace PrimePowerLiftAssembly

variable {j n : ℕ} [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ}
  {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G}
  (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) (hj : j + 1 ≤ n)
  {x : PrimePowerFiltration W (j + 1)} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

include h hG hj

/-- A successor lift convolved with its scaled lower companion absorbs a prime shear after lifting to a larger modulus. -/
private theorem lifted_successor_prime_shear_box {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    x.up n (fun ω ↦ E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← lift_lift_eq_lift j.le_succ hj]
  exact lift_prime_shear_box_eq (y := ϱ • G.up j.succ) hj (fun _ _ ↦ hx.shift h hG le_rfl) hE

end PrimePowerLiftAssembly

end Shukta.DigitFiltrations
end
end
end

section
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.WeightedDigitAssembly
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}


theorem isDigitWeight_zero : IsDigitWeight p 0 := IsDigitWeight.const 0
theorem isDigitWeight_one : IsDigitWeight p 1 := IsDigitWeight.const 1
theorem is_digit_weight_finset_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0}
    (h : ∀ i ∈ s, IsDigitWeight p (γ i)) :
    IsDigitWeight p (∑ i ∈ s, γ i) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ => IsDigitWeight.add) isDigitWeight_zero h
theorem uniform_full_digit_tuple {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α => E α ω) : IsLocallyUniform fun ω (q : σ × Fin n) => zmodBaseDigit p q.2 (E q.1 ω) :=
  hE.comp (equal_fiber_sizes_of_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (bijective_prime_power_digit_expansion n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
/-- Collects the filtrations obtained from one residue input using admissible weights at every digit. -/
def weightedDigitFiltrationSet (E : DigitSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, IsDigitWeight p (γ i)) ∧ y = weightedDigitFiltration D n γ E}

theorem weighted_digits_eq_of_eq_on_interval {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : DigitSampleSpace → ZMod (p ^ n)) :
    weightedDigitFiltration D n γ E = weightedDigitFiltration D n γ' E :=
  finset_box_fold_congr_on fun i hi => by simp_all
variable [W.IsDense] {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
include hE
theorem weighted_digit_filtration_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) (c : ℝ≥0) :
    weightedDigitFiltration D n (c • γ) E = c • weightedDigitFiltration D n γ E :=
  (weighted_digits_add_smul_pairing h h c hE).2.1
theorem weighted_digit_filtration_zero : weightedDigitFiltration D n 0 E = 0 := by
  simpa using weighted_digit_filtration_smul (D := D) hE (fun _ => isDigitWeight_zero) 0
theorem weighted_digit_filtration_set_flat : IsFlatSubcone (weightedDigitFiltrationSet D E) := by
  obtain ⟨𝒦, hCone, mem, -⟩ :=
    D.flat (E := fun i : Fin n => zmodBaseDigit p i ∘ E)
      (hE.comp (equal_fiber_sizes_of_equiv (.ofBijective _ (bijective_prime_power_digit_expansion n))))
  refine hCone.additive_cone_of_box_cone_subset ⟨⟨0, fun _ => isDigitWeight_zero, (weighted_digit_filtration_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i => (hγ i).smul a, (weighted_digit_filtration_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_digits_add_smul_pairing hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hCone.finset_box_fold_mem_cone fun i hi => mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem box_fold_eq_weighted_digit_sum {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsDigitWeight p (γ q i)) :
    finsetBoxFold s (fun q => weightedDigitFiltration D n (γ q) E) = weightedDigitFiltration D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weighted_digit_filtration_zero (D := D) hE).symm
  | insert a s ha ih =>
    rw [finset_box_fold_insert_of_mem_cone (weighted_digit_filtration_set_flat (D := D) hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weighted_digits_add_smul_pairing (h a) (fun i => by
      rw [Finset.sum_apply]
      exact is_digit_weight_finset_sum fun q _ => h q i) 0 hE).1).symm
end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.WeightedDigitAssembly
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

/-- Requires each indexed window to satisfy the flat locus conditions and each earlier upper endpoint to precede the next lower endpoint. -/
structure HasDisjointFlatWindows (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, FlatLocus p η l
  disjoint_base_supports : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → windowUpperEndpoint η l ≤ lo η l'

end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.WeightedDigitAssembly

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

/-- Expresses invariance of a filtration convolution when the first uniform input is sheared by a multiple of the second. -/
def IsPrimePowerShearCompatible (κ : ZMod (p ^ n)) (x y : PrimePowerFiltration W n) : Prop :=
  ∀ E E', IsLocallyUniform (commonRefinement E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem joint_uniform_add_left {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : IsLocallyUniform (commonRefinement (fun ω => β * E ω + κ * E' ω) E') :=
  hE.shearTransform fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem joint_uniform_add_smul_fst_keep_snd {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (κ : ZMod (p ^ n)) :
    IsLocallyUniform (commonRefinement (fun ω => E ω + κ * E' ω) E') :=
  hE.joint_uniform_add_fiberwise fun c => κ * c

theorem IsPrimePowerShearCompatible.smul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (t : ℝ≥0) :
    IsPrimePowerShearCompatible κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← smul_box_distrib, ← smul_box_distrib, h E E' hE]

theorem IsPrimePowerShearCompatible.mul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (χ : ZMod (p ^ n)) :
    IsPrimePowerShearCompatible (κ * χ) x y := by
  have key : ∀ m : ℕ, IsPrimePowerShearCompatible (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => simp [IsPrimePowerShearCompatible]
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by grind
      rw [e, h _ _ (joint_uniform_add_smul_fst_keep_snd hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem IsPrimePowerShearCompatible.congr {κ : ZMod (p ^ n)} {x y x' y' : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y)
    (hx : ∀ E, IsLocallyUniform E → x' E = x E) (hy : ∀ E, IsLocallyUniform E → y' E = y E) :
    IsPrimePowerShearCompatible κ x' y' := fun E E' hE => by
  rw [hx _ (joint_uniform_add_smul_fst_keep_snd hE κ).joint_uniform_fst, hx _ hE.joint_uniform_fst, hy _ hE.snd]
  aesop

theorem shear_compatible_one_iff_le {x y : PrimePowerFiltration W n} : IsPrimePowerShearCompatible 1 x y ↔ Le x y := by simp [IsPrimePowerShearCompatible, Le]








end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space DigitFiltrationStabilizerProjection
variable {Γ : Type}

namespace EntropyProjection
theorem joint_uniform_add_keep_second [Fintype Γ] [AddCommGroup Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := locally_uniform_pair_iff.1 h
  simpa only [add_comm] using (shift u' i.symm (determined_by_refl E)).1

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}
theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  (fixed_over_variable_is_closed_cone Z).1.box _ hx _ hy
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (u : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z u) :=
  proj_mem_closed_geodesic_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2) u
theorem projected_norm_le_add_dist (u u' : W.M.F) : radialNorm (projGloballyFixed u) ≤ radialNorm (projGloballyFixed u') + dist u u' := by
  have nonexpansive := (lipschitzWith_proj_closed_convex ((globally_fixed_is_closed_cone (X := W.M.F)).1.is_nonempty_closed_geodesic_convex globally_fixed_is_closed_cone.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at nonexpansive
  have upperTriangularBound := dist_triangle (projGloballyFixed u) (projGloballyFixed u') 0
  change radialNorm (projGloballyFixed u) ≤ dist (projGloballyFixed u) (projGloballyFixed u') + radialNorm (projGloballyFixed u') at upperTriangularBound
  change dist (projGloballyFixed u) (projGloballyFixed u') ≤ _ at nonexpansive
  linarith


end EntropyProjection
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

/-- Independent digit inputs allow their fixed replicable flat subcones to embed into a common flat subcone with additive component pairings. -/
theorem exists_joint_flat_subcone {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, IsFlatSubcone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (Z α) x) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        conePairing (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ x') = ∑ α, conePairing (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_uniform_indep_of_local Unit (Loc.indexedSubspaceProduct h.1)
  have z₀ : IsFixedOverVariable Z' (0 : W.M.F) := (fixed_over_variable_is_closed_cone Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    finset_box_independent_cones h ind.symm (fun α => (flat α).is_box_cone_of_additive_cone) hN hx hx' z₀ z₀
  simp at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = finsetBoxFold Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (finset_box_fold_eq_zero fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_box_fold_finset c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).finset_box_fold_eq_of_unique_nonzero (Finset.mem_univ α) (by simp_all)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace WeightedDigitAssembly
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, FiniteFiltrationAssembly D n η l) {σ : Type} [Fintype σ]


variable [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
  (hE : IsLocallyUniform fun ω α => E α ω)
include hE
theorem uniform_of_fiberwise_coordinate_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsLocallyUniform fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (equal_fiber_sizes_of_equiv f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
end WeightedDigitAssembly
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.HasIteratedValuationContraction
open MetricCone

variable {Δ : Type}





/-- Every nonempty finite alphabet has a uniform variable supported on coordinates disjoint from any prescribed finite set. -/
theorem exists_uniform_of_fresh_support (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset RichIndex) :
    ∃ (E : DigitSampleSpace → Γ) (J : Finset RichIndex), Disjoint I J ∧ IsLocallyUniform E ∧ DependsOn E (J : Set RichIndex) :=
  let ⟨E, J, hd, hE, shift_scale_tendsto_atTop⟩ := exists_fresh_uniform_block Γ I
  ⟨E, J, hd, hE, DigitProbabilityLemmas.depends_on_of_realizes_base_block shift_scale_tendsto_atTop⟩



variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}





theorem project_eq_self_of_stabilizer_fixed {Z : DigitSampleSpace → Δ} {v : W.M.F} (h : IsFixedOverVariable Z v) : projFixedOverVariable Z v = v :=
  CompleteCAT0Space.proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone Z).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone Z).2) h

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Δ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  fun g hg => by rw [smul_box_eq, hx g hg, hy g hg]

theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Δ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.Lift
open MetricCone CompleteCAT0Space

def projectionAuxiliary {Γ : Type} (Z : DigitSampleSpace → Γ) (I : Finset RichIndex) : Subgroup DigitRenamingGroup where
  carrier := {g | renameDigits g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨rename_digits_eq_iff_mem_stabilizer.2 (mul_mem (rename_digits_eq_iff_mem_stabilizer.1 hg.1) (rename_digits_eq_iff_mem_stabilizer.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.trivialObject I⟩
  inv_mem' hg := ⟨rename_digits_eq_iff_mem_stabilizer.2 (inv_mem (rename_digits_eq_iff_mem_stabilizer.1 hg.1)), hg.2.renaming_inv⟩

theorem projection_comparison_bound {Γ : Type} (Z : DigitSampleSpace → Γ) (I : Finset RichIndex) : Finite (projectionAuxiliary Z I) :=
  have := finite_renamingSubgroup I
  Finite.of_injective (fun g => (⟨g.1.1, g.2.2⟩ : renamingSubgroup I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X]
  [SMulCommClass DigitRenamingGroup ℝ≥0 X]

/-- Projects a cone point onto the common fixed-point set of a subgroup of renamings. -/
abbrev projectSubgroupFixedPoints (S : Subgroup DigitRenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u



/-- Finite-support stabilizer projections eventually lie within any positive tolerance of the full stabilizer projection. -/
theorem finite_stabilizer_project_eventually_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projectSubgroupFixedPoints (projectionAuxiliary Z I) u) (projFixedOverVariable Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := exists_finite_support_proj_approx integerNodeProjectiveConv u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ projectionAuxiliary Z I', g • y = y} =
      {y | ∀ g : DigitRenamingGroup, renameDigits g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  grind

/-- Applies the sampled subgroup element at each valid index and uses the original point beyond the sample. -/
def extendSampledOrbit {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

/-- The expected squared distance of a sampled orbit mean to the fixed-point projection is at most the squared radius divided by sample size. -/
theorem expected_sq_dist_orbit_mean_le (S : Subgroup DigitRenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : radialNorm u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (averageBoxPrefix (extendSampledOrbit θ u) N) (projectSubgroupFixedPoints S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ radialNorm u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (mean_orbit_dist_sq_le S u hN).trans (by gcongr)

end Cone




end Shukta.DigitFiltrations.Lift
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
/-- Evaluates projective convolution at an integer point using the given integer-labeled filtration steps. -/
def integerNodeProjectiveConv {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  projectiveConv p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end IntegerProjectiveNodes

/-- Labels the three standard projective nodes by zero, two, and three. -/
def standardTripleLabels : Fin 3 → ℕ := ![0, 2, 3]

variable {p : ℕ} [Fact p.Prime] [NeZero p]


structure GridCell (auxBatchCount : PrimeFiberFilteredSystem p) (n : ℕ) (lam η : ℝ) where
  W : PrimeFiberFilteredSystem p
  [dense : W.IsDense]
attribute [instance] GridCell.dense

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def standardTriple (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def frameOrthogonality (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem integer_node_conv_eq_projective_conv (z : Fin k → M.F) (s : ℤ) :
    integerNodeProjectiveConv p c z s = projectiveConv p (standardTriple K c) (frameOrthogonality c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem mem_standard_triple_iff {v : OnePoint K} :
    v ∈ standardTriple K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [standardTriple]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem frame_orthogonality_at_node (z : Fin k → M.F) (i : Fin k) :
    frameOrthogonality c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := by simp
  rw [frameOrthogonality, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_const_eq_card_mul {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ standardTriple K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem integer_node_conv_eq_of_node_agreement {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    integerNodeProjectiveConv p c z s = projectiveConv p (standardTriple K c) w ((s : K) : OnePoint K) :=
  (integer_node_conv_eq_projective_conv p z s).trans <| projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight => by
    obtain ⟨i, rfl⟩ := mem_standard_triple_iff.1 statusFlagWeight
    rw [frame_orthogonality_at_node hc, h]

/-- Convolution at a fixed integer point changes by at most the sum of the changes in its input steps. -/
theorem integer_node_conv_dist_le_sum (z z' : Fin k → M.F) (s : ℤ) :
    dist (integerNodeProjectiveConv p c z s) (integerNodeProjectiveConv p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [integer_node_conv_eq_projective_conv p z s, integer_node_conv_eq_projective_conv p z' s]
  exact (dist_projective_conv_le p _ _ _ _).trans_eq (by simp [sum_const_eq_card_mul hc, frame_orthogonality_at_node hc])


/-- A rank-preserving subspace map commutes with convolution at integer-labeled projective nodes. -/
theorem map_integer_node_projective_conv {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit S) = RankedSubspaceSystem.subspaceRank S) (z : Fin k → M.F)
    (s : ℤ) : integerNodeProjectiveConv p c (fun v => RankedSubspaceSystem.mapFiltration φ hφ (z v)) s = RankedSubspaceSystem.mapFiltration φ hφ (integerNodeProjectiveConv p c z s) := by
  rw [integer_node_conv_eq_projective_conv p z s, ← projective_conv_map_hom]
  exact integer_node_conv_eq_of_node_agreement p hc (fun i => congrArg (RankedSubspaceSystem.mapFiltration φ hφ) (frame_orthogonality_at_node hc z i)) s

/-- When the node matrices match the integer nodes, projective convolution agrees with evaluation in the associated frame. -/
theorem integer_node_conv_eq_frame_eval (hM : M.totalValuation = 1) (D : PolynomialFiltrations.DivisorFiltrationData M k)
    (hg : ∀ v, D.g v = PolynomialFiltrations.projectiveChartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    integerNodeProjectiveConv p c D.z s = (D.h hM).evaluationFiber ((s : K), 1) :=
  projective_conv_eq_divisor_fiber p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_standard_triple_iff)
    (fun v => by simp [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, hg v, PolynomialFiltrations.projectiveChartMatrix, PolynomialFiltrations.toRealCoordinates]) fun v => (frame_orthogonality_at_node hc _ v).symm


end IntegerProjectiveNodes

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ Δ : Type}



theorem standard_triple_labels_injective (hp : 7 ≤ p) :
    Function.Injective fun i => ((standardTripleLabels i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [standardTripleLabels] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.IsGridStep
open MetricCone CompleteCAT0Space

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}
omit [CompleteCAT0Space X] in
theorem radial_norm_le_add_dist (x y : X) : radialNorm x ≤ radialNorm y + dist x y := by
  unfold MetricCone.radialNorm
  linarith [dist_triangle x y 0]
theorem projection_comparison_le (x y : X) : radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y :=
  by simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Cone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type}
theorem total_valuation_eq_one (W : FilteredSubspaceSystem K) : totalValuation (W.M.Sub Unit) = 1 := W.mass
theorem dist_centered_eq_abs_mean (x : W.M.F) : dist x.centerBySlopeMoment x = |x.slopeMoment| := by
  have e := ValuedFiltration.dist_sq_eq_centered_add_mean_diff (total_valuation_eq_one W) x.centerBySlopeMoment x
  rw [ValuedFiltration.centered_idem (total_valuation_eq_one W), dist_self, ValuedFiltration.centered_mean_eq_zero (total_valuation_eq_one W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by simp_all)
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (x : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z x) :=
  (proj_closed_cone_properties (fixed_over_variable_is_closed_cone Z).1 (fixed_over_variable_is_closed_cone Z).2 x).1

end Shukta.DigitFiltrations.IsGridStep
end
end
end





section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.Lift
open MetricCone
theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hL : totalValuation L = 1) (x : ValuedFiltration L) :
    dist x.centerBySlopeMoment x = |x.slopeMoment| := by
  have sq := ValuedFiltration.dist_sq_eq_centered_add_mean_diff hL x.centerBySlopeMoment x
  rw [ValuedFiltration.centered_idem hL, dist_self, ValuedFiltration.centered_mean_eq_zero hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
end Shukta.DigitFiltrations.Lift
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.HasIteratedValuationContraction
open MetricCone
theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
end





section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
open MetricCone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ Θ : Type}

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  (fixed_over_variable_is_closed_cone Z).1.box x hx y hy
theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Γ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  HasIteratedValuationContraction.stabilizer_fixed_smul hx c



variable [W.IsDense]
theorem projection_norm_comparison {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsNonpositiveOnFixedPoints a)
    (ha : IsFixedOverVariable Z a) (hy : IsFixedOverVariable Z' y) (hb : IsFixedOverVariable Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : IsNonpositiveOnFixedPoints (0 : W.M.F) := by simp [IsNonpositiveOnFixedPoints]
  simpa using ((box_product_identities_of_indep h zero hN (by simp_all) (fixed_over_variable_is_closed_cone Z).1.zero ha hy hb).2.2).symm
end Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone







theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

theorem abs_sub_radial_norm_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    |radialNorm x - radialNorm y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) (y : ValuedFiltration L) :
    dist y.centerBySlopeMoment y = |y.slopeMoment| :=
  Lift.dist_centered_eq_abs_mean hm y







end Shukta.DigitFiltrations.DigitWindowLifts
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone


def chartTransformedFamily (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem interpolation_node_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (chartTransformedFamily k v : K) := by
  intro v w h
  simp [chartTransformedFamily, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem cast_shear_matrix_eq_node_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1] = PolynomialFiltrations.projectiveChartMatrix (((chartTransformedFamily k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castIntMatrix, chartTransformedFamily, PolynomialFiltrations.projectiveChartMatrix]

def configOfDistinctPoints {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (chartTransformedFamily k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z v) R) : PolynomialFiltrations.DivisorFiltrationData M k where
  g v := castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [Matrix.det_fin_two]
  pairwise_distinct_directions v w h e := h (hk (by simpa [chartTransformedFamily, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem off_nodes_of_shear_matrices {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k)
    (hg : ∀ v, D.g v = castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.IsOffDivisor ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simp_all, fun v => ?_⟩
  simp_all [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm]










end Shukta.DigitFiltrations.DigitWindowLifts
end
end
end
end

section
section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid


def projectiveRatio (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
/-- Gives the center of the indexed geometric window from its initial lower endpoint and common ratio. -/
def projectiveGridCenter (η : ℝ) (k : ℕ) : ℝ := projectiveRatio η ^ k / (1 - η / 4)

variable {η : ℝ}

theorem projective_ratio_and_log_width_bounds (hη : 0 < η) (hContEps : η < 1 / 4) : 1 < projectiveRatio η ∧ projectiveRatio η ≤ 1 + η := by
  have hd : 0 < 1 - η / 4 := by linarith
  exact ⟨by rw [projectiveRatio, lt_div_iff₀ hd]
            linarith, by rw [projectiveRatio, div_le_iff₀ hd]
                         nlinarith⟩

theorem lo_projective_grid_center (hContEps : η < 1 / 4) (k : ℕ) : DigitFiltrations.lo η (projectiveGridCenter η k) = projectiveRatio η ^ k := by
  unfold DigitFiltrations.lo projectiveGridCenter
  grind

theorem upper_endpoint_projective_grid_center (k : ℕ) : DigitFiltrations.windowUpperEndpoint η (projectiveGridCenter η k) = projectiveRatio η ^ (k + 1) := by
  rw [DigitFiltrations.windowUpperEndpoint, projectiveGridCenter, pow_succ, projectiveRatio]
  ring

end Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid
namespace Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
open DigitFiltrations hiding projectiveRatio
open PrimeLocalFiltrationGeometry.ProjectiveWindowGrid

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance log_digit_measure_finite : IsFiniteMeasure (logDigitMeasure p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem log_measure_compl_interval : logDigitMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem ae_not_mem_countable_log_measure {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logDigitMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem window_endpoint_bounds_of_subset (hη : 0 < η) (hl : 0 < l) (h : truncateAtLevel η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ windowUpperEndpoint η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (by unfold lo windowUpperEndpoint
                              nlinarith)).1 h

/-- At a point inside one of the disjoint windows, the indicator sum is the coefficient of that window. -/
theorem window_sum_eq_coeff_of_mem {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → windowUpperEndpoint η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ truncateAtLevel η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [windowIndicator, hμ]
  intro l' hl' ne
  have out : μ ∉ truncateAtLevel η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [windowIndicator, out]

theorem window_sum_eq_zero_off_all {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ truncateAtLevel η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

/-- Bounds the number of geometric grid steps by rounding up the prime divided by the ratio increment. -/
def projectiveGridSize (p : ℕ) (η : ℝ) : ℕ := ⌈p / (projectiveRatio η - 1)⌉₊
open Classical in
def gridStepJoin (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (projectiveGridSize p η)).image (projectiveGridCenter η)).filter fun l => truncateAtLevel η l ⊆ U
def add_degree_step (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ gridStepJoin p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem window_subset_of_mem_projective_grid (hl : l ∈ gridStepJoin p U η) : truncateAtLevel η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem exists_sequence_variance_center (hl : l ∈ gridStepJoin p U η) : ∃ k, projectiveGridCenter η k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  aesop

theorem grid_step_eq_zero_off_domain (hμ : μ ∉ U) : add_degree_step p U η g μ = 0 :=
  window_sum_eq_zero_off_all (fun l => g (lo η l)) fun _ hl h => hμ (window_subset_of_mem_projective_grid hl h)

section
variable (hη : 0 < η) (hContEps : η < 1 / 4)
include hη hContEps

theorem projective_grid_center_pos (hl : l ∈ gridStepJoin p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  exact div_pos (pow_pos (zero_lt_one.trans (projective_ratio_and_log_width_bounds hη hContEps).1) k) (by linarith)

theorem projective_grid_windows_disjoint : ∀ l ∈ gridStepJoin p U η, ∀ l' ∈ gridStepJoin p U η, l < l' → windowUpperEndpoint η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := exists_sequence_variance_center hl
  obtain ⟨k', rfl⟩ := exists_sequence_variance_center hl'
  rw [upper_endpoint_projective_grid_center, lo_projective_grid_center hContEps]
  exact pow_le_pow_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1.le ((pow_lt_pow_iff_right₀ (projective_ratio_and_log_width_bounds hη hContEps).1).1 ((div_lt_div_iff_of_pos_right (by linarith)).1 lt))

theorem projective_grid_has_disjoint_flat_windows (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    WeightedDigitAssembly.HasDisjointFlatWindows p η (gridStepJoin p U η) :=
  ⟨fun _ hl => have e := window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)
    ⟨hp, hη, hContEps, e.1, e.2⟩, projective_grid_windows_disjoint hη hContEps⟩

/-- A point away from the grid endpoints whose relative neighbourhood stays in the open set has a nearby sample realizing the step value. -/
theorem exists_nearby_sample_eq_grid_step (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ projectiveRatio η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ add_degree_step p U η g μ = g x := by
  obtain ⟨r1, r2⟩ := projective_ratio_and_log_width_bounds hη hContEps
  obtain ⟨k, hCastLower, hCastUpper⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have len : projectiveRatio η ^ (k + 1) - projectiveRatio η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have sub : truncateAtLevel η (projectiveGridCenter η k) ⊆ U := fun x hx => by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]
    grind
  refine ⟨lo η (projectiveGridCenter η k), ?_,
    window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) (fun l => g (lo η l)) ?_ (by
    rw [truncateAtLevel, lo_projective_grid_center hContEps, upper_endpoint_projective_grid_center]
    grind)⟩
  · rw [lo_projective_grid_center hContEps, Real.dist_eq, abs_le]
    constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by
    by_contra h
    have hn := (div_le_iff₀ (sub_pos.2 r1)).1 (Nat.le_ceil ((p : ℝ) / (projectiveRatio η - 1)))
    have hb := one_add_mul_le_pow (a := projectiveRatio η - 1) (by linarith) (projectiveGridSize p η)
    rw [add_sub_cancel] at hb
    unfold projectiveGridSize at hb h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), hμ.2]), rfl⟩, sub⟩

theorem successor_step_le_bound (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : add_degree_step p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ gridStepJoin p U η, μ ∈ truncateAtLevel η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := window_endpoint_bounds_of_subset hη (projective_grid_center_pos hη hContEps hl) ((window_subset_of_mem_projective_grid hl).trans hU)
    rw [add_degree_step, window_sum_eq_coeff_of_mem (projective_grid_windows_disjoint hη hContEps) _ hl hμ]
    exact hC _ ⟨e.1, by linarith [hμ.1, hμ.2]⟩
  · push_neg at h
    rw [add_degree_step, window_sum_eq_zero_off_all _ h]
    simp

end

def clampedGrade (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem grid_mesh_pos (n : ℕ) : 0 < clampedGrade n := by unfold clampedGrade
                                                         positivity

theorem grid_mesh_lt_quarter (n : ℕ) : clampedGrade n < 1 / 4 :=
  (div_le_div_of_nonneg_right (div_le_one_of_le₀ (by simp) (by positivity)) (by norm_num)).trans_lt (by norm_num)

theorem tendsto_grid_mesh_zero : Tendsto clampedGrade atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

variable [Fact p.Prime]
theorem is_digit_weight_projective_grid_step : IsDigitWeight p (add_degree_step p U η g) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ h h' => h.add h') (IsDigitWeight.const 0)
    fun l _ => (isDigitWeight_windowIndicator η l).smul _

theorem exists_common_cell_realization (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : IsDigitWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logDigitMeasure p < ε := by
  have T : Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - add_degree_step p U (clampedGrade n) g μ : ℝ) ^ 2 ∂logDigitMeasure p)
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hg'.2
    have hC' := fun x hx => hC ⟨x, hx, rfl⟩
    have ha := fun μ => Set.indicator_apply_le'
      (fun h => hC' μ (Set.Ioo_subset_Ico_self (hU' h))) fun _ => zero_le
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂logDigitMeasure p) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
    · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
        (is_digit_weight_projective_grid_step (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · have a := NNReal.coe_le_coe.2 (ha μ)
      have b := NNReal.coe_le_coe.2 (successor_step_le_bound (grid_mesh_pos n) (grid_mesh_lt_quarter n) hU' hC' μ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · filter_upwards [ae_not_mem_countable_log_measure (p := p)
        (Set.countable_range fun q : ℕ × ℕ => projectiveRatio (clampedGrade q.1) ^ q.2)] with μ hμ
      have t : Tendsto (fun n => add_degree_step p U (clampedGrade n) g μ) atTop (𝓝 (U.indicator g μ)) := by
        by_cases hμU : μ ∈ U
        swap
        · simp [Set.indicator_of_notMem hμU, grid_step_eq_zero_off_domain hμU]
        rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
        obtain ⟨δ, hδ, hContinuityRadiusBound⟩ := Metric.continuous_iff.1 hg μ ε hε
        have small : Tendsto (fun n => clampedGrade n * μ) atTop (𝓝 0) := by
          simpa using tendsto_grid_mesh_zero.mul_const μ
        filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
        obtain ⟨x, hx, he⟩ := exists_nearby_sample_eq_grid_step (g := g) (grid_mesh_pos n) (grid_mesh_lt_quarter n) (hU' hμU) (fun k h => hμ ⟨(n, k), h.symm⟩)
          ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
        grind
      simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub (NNReal.tendsto_coe.2 t)).pow 2
  obtain ⟨n, h1, h2⟩ := ((tendsto_grid_mesh_zero.eventually (gt_mem_nhds hε)).and (T.eventually (gt_mem_nhds hε))).exists
  exact ⟨clampedGrade n, _, h1, projective_grid_has_disjoint_flat_windows (grid_mesh_pos n) (grid_mesh_lt_quarter n) hp hU', fun _ => window_subset_of_mem_projective_grid, h2⟩

end Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
namespace Shukta.DigitFiltrationSynthesis
open DigitFiltrations ProjectorDecomposition

/-- Is the open interval between one and the prime. -/
def openDigitInterval (p : ℕ) : Set ℝ := Set.Ioo 1 p
/-- Requires an admissible digit weight to vanish outside the open digit interval. -/
def IsSupportedDigitWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := IsDigitWeight p γ ∧ ∀ μ ∉ openDigitInterval p, γ μ = 0
/-- Restricts the nonnegative part of the real identity function to the specified set. -/
def restrictedIdentityWeight (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
/-- Assigns weight one inside the open digit interval and zero outside. -/
def openDigitIntervalIndicator (p : ℕ) : ℝ → ℝ≥0 := (openDigitInterval p).indicator 1
/-- Integrates the product of two digit weights against the logarithmic digit measure. -/
def digitWeightPairing (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logDigitMeasure p
/-- Integrates a digit weight against the logarithmic digit measure. -/
def digitWeightMass (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logDigitMeasure p
/-- Integrates the squared difference of two digit weights against the logarithmic digit measure. -/
def digitWeightDistSq (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logDigitMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem IsSupportedDigitWeight.inducedConstruction : IsSupportedDigitWeight p 0 := ⟨WeightedDigitAssembly.isDigitWeight_zero, fun _ _ => rfl⟩
theorem IsSupportedDigitWeight.add (h : IsSupportedDigitWeight p γ) (h' : IsSupportedDigitWeight p γ') : IsSupportedDigitWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem IsSupportedDigitWeight.smul (h : IsSupportedDigitWeight p γ) (c : ℝ≥0) : IsSupportedDigitWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.subtractProfiles (h : IsSupportedDigitWeight p γ) (h' : Measurable γ') : IsSupportedDigitWeight p (γ - γ') :=
  ⟨h.1.subtractProfiles h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.joinVal {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsSupportedDigitWeight p (f i)) :
    IsSupportedDigitWeight p (∑ i ∈ s, f i) :=
  ⟨WeightedDigitAssembly.is_digit_weight_finset_sum fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem is_supported_digit_weight_indicator (h : IsDigitWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ openDigitInterval p) :
    IsSupportedDigitWeight p (U.indicator γ) :=
  ⟨h.nonneg_memLp_indicator hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem is_supported_digit_weight_open_indicator : IsSupportedDigitWeight p (openDigitIntervalIndicator p) :=
  is_supported_digit_weight_indicator (U := openDigitInterval p) WeightedDigitAssembly.isDigitWeight_one measurableSet_Ioo le_rfl
theorem is_supported_digit_weight_window (h : truncateAtLevel η l ⊆ openDigitInterval p) : IsSupportedDigitWeight p (windowIndicator η l) :=
  is_supported_digit_weight_indicator (U := truncateAtLevel η l) WeightedDigitAssembly.isDigitWeight_one measurableSet_Ioo h
theorem digit_weight_dist_sq_eq_pairings (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    digitWeightDistSq p γ γ' = digitWeightPairing p γ γ + digitWeightPairing p γ' γ' - 2 * digitWeightPairing p γ γ' :=
  IsDigitWeight.quantile_linear_comb_normSq ProjectorDecomposition.log_measure_compl_interval h h'
theorem digit_weight_pairing_add_right (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' := by
  simp [digitWeightPairing, Pi.add_apply, mul_add]
  exact integral_add (by simpa using (hδ.mul h).integrable_of_moment_or_weight ProjectorDecomposition.log_measure_compl_interval)
    (by simpa using (hδ.mul h').integrable_of_moment_or_weight ProjectorDecomposition.log_measure_compl_interval)
omit [Fact p.Prime] in
private theorem integrable_digit_weight_sub_sq (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logDigitMeasure p) :=
  ((h.profile_value_bound ProjectorDecomposition.log_measure_compl_interval).sub (h'.profile_value_bound ProjectorDecomposition.log_measure_compl_interval)).integrable_sq
/-- The squared distance between digit weights is bounded by twice the sum of squared distances through an intermediate weight. -/
private theorem digit_weight_dist_sq_triangle_bound (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightDistSq p γ γ' ≤ 2 * digitWeightDistSq p γ δ + 2 * digitWeightDistSq p δ γ' := by
  have finite_alphabet_instance := (integrable_digit_weight_sub_sq h hδ).const_mul 2
  have alphabet_auxiliary_instance := (integrable_digit_weight_sub_sq hδ h').const_mul 2
  rw [digitWeightDistSq, digitWeightDistSq, digitWeightDistSq, ← integral_const_mul, ← integral_const_mul, ← integral_add finite_alphabet_instance alphabet_auxiliary_instance]
  refine integral_mono (integrable_digit_weight_sub_sq h h') (finite_alphabet_instance.add alphabet_auxiliary_instance) fun μ => ?_
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
/-- An interval within the prime digit bounds with upper endpoint less than six fifths of its lower endpoint is a flat window. -/
theorem exists_flat_window_of_short_interval (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, DigitFiltrations.FlatLocus p η l ∧ lo η l = a ∧ windowUpperEndpoint η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by grind [lo]
  have e2 : windowUpperEndpoint (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by grind [windowUpperEndpoint]
  exact ⟨_, _, ⟨hp, div_pos (by linarith) hs, (div_lt_iff₀ hs).2 (by linarith), by simp_all, by simp_all⟩, e1, e2⟩
/-- Every supported digit weight at a prime at least seven admits a finite weighted window approximation with arbitrarily small squared error. -/
theorem exists_window_sum_approx_digit_weight (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, DigitFiltrations.FlatLocus p (η i) (l i) ∧ truncateAtLevel (η i) (l i) ⊆ openDigitInterval p) ∧
      digitWeightDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, hLevelRepresentationFormula, hg, hContinuousWeightApproxError⟩ : ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsDigitWeight p g ∧ digitWeightDistSq p γ ((openDigitInterval p).indicator g) ≤ ε / 4 := by
    have hL := h.1.profile_value_bound ProjectorDecomposition.log_measure_compl_interval
    have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (logDigitMeasure p) := by simp_all
    obtain ⟨f, hf, hApproximationOrFactorWitness⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos (by positivity : (0 : ℝ) < ε / 4)
    simp at hf
    refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
      ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
      le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub (by simp_all)).integrable_sq
        (ae_of_all _ fun μ => ?_)) hf⟩
    · rintro _ ⟨μ, -, rfl⟩
      exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
    · have h0 : (0 : ℝ) ≤ γ μ := by simp
      show ((γ μ : ℝ) - ((openDigitInterval p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
        ((γ μ : ℝ) - f μ) ^ 2
      by_cases hμ : μ ∈ openDigitInterval p
      · rw [Set.indicator_of_mem hμ]
        rcases le_total 0 (f μ) with hNonnegOrNonzero | hNonnegOrNonzero
        · simp_all
        · rw [Real.toNNReal_of_nonpos hNonnegOrNonzero, NNReal.coe_zero]
          nlinarith
      · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]
        nlinarith
  obtain ⟨η, Λ, -, hW, hsub, hExtensionProperty⟩ :=
    exists_common_cell_realization hp isOpen_Ioo subset_rfl hLevelRepresentationFormula hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • windowIndicator η (e i) = ∑ l ∈ Λ, g (lo η l) • windowIndicator η l := by
    rw [← Finset.sum_coe_sort Λ]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hApproximationErrorBound : digitWeightDistSq p ((openDigitInterval p).indicator g) (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) < ε / 4 := hExtensionProperty
  rw [hs]
  linarith [digit_weight_dist_sq_triangle_bound (δ := (openDigitInterval p).indicator g) h.1 (WeightedDigitAssembly.is_digit_weight_finset_sum fun l (_ : l ∈ Λ) => (isDigitWeight_windowIndicator (p := p) η l).smul (g (lo η l))) (hg.nonneg_memLp_indicator measurableSet_Ioo)]
/-- Approximates the identity weight restricted to an open digit domain by a fine disjoint window sum with arbitrarily small squared error. -/
theorem exists_open_weight_window_approx (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ openDigitInterval p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      digitWeightDistSq p (restrictedIdentityWeight U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  exists_common_cell_realization hp hU h continuous_real_toNNReal IsDigitWeight.identityHom hε
end Shukta.DigitFiltrationSynthesis
namespace Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
open MetricCone DigitFiltrations StabilizerProjection
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def pairInput (x : (DigitSampleSpace → Γ) → W.M.F) (y : (DigitSampleSpace → Δ) → W.M.F) (E : DigitSampleSpace → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem joint_uniform_pair_exchange {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ}
    {A' : DigitSampleSpace → Γ'} {B' : DigitSampleSpace → Δ'} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    IsLocallyUniform (commonRefinement (commonRefinement A A') (commonRefinement B B')) :=
  h.comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (DigitSampleSpace → Γ) → W.M.F} {y y' : (DigitSampleSpace → Δ) → W.M.F}
theorem pair_input_eqv (hx : Eqv x) (hy : Eqv y) : Eqv (pairInput x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 hE
  rw [pairInput, smul_box_eq, hx g _ a, hy g _ b]
  rfl

section
variable [AddCommGroup Γ]
theorem lim_le_of_rel_tendsto_zero {xs : ℕ → (DigitSampleSpace → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsLocallyUniform E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := locally_uniform_pair_iff.1 hE
  have t := fun D (hD : IsLocallyUniform D) =>
    (continuous_cone_box.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem family_le_of_smul_le {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem family_le_congr_right_uniform {x'' : (DigitSampleSpace → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, IsLocallyUniform E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (locally_uniform_pair_iff.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem family_le_comp_add_equiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (equal_fiber_sizes_of_equiv (e.toEquiv.prodCongr e.toEquiv)))

end

variable [W.IsDense]
theorem pair_box_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} (u : IsLocallyUniform (commonRefinement A B)) :
    IsNonpositiveOnFixedPoints (x A ⊞₂ y B) :=
  FiniteDigitModels.product_filtration_nonnegative hx hy u

/-- Convolving two paired filtrations over jointly uniform inputs exchanges the inner terms to group corresponding components. -/
theorem pair_input_box_exchange (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') {A A' : DigitSampleSpace → Γ}
    {B B' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (locally_uniform_pair_iff.1 u) (locally_uniform_pair_iff.1 u')
  exact (box_product_identities_of_indep i (hx.replication_bound A a) (hy.replication_bound B b) (pair_box_nonpositive_on_fixed hx hy u)
    ((hx.eqv.idempotent_fixes_image a).mono (determined_by_pair_left _ _)) ((hy.eqv.idempotent_fixes_image b).mono (determined_by_pair_right _ _))
    ((hx'.idempotent_fixes_image a').mono (determined_by_pair_left _ _)) ((hy'.idempotent_fixes_image b').mono (determined_by_pair_right _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
/-- Ordering the component families gives an order on their paired input families under the equivariance hypotheses. -/
theorem pair_input_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (pairInput x y) (pairInput x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := locally_uniform_pair_iff.1 (joint_uniform_pair_exchange hE)
  simp [pairInput, Prod.snd_add]
  rw [pair_input_box_exchange hx hy hx' hy' (locally_uniform_pair_iff.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    pair_input_box_exchange hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
/-- Projecting a two pair convolution onto the left pair of inputs recovers the convolution of their filtration components. -/
theorem proj_pair_box_eq_left_box (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {A A' : DigitSampleSpace → Γ}
    {B B' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
    projFixedOverVariable (commonRefinement A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 (joint_uniform_pair_exchange h)
  have hShiftPartitionFixedOverPair := FiniteDigitModels.product_filtration_fixed_by_pair hx.eqv hx' u
  rw [pair_input_box_exchange hx hy hx' hy'.eqv h, cone_box_comm, proj_box_eq_proj_right_of_indep i.symm (fun _ _ e => e)
    (pair_box_nonpositive_on_fixed hy hy' u') (FiniteDigitModels.product_filtration_fixed_by_pair hy.eqv hy'.eqv u') hShiftPartitionFixedOverPair]
  exact HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed hShiftPartitionFixedOverPair

omit [Fintype Γ] [W.IsDense] in
theorem proj_sheared_pair_eq_proj_pair (A A' : DigitSampleSpace → Γ) (u : W.M.F) :
    projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A') u = projFixedOverVariable (commonRefinement A A') u :=
  proj_over_eq_of_mutual_determination (fun _ _ e => by simp_all) (fun _ _ e => by
    aesop) u

end
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def rescaledDigitWeight (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem regular_filtration_nnreal_smul {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (c : ℝ≥0) : IsEquivariantReplicationFamily fun E => c • x E :=
  FiniteDigitModels.regular_filtration_nnreal_smul hx c

variable [W.IsDense] {x y : (DigitSampleSpace → Γ) → W.M.F}
theorem proj_box_eq_of_indep_inputs (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) {E E' V V' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement (commonRefinement E E') (commonRefinement V V'))) :
    projFixedOverVariable (commonRefinement E V) ((x E' ⊞₂ c • kernelPartitionFiltration W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • kernelPartitionFiltration W fun ω => V ω + V' ω)) = shiftedProjection W c x E ⊞₂ shiftedProjection W c y V := by
  have part : ∀ {A A' : DigitSampleSpace → Γ} {z : (DigitSampleSpace → Γ) → W.M.F}, IsEquivariantReplicationFamily z → IsLocallyUniform (commonRefinement A A') →
      (fun u => IsNonpositiveOnFixedPoints u ∧ IsFixedOverVariable (commonRefinement A A') u) (z A' ⊞₂ c • kernelPartitionFiltration W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t := u.comp (equal_fiber_sizes_of_equiv (rescaledDigitWeight Γ).toEquiv)
      ⟨pair_box_nonpositive_on_fixed hz (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c) t, (FiniteDigitModels.product_filtration_fixed_by_pair hz.eqv (regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family c).eqv t).mono
        (determined_by_of_comp (rescaledDigitWeight Γ) _)⟩
  have bound := dist_proj_joint_box_le_of_indep h.indep_generated_of_disjoint_supports (determined_by_pair_left E E') (determined_by_pair_left V V') (part hx h.joint_uniform_fst).2
    (part hy h.snd).2 (part hx h.joint_uniform_fst).1 (shiftedProjection_eq_of_joint_uniform hx.eqv c h.joint_uniform_fst ▸ hx'.replication_bound E h.joint_uniform_fst.joint_uniform_fst)
  rw [← shiftedProjection_eq_of_joint_uniform hx.eqv c h.joint_uniform_fst, ← shiftedProjection_eq_of_joint_uniform hy.eqv c h.snd,
    (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hy'.replication_bound V h.snd.joint_uniform_fst)] at bound
  simp_all

/-- Shifted projection preserves the family order under the equivariance and replication hypotheses. -/
theorem shifted_projection_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) (h : Le x y) : Le (shiftedProjection W c x) (shiftedProjection W c y) := fun E V hJointInputFactorization => by
  have F := regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := exists_uniform_indep_of_local (Γ × Γ) hJointInputFactorization.1
  have all :=
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hJointInputFactorization, hB, ind.symm⟩)
  have activeFiberSum : IsLocallyUniform (commonRefinement (commonRefinement (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (commonRefinement V fun ω => (B ω).2)) := all.joint_uniform_add_fiberwise id
  have step := family_le_comp_add_equiv (rescaledDigitWeight Γ) (pair_input_mono hx F hy.eqv F.eqv h (partitionFiltration_le_self.smul c)) _ _ all
  simp only [pairInput, Function.comp_def, rescaledDigitWeight, AddEquiv.coe_mk] at step
  rw [← proj_box_eq_of_indep_inputs hx hy c hx' hy' all, ← proj_box_eq_of_indep_inputs hx hy c hx' hy' activeFiberSum, proj_sheared_pair_eq_proj_pair]
  simp_all

end
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fourier_kernel_fixed_over_variable {Z : DigitSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, IsFixedOverVariable Z (y v)) (s) : IsFixedOverVariable Z (realPlaceFourierKernel p C y s) :=
  (is_fiber_cone_variable_fixed Z).fib C y s hy

def proj_plane_conv_norm_sq_le (x y : PrimePowerFiltration W n) (s : OnePoint (ZMod p)) (E : DigitSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  indexedStep x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem exists_coprime_representative (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : PrimePowerFiltration W n, proj_plane_conv_norm_sq_le x y s = fun E => pairInput x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]
                                       ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : PrimePowerFiltration W n}
theorem indexed_pair_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (proj_plane_conv_norm_sq_le x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  exact pair_input_eqv hx hy g _ (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

variable [W.IsDense]
theorem indexed_pair_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (s) {E} (hE : IsLocallyUniform E) : IsNonpositiveOnFixedPoints (proj_plane_conv_norm_sq_le x y s E) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  exact pair_box_nonpositive_on_fixed hx hy (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

theorem indexed_pair_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he]
  exact family_le_comp_add_equiv e (pair_input_mono hx hy hx' hy' h₁ h₂)

theorem left_le_of_indexed_pair_le (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {s}
    (h : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he, he] at h
  replace h : Le (pairInput x y) (pairInput x' y') := by simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using family_le_comp_add_equiv e.symm h
  intro A A' hA
  obtain ⟨F, hF, i⟩ := exists_uniform_indep_of_local (ZMod (p ^ n) × ZMod (p ^ n)) hA.1
  have u :=
    joint_uniform_pair_exchange (locally_uniform_pair_iff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := locally_uniform_pair_iff.1 u
  have s := shift v j fun c => c
  have e := congrArg (projFixedOverVariable (commonRefinement (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp [pairInput] at e
  rwa [proj_pair_box_eq_left_box hx hy hx' hy' (locally_uniform_pair_iff.2 ⟨s.1, w, s.2⟩), proj_sheared_pair_eq_proj_pair,
    proj_pair_box_eq_left_box hx hy hx' hy' u] at e

/-- Compatible comparisons of the source families induce the order on the resulting filtrations. -/
theorem le_of_compatible_comparison [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (DigitSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsLocallyUniform (commonRefinement E E') →
      realPlaceFourierKernel p C (fun v => X v E ⊞₂ Y v E') s = realPlaceFourierKernel p C (fun v => X v E) s ⊞₂ realPlaceFourierKernel p C (fun v => Y v E') s)
    {Φ Ψ : (DigitSampleSpace → Γ) → W.M.F} (baseSectionNormSq : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Φ E)) (hTargetNonpositiveOnFixed : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Ψ E))
    (hSourceKernelRestriction : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (fun v => X v E) s) ∧ restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v E) s) = Φ E)
    (hDifferenceCompatibleWithTest : ∀ E, IsLocallyUniform E → restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key A B (h : IsLocallyUniform (commonRefinement A B)) :
      restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    obtain ⟨n₁, c₁⟩ := hSourceKernelRestriction A h.joint_uniform_fst
    have sq := dist_restrict_box_le_split_error h.joint_uniform_fst h.indep_generated_of_disjoint_supports (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hX v).idempotent_fixes_image h.joint_uniform_fst) s)
      (fourier_kernel_fixed_over_variable (C := C) (fun v _ => (hY v).idempotent_fixes_image h.snd) s) θ n₁ (c₁ ▸ baseSectionNormSq A h.joint_uniform_fst)
    rw [hDifferenceCompatibleWithTest B h.snd, (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hTargetNonpositiveOnFixed B h.snd), radial_norm_zero, mul_zero] at sq
    simp_all
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.joint_uniform_add_fiberwise id)]
  simp [fun v => le v E E' hE]

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}
variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

/-- Subtracting the test theta weight from the two successor profiles leaves the upper window profile with a bump on the main line only. -/
theorem cross_window_successor_weights_sub_theta (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (h' : DigitFiltrations.FlatLocus p η' l')
    (hA : truncateAtLevel η' l' ⊆ S) (i : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    successorDigitWeight η l j (recoverAtThreePoints p l') (S.indicator mainLineWeight) i μ - thetaSeries η' l' =
        successorDigitWeight η l j (windowUpperNNReal η' l') (windowBump η' l') i μ ∧
      successorDigitWeight η l j (recoverAtThreePoints p l') (S.indicator otherLineWeight) i μ - thetaSeries η' l' =
        successorDigitWeight η l j (windowUpperNNReal η' l') 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have hθ : S.indicator mainLineWeight μ - thetaSeries η' l' = windowBump η' l' μ := by
    by_cases hw : μ ∈ truncateAtLevel η' l'
    · rw [Set.indicator_of_mem (hA hw), hp]
    · have z : windowBump η' l' μ = 0 := by simpa [hw] using (h'.bump_le_and_pos_iff_mem μ).2
      rw [z] at hp ⊢
      exact tsub_eq_zero_of_le ((Set.indicator_le_self S mainLineWeight μ).trans (tsub_eq_zero_iff_le.1 hp))
  have := tsub_eq_zero_of_le ((Set.indicator_le_self S otherLineWeight μ).trans hm)
  unfold successorDigitWeight
  by_cases hw : μ ∈ truncateAtLevel η l <;> split_ifs <;> simp_all [windowIndicator, recover_at_three_points_eq_upper_add h']

def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (a b : PrimePowerCoordinateModule p j) : O.T.N.F :=
  windowUpperNNReal η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowBump η' l') (reduceFinsuppModPrime a)
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  degreeDefect D η l j (windowUpperNNReal η' l') (windowBump η' l') (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j (windowUpperNNReal η' l') 0 (evenResidueInput p j 1)
variable [W.IsDense]
variable (D) in
/-- The endpoint convolution for a second window together with the scaled base equals the convolution of its main and secondary line lifts. -/
theorem cross_window_endpoint_conv_eq_box (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (h : DigitFiltrations.FlatLocus p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
    c • pairWindowBaseFiltration D η l j X Y ⊞₂
        endpointDigitPlaneConvolution D η l j (S.indicator fun _ => l'.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
      degreeDefect D η l j c (S.indicator mainLineWeight) (carrylessLinearPairCombination 1 6 X Y) ⊞₂ degreeDefect D η l j c (S.indicator otherLineWeight) (carrylessLinearPairCombination 1 2 X Y) := by
  have hw : MeasurableSet (truncateAtLevel η l) := measurableSet_Ioo
  have hMainCarrylessInputUniform := joint_uniform_swap (carryless_linear_pair_uniform_of_ne one_ne_zero 6 hE)
  have hOtherCarrylessLineDecomposition : carrylessLinearPairCombination (-4) 1 Y (carrylessLinearPairCombination 1 6 X Y) = carrylessLinearPairCombination 1 2 X Y := funext fun ω => by
    simp [carrylessLinearPairCombination]
    module
  have hCarrylessLinesJointUniform :=
    joint_uniform_swap (hOtherCarrylessLineDecomposition ▸ carryless_linear_pair_uniform_of_ne (neg_ne_zero.2 (four_ne_zero_of_flat_locus h)) 1 hMainCarrylessInputUniform)
  obtain ⟨hCompanionInputUniform, hOtherCarrylessInputUniform, -⟩ := locally_uniform_pair_iff.1 hCarrylessLinesJointUniform
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsDigitWeight p (ω i) := fun i => (isDigitWeight_windowIndicator η l).isLeftConst_ite_le _
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsDigitWeight p a → ∀ i, IsDigitWeight p (if i = m then a else 0) :=
    fun ha i => ha.isLeftConst_ite_le _
  have V : pairWindowBaseFiltration D η l j X Y =
      weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 6 X Y) ⊞₂ weightedDigitFiltration D (j + 1) ω (carrylessLinearPairCombination 1 2 X Y) := by
    obtain ⟨hFirstMarginalUniform, hSecondMarginalUniform, -⟩ := locally_uniform_pair_iff.1 hE
    rw [pairWindowBaseFiltration, windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hFirstMarginalUniform,
      weighted_digits_up_eq_zero_extend j.le_succ (fun _ => isDigitWeight_windowIndicator η l) hSecondMarginalUniform]
    refine (weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6).symm.trans ?_
    rw [cone_box_comm, ← weighted_digits_box_carryless_shear D hω hω (fun _ _ _ => le_rfl) hMainCarrylessInputUniform
      (neg_ne_zero.2 (four_ne_zero_of_flat_locus h)) 1, hOtherCarrylessLineDecomposition, cone_box_comm]
  have filtrationEntropyProfile : ∀ γ : ℝ → ℝ≥0, successorDigitWeight η l j c (S.indicator γ) = c • ω +
      ((fun i => if i = 0 then (S \ truncateAtLevel η l).indicator γ else 0) +
        fun i => if i = j then (S ∩ truncateAtLevel η l).indicator γ else 0) := fun γ => by
    funext i
    rw [successorDigitWeight, add_assoc, (indicator_mul_window_and_complement S γ).1, (indicator_mul_window_and_complement S γ).2]
    aesop
  have q₁ := hb.hp.nonneg_memLp_indicator (hS.diff hw)
  have q₂ := hb.hm.nonneg_memLp_indicator (hS.diff hw)
  have q₃ := hb.hp.nonneg_memLp_indicator (hS.inter hw)
  have hOtherRestrictedWeightAdmissible := hb.hm.nonneg_memLp_indicator (hS.inter hw)
  have hc : ∀ i, IsDigitWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsDigitWeight p (γ i)) → (∀ i, IsDigitWeight p (δ i)) →
      ∀ i, IsDigitWeight p ((γ + δ) i) := fun hγ hδ i => (hγ i).add (hδ i)
  rw [degreeDefect, degreeDefect, filtrationEntropyProfile, filtrationEntropyProfile,
    (weighted_pair_add_box_and_pairing D hc hc (add (one q₁) (one q₃)) (add (one q₂) (one hOtherRestrictedWeightAdmissible)) hCarrylessLinesJointUniform).1,
    (weighted_pair_add_box_and_pairing D (one q₁) (one q₂) (one q₃) (one hOtherRestrictedWeightAdmissible) hCarrylessLinesJointUniform).1, (weighted_digits_add_smul_pairing hω hω c hCompanionInputUniform).2.1,
    (weighted_digits_add_smul_pairing hω hω c hOtherCarrylessInputUniform).2.1, ← smul_box_distrib, ← V, weighted_digits_single_weight D j.succ_pos _ hCompanionInputUniform,
    weighted_digits_single_weight D j.succ_pos _ hOtherCarrylessInputUniform, weighted_digits_single_weight D j.lt_succ_self _ hCompanionInputUniform,
    weighted_digits_single_weight D j.lt_succ_self _ hOtherCarrylessInputUniform, endpointDigitPlaneConvolution, (indicator_mul_window_and_complement _ _).1,
    (indicator_mul_window_and_complement _ _).2, hb.specialFiberSingleDigitFiltration D (hS.diff hw) (uniform_digit_of_lt_length hE j.succ_pos),
    hb.specialFiberSingleDigitFiltration D (hS.inter hw) (uniform_digit_of_lt_length hE j.lt_succ_self)]
  simp only [digit_carryless_linear_pair_combination _ _ _ _ j.succ_pos, digit_carryless_linear_pair_combination _ _ _ _ j.lt_succ_self]
  rfl
variable (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
variable {O} {u Φ : W.M.F}
theorem projectiveConvolution (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)))
        (6 : ZMod p)) := by
  have hE := two_standard_residue_inputs_uniform g zero_ne_one
  have ex := hx.is_equivariant_replication_family.eqv
  have ny := regular_filtration_nnreal_smul (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family l'.toNNReal
  have fix : ∀ v, IsFixedOverVariable (commonRefinement _ _) (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) _ _ v) := fun v =>
    (product_filtration_fixed_by_pair ex ny.eqv (projective_pair_uniform_and_equivalent hE v).1).mono (projective_pair_uniform_and_equivalent hE v).2.1
  refine ⟨((is_fiber_cone_variable_fixed _).fib _ _ _ fun v _ => fix v).mono hg.local_of_determined_by, eventually_matched_of_coordinate_span_eq h hG hg.sp ?_, ?_, ?_,
    ?_⟩
  · convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p) (fun v _ => (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    simp [constant_coordinate_weights_pair zero_ne_one, recoverAtThreePoints]
  · rw [hx.embedding_preserves_plane_convolution h hG, hb.projectiveConvolution _ _ _ _ (basis_coordinates_independent g zero_ne_one) S hS, hg.main_line_reduction_eq_first_basis, hg.other_line_reduction_eq_second_basis,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 _ _ hg.sp, ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (three_point_card h).ge (six_not_mem_projective_test_nodes h)).1
    have n₂ := pair_matrix_equiv_residue_digit_model D (by linarith [h.seven_le_prime]) hE (is_unit_test_slope_matrix h)
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hp.nonneg_memLp_indicator hS))
      (successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := recoverAtThreePoints p l') (hb.hm.nonneg_memLp_indicator hS))
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ (is_unit_test_slope_matrix h)).1
    simp [frameTruncationSum, finset_box_fold_split_two, hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at e
    rw [cross_window_endpoint_conv_eq_box D hb h hS _ hE, frameTruncationSum, finset_box_fold_split_two] at n₁
    rw [hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one] at n₂
    simp only [testSlopeMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_digit_of_prime_power_one, zero_digit_eq_residue_of_val] at n₂
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n₁ (relative_equiv_symm n₂)
  · obtain ⟨-, hCompanionInputUniform, iA⟩ := locally_uniform_pair_iff.1 (base_pair_with_third_uniform (p := p) (j := j))
    have i := iA.mono hg.local_of_determined_by fun _ _ e => e
    obtain ⟨hFirstMarginalUniform, -, iX⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (locally_uniform_pair_iff.2 ⟨joint_uniform_swap hE, hCompanionInputUniform, i.mono (determined_by_of_comp _ Prod.swap) fun _ _ e => e⟩))
    obtain ⟨τ, t₁, t₂⟩ := exists_rename_by_dependent_equiv hFirstMarginalUniform iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evalEvenResidueVector (basisImage g 0) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 0) ω + evenResidueInput p j 2 ω := congrFun t₁
    have hRenamingFixesSecondBasisEval : ∀ ω, evalEvenResidueVector (basisImage g 1) (τ.1.symm ω) = evalEvenResidueVector (basisImage g 1) ω := fun ω =>
      congrArg Prod.fst (congrFun t₂ ω)
    have tileEnd : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tileEnd, ?_⟩
    iterate 2 · funext ω
                simp only [hg.even_input_zero_eq_main_line_eval, hg.even_input_one_eq_other_line_eval, Function.comp_apply, tX, hRenamingFixesSecondBasisEval]
                ring
    rw [cone_box_comm, recoverAtThreePoints, ← fiber_box_indep_scaled_partition hCompanionInputUniform i.symm _ _ fun v _ => fix v]
    refine (is_fiber_cone_common_fixed {τ}).fib _ _ _ (fun v statusFlagWeight _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 statusFlagWeight
    obtain ⟨hEvenBasisCoordinateUniform, fL, -⟩ := projective_pair_uniform_and_equivalent hE (s : OnePoint (ZMod p))
    obtain ⟨hMainBasisEvalUniform, hOtherBasisEvalUniform, -⟩ := locally_uniform_pair_iff.1 hEvenBasisCoordinateUniform
    have projectiveTransportWitness : renameDigits τ (projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) =
        fun ω => projectiveLinearDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p)) ω + evenResidueInput p j 2 ω := by
      funext ω
      simp [projectiveLinearDigit, tX, hRenamingFixesSecondBasisEval]
      ring
    rw [e, Function.Embedding.coeFn_mk, indexedStep, smul_box_eq, smul_box_eq, ex τ _ hMainBasisEvalUniform, ny.eqv τ _ hOtherBasisEvalUniform,
      smul_comm, smul_partitionFiltration τ hCompanionInputUniform.1, tileEnd, projectiveTransportWitness,
      show renameDigits τ (projectiveComplementDigit (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)) (s : OnePoint (ZMod p))) = _ from funext hRenamingFixesSecondBasisEval,
      cone_box_comm (x _), cone_box_comm (x _)]
    exact box_shift_eq_with_independent_padding ex hx.le (locally_uniform_pair_iff.2 ⟨hEvenBasisCoordinateUniform, hCompanionInputUniform, i.mono fL fun _ _ e => e⟩)
      (ny.replication_bound _ hOtherBasisEvalUniform) (ny.eqv.idempotent_fixes_image hOtherBasisEvalUniform)
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l')
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j η' l')
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ
omit h hG in
theorem ConfigurationConvergence.replication_bound (hΦ : ConfigurationConvergence O η' l' u Φ) : IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨_, _, R⟩ := exists_finite_digit_comparison_frame W j 2
  have adm := @successor_digit_weight_admissible p _ η l j (windowUpperNNReal η' l')
  have a := adm (isDigitWeight_windowBump η' l')
  have b := adm (.const 0)
  have reg := @weighted_digit_filtration_regular p _ W D _ (j + 1)
  have d := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  simpa using IsReductionCompatible.replication_bound R.opposite_pairs
    (R.opposite_pairs.is_split_along_box (R.weighted_even_digit_opposite_compatible D a two_pos)
      (R.weighted_even_digit_opposite_compatible D b one_lt_two)) ((R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
      (d.fixed_off_of_depends_on (product_filtration_fixed_by_pair (reg a).eqv (reg b).eqv d.unitIntervalMeasure))).trans hΦ.tendsto_of_approximation)
    (product_filtration_nonnegative (reg a) (reg b) d.unitIntervalMeasure) R.inv 0
theorem ConfigurationConvergence.move (hΦ : ConfigurationConvergence O η' l' u Φ) (g : PrimePowerFinitaryAut p j) :
    asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} (windowUpperNNReal η' l') ∧
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • Φ) = gradedWindowPair O η' l' (basisImage g 0) (basisImage g 1) ∧
      (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
  refine ⟨by simpa using coordinateMatchedClosure.move h hG hΦ.mem_coordinate_matched_closure g, ?_, by simpa [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock] using hΦ.on⟩
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant, ← SuccessorFiltrationRealization.gradedTarget, hΦ.gradedTarget]
  simp [gradedWindowPair, ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 0), ← act_on_graded_lifted_vector h hG g (reduced_standard_basis_ne_zero 1),
  ← O.realization_step_equivariant h hG (isDigitWeight_windowBump η' l') g (reduced_standard_basis_ne_zero 0), SubspaceSystemAction.actOnFiltration2, RankedSubspaceSystem.map_filtration_convolution, RankedSubspaceSystem.map_filtration_smul]
theorem ConfigurationConvergence.flat (hΦ : ConfigurationConvergence O η' l' u Φ) (i : ℕ) :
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
  have hd : Disjoint ({0, 1} : Finset ℕ) {r, s} := by aesop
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
  rw [swap.1, swap.2.1]
  let g := shearBaseIntoFresh p j i
  have ind (g : PrimePowerFinitaryAut p j) := basis_coordinates_independent g (show 0 ≠ r by omega)
  have li₀ := ind 1
  simp [basisImage] at li₀
  have li := ind g
  have nz := b ▸ reduced_basis_image_ne_zero g 1
  rw [a, c] at li
  have orth {a b} ha hb :=
    O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (digit_orthogonal_of_graded_box O h hG (a := a) (b := b) ha hb)
  have n := @reduced_standard_basis_ne_zero p _ j
  have k := orth (n r) (n s)
  have grad := graded_target_box_of_two_basis_pairs h hG (O := O)
  have e₁ := grad g 0 1 r s
  simp (disch := omega) only [g, a, b, fixed, evalEvenResidueVector, hom_eval_add] at e₁
  have le := (hG.up_filtration_properties h j.le_succ).2.1
  have u := lifted_prime_power_family_equivariant h hG
  have e := product_filtration_mono u u u.eqv u.eqv le le _ _
    ((even_residue_pair_digit_relation zero_ne_one).commonRefinement
      (even_residue_pair_digit_relation (show r ≠ s by omega))
      (even_coordinate_pair_support_disjoint (by omega))).unitIntervalMeasure
  have hψ := @isDigitWeight_windowBump p _ η' l'
  simp [gradedWindowPair]
  rw [box_exchange_of_separating_coordinate hψ (orth (by simpa using li.ne_zero 0) nz) k li (i := 0),
    box_exchange_of_separating_coordinate hψ (orth (n 0) (n 1)) k li₀ (i := 0),
    reduce_residue_vector_add, O.Z.vector_basis_shear_box hψ li₀, ← smul_box_distrib, ← smul_box_distrib, e₁.trans ((congrArg O.gradedTarget e).trans (grad 1 0 1 r s).symm)] <;>
    first | rfl | simp [reduce_residue_vector_add, reduce_residue_basis_vector]
theorem ConfigurationConvergence.idempotent_fixes_image (hΦ : ConfigurationConvergence O η' l' u Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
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
  have s := transformed_even_pair_block_is σ zero_ne_one
  rw [a, b] at s
  have hx := (DigitBlock.partition_iff_of_coordPartition (s.symm.trans rel.is) (off_block_setoid_eq_of_pair_images (by omega) c d f) _).1
    (hΦ.move h hG _).2.2
  have t := transformed_even_pair_block_is (τ * σ) zero_ne_one
  simp only [(img a).trans A, (img b).trans B, hom_eval_add] at t
  have off := off_block_setoid_eq_of_pair_images (by omega) ((img c).trans (fix 0 (by omega) (by omega)))
    ((img d).trans (fix 1 (by omega) (by omega))) fun l a b c d ↦ (img (f l a b c d)).trans (fix l c d)
  have hy := smul_eq_self_of_block_fiber_preserving (hΦ.move h hG _).2.2
    (fun ω ↦ t ▸ by
      simpa only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
        using! (congrFun (congrArg₂ (· + ·) hγ (Renaming.rename_eq_of_disjoint_support r hJ.symm rel.dependsOn_of_digit_relation)) (γ.1 ω)).symm)
    fun a b e ↦ off ▸ compl_coord_partition_rename_disjoint r hJ (off ▸ e)
  have fl := hΦ.flat h hG m
  have e := congrArg (γ • ·) fl
  rw [smul_box_eq, smul_box_eq, hy, standard_block_on_iff_supported.1 hx γ J r hJ] at e
  have away := hΦ.on.complCoordPartition h₀
  apply dist_eq_zero.1
  rw [← (box_dist_assoc_of_away (hΦ.replication_bound.g _) hx
    (standard_block_outside_iff.2 (away.g r hJ)) (standard_block_outside_iff.2 away)).1,
    cone_box_comm _ (γ • Φ), cone_box_comm _ Φ, ← e, fl, dist_self]
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second (hΦ : ConfigurationConvergence O η' l' u Φ) : Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 2) =
    asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) := by
  have K := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have mem : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  have R a := K.smul (windowUpperNNReal η' l') _ (mem a)
  have e₀ : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have e₁ : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (coordinateSwapAutomorphism p j 1 2)
  have hm' := coordinateMatchedClosure.mem_closure_of_shear_matched (coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) e₀ e₁) hm)
  have M := coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure
  have k a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
  have E a b := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero a) (reduced_standard_basis_ne_zero b))
  obtain ⟨u₀, -, ind⟩ := locally_uniform_pair_iff.1
    (base_pair_with_third_uniform.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _)) : IsLocallyUniform (commonRefinement (evenResidueInput p j 0) (evenResiduePair p j 1 2)))
  have L := lifted_prime_power_family_equivariant h hG
  have f a := L.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation a).unitIntervalMeasure
  have f₁ := (f 1).mono (determined_by_pair_left _ (evenResidueInput p j 2))
  have f₂ := (f 2).mono (determined_by_pair_right (evenResidueInput p j 1) _)
  apply O.embedding_inj_on_matched_closure h hG (K.box _ M _ (R 2)) (K.box _ hm' _ (R 1))
  rw [O.embedding_box_on_matched_closure h hG M (R 2), O.embedding_box_on_matched_closure h hG hm' (R 1), O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul,
    hΦ.gradedTarget, hgr, e₀, e₁, gradedWindowPair, gradedWindowPair, digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (E 0 1) (k 2) (reduced_standard_basis_ne_zero 0),
    digit_orthogonal_box_assoc (isDigitWeight_windowBump η' l') (E 0 2) (k 1) (reduced_standard_basis_ne_zero 0), ← smul_box_distrib, ← smul_box_distrib, ← O.embedding_box_on_matched_closure h hG (mem 0) (mem 1),
    ← O.embedding_box_on_matched_closure h hG (K.box _ (mem 0) _ (mem 1)) (mem 2), ← O.embedding_box_on_matched_closure h hG (mem 0) (mem 2),
    ← O.embedding_box_on_matched_closure h hG (K.box _ (mem 0) _ (mem 2)) (mem 1),
    ← (box_dist_assoc_of_indep ind (L.replication_bound _ u₀) (f 0) f₁ f₂).2,
    ← (box_dist_assoc_of_indep ind (L.replication_bound _ u₀) (f 0) f₂ f₁).2, cone_box_comm (G.up _ (evenResidueInput p j 1))]
theorem ConfigurationConvergence.split (hΦ : ConfigurationConvergence O η' l' u Φ) :
    Φ = windowUpperNNReal η' l' • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := by
  have n := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) (windowUpperNNReal η' l')
  have A i := n.replication_bound _ (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have B i := n.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have hfix := hΦ.idempotent_fixes_image h hG
  have e := congrArg (projFixedOverVariable (evenResiduePair p j 0 1)) (hΦ.box_lifted_third_eq_swap_box_second h hG)
  set g := asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2)
  have σ₀ : renameDigits g (evenResidueInput p j 0) = evenResidueInput p j 0 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 0))
  have σ₁ : renameDigits g (evenResidueInput p j 1) = evenResidueInput p j 2 :=
    (rename_even_eval_eq_eval_aut _ _).trans (congrArg evalEvenResidueVector (coordinate_swap_apply_basis 1 2 1))
  have hTransportedSupportFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (g • Φ) := by
    rw [evenResiduePair, ← σ₀, ← σ₁]
    exact hfix.smul _
  have keep := smul_proj_over_variable g (evenResidueInput p j 0) Φ
  rw [σ₀, IsGridStep.stabilizer_fixed_project _ Φ _ σ₀] at keep
  rwa [cone_box_comm, cone_box_comm (_ • Φ),
    proj_box_eq_proj_right_of_indep (locally_uniform_pair_iff.1 base_pair_with_third_uniform).2.2.symm (fun _ _ e => e) (A 2) (B 2) hfix,
    HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed hfix,
    proj_over_eq_of_mutual_determination (Z := evenResiduePair p j 0 1) (Z' := evenResiduePair p j 1 0) (determined_by_of_comp _ Prod.swap)
      (determined_by_of_comp _ Prod.swap),
    proj_joint_box_of_indep (locally_uniform_pair_iff.1 (joint_uniform_rotate_triple base_pair_with_third_uniform)).2.2 (determined_by_pair_left _ _) (A 1) (B 1) hTransportedSupportFixed, ← keep] at e
theorem ConfigurationConvergence.lift (hΦ : ConfigurationConvergence O η' l' u Φ) (h' : DigitFiltrations.FlatLocus p η' l') {a a' : ℝ → ℝ≥0}
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') a a' u) :
    O.Lift (windowUpperNNReal η' l') (windowBump η' l') (extendOnVariableOrbit (evenResidueInput p j 0) (projFixedOverVariable (evenResidueInput p j 0) Φ)) := open HasIteratedValuationContraction in by
  have hψ := isDigitWeight_windowBump (p := p) η' l'
  have L := lifted_prime_power_family_equivariant h hG
  have hScaledLiftEquivariant := regular_filtration_nnreal_smul L (windowUpperNNReal η' l')
  have split := hΦ.split h hG
  have U : ∀ i, G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 := lifted_basis_mem_shear_closure h hG O 1
  obtain ⟨u₀, u₁, ind⟩ := locally_uniform_pair_iff.1 (@even_residue_pair_digit_relation p _ j 0 1 zero_ne_one).unitIntervalMeasure
  have a₁ := hScaledLiftEquivariant.replication_bound _ u₁
  have b₁ := hScaledLiftEquivariant.eqv.idempotent_fixes_image u₁
  have f₀ := IsGridStep.stabilizer_fixed_project (evenResidueInput p j 0) Φ
  obtain ⟨eqv, hOrbitExtensionAtBase⟩ := orbit_extension_equivariant_of_uniform u₀ f₀
  set q₀ := projFixedOverVariable (evenResidueInput p j 0) Φ
  set q := extendOnVariableOrbit (evenResidueInput p j 0) q₀
  have n₀ := (nonpositive_on_fixed_iff_proj_eq_zero _).2 (by
    rw [← (invariant_part_box_of_indep ind.symm a₁ b₁ f₀).1, ← split]
    exact (nonpositive_on_fixed_iff_proj_eq_zero _).1 hΦ.replication_bound)
  have is_equivariant_replication_family : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, hOrbitExtensionAtBase]
    exact n₀.g g⟩
  have pairCompatibility := O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero 0)
  have hLiftPairingFormula E (hL : IsLocallyUniform E) : conePairing (q E) (G.up (j + 1) E) = windowUpperNNReal η' l' * (j * windowLogWidth η) := by
    obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    rw [← eqv g _ u₀, ← L.eqv g _ u₀, pairing_smul_eq, hOrbitExtensionAtBase,
      ← indep_box_pairing_eq_right ind.symm a₁ b₁ f₀ (L.eqv.idempotent_fixes_image u₀), ← split]
    rw [← O.embedding_pairing_on_matched_closure h hG (coordinateMatchedClosure.mem_closure_of_shear_matched hΦ.mem_coordinate_matched_closure) (U 0), hΦ.gradedTarget, gradedWindowPair, cone_pairing_comm, MetricCone.FlatLocus.pairing_sum_le_pairing_box (O.Z.opposite_pairs hψ (coordinate_functional_admissible 0) (d := reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (by simp [reduce_residue_basis_vector])) (flat_locus_of_nonzero_digit_coordinate hψ (O.Z.is_fiber_cone_digit_orthogonal.cone.smul _ _
        (digit_orthogonal_of_graded_box O h hG (reduced_standard_basis_ne_zero 0) (reduced_standard_basis_ne_zero 1))) (by simp [reduce_residue_basis_vector]))
        (flat_locus_of_nonzero_digit_coordinate hψ pairCompatibility (by simp [reduce_residue_basis_vector])), (pairCompatibility.filtrationEntropyProfile hψ).1 _ (reduced_standard_basis_ne_zero 0), cone_pairing_smul_right,
      cone_box_comm, pairing_left_box, embedding_preserves_filtration_norm, lifted_digit_norm_sq h hG u₀,
      O.embedding_pairing_on_matched_closure h hG (U 0) (U 1)]
    simp [lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun E => windowUpperNNReal η' l' • kernelPartitionFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i₂⟩ := locally_uniform_pair_iff.1 (@base_pair_with_third_uniform p _ j)
    have plus := (stabilizer_fixed_box
          ((stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer secondTableWidth.1) (recoverAtThreePoints p l')).mono (determined_by_pair_right _ _))
          (hu.fix.mono (determined_by_pair_left _ _))).fixed_over_finite_digits_of_local base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ plus (thetaSeries η' l')
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i₂.symm hu.fix (recover_at_three_points_eq_upper_add h' ▸ le_add_self), recover_at_three_points_eq_upper_add h',
      add_tsub_cancel_right, hΦ.cut (hΦ.idempotent_fixes_image h hG), split, ← hOrbitExtensionAtBase, smul_box_eq, smul_box_eq, smul_comm,
      smul_comm τ, smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u₀, L.eqv τ _ u₁, t₀, t₁, t₂, cone_box_comm,
      cone_box_comm (_ • kernelPartitionFiltration W _)] at e
    have u₃ : IsLocallyUniform (commonRefinement (commonRefinement (evenResidueInput p j 1) fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) (evenResidueInput p j 2)) :=
      uniform_comp_bijective base_pair_with_third_uniform (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hSecondBaseInputUniform := u₃.joint_uniform_fst.snd
    obtain ⟨-, hRotatedPairUniform, i₁⟩ := locally_uniform_pair_iff.1 (joint_uniform_rotate_triple (@base_pair_with_third_uniform p _ j))
    have hPartitionFiltrationFixed : IsFixedOverVariable (evenResiduePair p j 0 2) (windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2)) :=
      (stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer secondTableWidth.1) _).mono (determined_by_pair_right _ _)
    have hFirstInputLiftFixedOverPair := (eqv.idempotent_fixes_image u₀).mono (determined_by_pair_left _ (evenResidueInput p j 2))
    have hSummedInputLiftFixed := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono (determined_by_of_comp (evenResiduePair p j 0 2) fun x => x.1 + x.2)
    have cancel {y y'} hy hy' :=
      box_dist_assoc_of_indep i₁ (y := y) (y' := y') a₁ b₁ hy hy'
    have base : (q fun ω => evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) =
        q (evenResidueInput p j 0) ⊞₂ windowUpperNNReal η' l' • kernelPartitionFiltration W (evenResidueInput p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel (stabilizer_fixed_box hSummedInputLiftFixed hPartitionFiltrationFixed) (stabilizer_fixed_box hFirstInputLiftFixedOverPair hPartitionFiltrationFixed)).1,
        (cancel hSummedInputLiftFixed hPartitionFiltrationFixed).2, (cancel hFirstInputLiftFixedOverPair hPartitionFiltrationFixed).2, ← e, dist_eq_zero, cone_box_comm _ (q _), cone_box_comm _ (q _)]
      exact (box_shift_eq_with_independent_padding hScaledLiftEquivariant.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul (windowUpperNNReal η' l')) u₃
        (is_equivariant_replication_family.replication_bound _ hSecondBaseInputUniform) (eqv.idempotent_fixes_image hSecondBaseInputUniform)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq hRotatedPairUniform hE
    obtain rfl : renameDigits g (evenResidueInput p j 0) = E := congrArg (Prod.fst ∘ ·) hg
    obtain rfl : renameDigits g (evenResidueInput p j 2) = E' := congrArg (Prod.snd ∘ ·) hg
    have := congrArg (g • ·) base
    simp [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u₀, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨hψ, is_equivariant_replication_family, le, hLiftPairingFormula, ?_, fun L hL => ?_⟩
  · have hOrbitLiftMemShearClosure := hOrbitExtensionAtBase ▸ mem_shear_closure_of_eventually_matched (eventually_matched_single_of_pairing h hG 1 0 eqv le hLiftPairingFormula)
    have mG := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1.smul (windowUpperNNReal η' l') _ (U 1)
    have e := (congrArg O.gradedTarget split).trans (O.embedding_box_on_matched_closure h hG mG hOrbitLiftMemShearClosure)
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off {y : W.M.F} (hy : IsFixedOverVariable (evenResidueInput p j 0) y) : (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W y := by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 (((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hy).complCoordPartition (by simp [even_residue_coord_eq_iff]))
    have par {y} hy := (compatible_of_opposite_pair_member (x := y) opposite_pairs hy).flat_locus_smul_directions (windowUpperNNReal η' l')
    have hSpecialFiberCompatible a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul (windowUpperNNReal η' l') _ (O.lifted_vector_is_negligible h hG (reduced_standard_basis_ne_zero a))
    rw [O.embedding_preserves_nnreal_smul, hΦ.gradedTarget, gradedWindowPair, smul_box_distrib, ← digit_orthogonal_box_assoc hψ (hSpecialFiberCompatible 0) (hSpecialFiberCompatible 1) (reduced_standard_basis_ne_zero 0),
      cone_box_comm _ (O.gradedTarget q₀)] at e
    rw [hOrbitExtensionAtBase, ← reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← MetricCone.FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs (windowUpperNNReal η' l'))
      (par (pairwise_split _ (off f₀)).1) (par ((opposite_compatible_set_is_cone opposite_pairs).box _ ((opposite_compatible_set_is_cone opposite_pairs).smul (windowUpperNNReal η' l') _ (pairwise_split _ (off (L.eqv.idempotent_fixes_image u₀))).1) _ ((O.weighted_line_compatible_with_erase h hG hψ 1 1 (reduced_standard_basis_ne_zero (j := j) 0)).1))), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := FiniteDigitModels.exists_renaming_of_fiber_card_eq u₀ hL
    have adm := @successor_digit_weight_admissible p _ η l j (windowUpperNNReal η' l')
    have p₁ := weighted_digit_filtration_regular (D := D) (j := j + 1) (adm hψ)
    have p₂ := adm (.const 0)
    rw [← eqv g _ u₀, ← truncation_sum_equivariant _ g _ u₀, degreeDefect, ← p₁.eqv g _ u₀, hOrbitExtensionAtBase]
    refine FiniteDigitModels.ray_equiv_rename_digits g
      (le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t => ?_) hΦ.tendsto_of_approximation.le) (ray_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have x₀ := stabilizer_fixed_smul (truncation_sum_nonnegative_and_fixed (W := W) u₀).2 t
    have x₁ := stabilizer_fixed_smul (truncation_sum_nonnegative_and_fixed (W := W) u₁).2 t
    have pr : ∀ {x y : W.M.F}, IsNonpositiveOnFixedPoints x → IsFixedOverVariable (evenResidueInput p j 1) x → IsNonpositiveOnFixedPoints (x ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 1)) →
        IsFixedOverVariable (evenResidueInput p j 0) y →
          projFixedOverVariable (evenResidueInput p j 0) ((x ⊞₂ y) ⊞₂ t • evenPairTruncationSum W j) = y ⊞₂ t • truncationSumFiltration W (j + 1) (evenResidueInput p j 0) :=
      fun hParallelToFirstPair fx hProjectionIndependentSummand hLeftFiltrationGenerated => by
        have hFixedLeftBox := stabilizer_fixed_box hLeftFiltrationGenerated x₀
        rw [evenPairTruncationSum, cone_box_comm (truncationSumFiltration W _ _), smul_box_distrib,
          (box_product_identities_of_indep ind.symm hParallelToFirstPair ((truncation_sum_nonnegative_and_fixed u₁).1.smul t) hProjectionIndependentSummand fx x₁ hLeftFiltrationGenerated x₀).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e => e) hProjectionIndependentSummand (stabilizer_fixed_box fx x₁) hFixedLeftBox,
          project_eq_self_of_stabilizer_fixed hFixedLeftBox]
    rw [← pr a₁ b₁
        (((((O.up_is_zero_weight_lift h hG).smul h hG (windowUpperNNReal η' l')).tendsto_of_approximation _ u₁).zmodBaseDigit u₁ hp (successor_digit_weight_admissible ((IsDigitWeight.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_digit_filtration_regular p₂).replication_bound _ u₁) ((weighted_digit_filtration_regular (D := D) p₂).eqv.idempotent_fixes_image u₁)
        (((relative_equiv_refl _ _).zmodBaseDigit u₁ hp p₂).1 t) (p₁.eqv.idempotent_fixes_image u₀), ← split,
      cone_box_comm (weightedDigitFiltration D _ _ (evenResidueInput p j 1))]
    exact ((lipschitzWith_proj_closed_convex ((fixed_over_variable_is_closed_cone (evenResidueInput p j 0)).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
variable (h' : DigitFiltrations.FlatLocus p η' l')
include h'
theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O η' l' u Φ := by
  have a := hb.hp.nonneg_memLp_indicator hS
  have a' := hb.hm.nonneg_memLp_indicator hS
  have w := @isDigitWeight_windowBump p _ η' l'
  have e := @reduced_standard_basis_ne_zero p _ j
  have d := @(digit_orthogonal_of_graded_box O h hG (e 0) (e 1)).filtrationEntropyProfile
  rcases isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime])
    (successor_digit_weight_admissible a) (successor_digit_weight_admissible a') (thetaSeries η' l')
    hu.fix hu.tendsto_of_approximation (ξ := windowPairModel D η l j η' l') $ by
      symm
      congr 1 <;> refine weighted_digits_eq_of_eq_on_interval D
        (fun i ↦ (successor_digit_weight_admissible ?_ i).subtractProfiles measurable_const)
        (successor_digit_weight_admissible ?_) (fun i _ _ t ↦ ?_) (even_residue_coordinate_digit_relation _).unitIntervalMeasure
      exacts [a, w, (cross_window_successor_weights_sub_theta hb h' hA i t).1,
        a', .const 0, (cross_window_successor_weights_sub_theta hb h' hA i t).2]
  with ⟨C, hc⟩
  choose r _ hr hx using hc
  set ξ := gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1) with hξ
  have G2 : radialNorm ξ ^ 2 = windowUpperNNReal η' l' ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (windowBump η' l' μ * windowBump η' l' μ : ℝ) ∂logDigitMeasure p := by
    rw [hξ, gradedWindowPair, radial_norm_sq_box, radial_norm_smul, mul_pow, graded_standard_pair_norm_sq O h hG, ← cone_pairing_self,
      O.Z.vector_pairing_eq_basis_pairing w w (e 0), O.slopeMeasure h hG, cone_pairing_smul_left, (d w).1 _ (e 0)]
    ring
  have R i : radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget (boxReplicatedPairComplement j (thetaSeries η' l') u i)) ξ := by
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
    erw [G2, ← O.slopeMeasure h hG, hξ, gradedWindowPair,
      O.embedding_box_on_matched_closure h hG
        (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).stepBoxUnion_mem_sublattice
        ((residue_pair_complement_shear_matched h hG i).smul h hG _).stepBoxUnion_mem_sublattice,
      O.embedding_preserves_nnreal_smul, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one,
      O.embedding_box_on_matched_closure h hG (M 0) (M 1), hu.gradedTarget, cone_pairing_comm]
    grw [← pairing_sum_le_pairing_box, ← OrthogonalFiltrationGeometry.pairing_box_translate_expand,
      ← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box,
      cone_pairing_smul_right (thetaSeries η' l'), cone_pairing_comm _ (_ ⊞₂ _),
      ← OrthogonalFiltrationGeometry.pairing_box_translate_expand]
    simp only [cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, graded_standard_pair_norm_sq O h hG,
      ← @reduce_residue_basis_vector p _ j,
      (d a).1 _ (e 0), (d a').1 _ (e 1),
      cone_pairing_comm (O.Z.F (windowBump η' l') _), (d w).1 _ (e 0),
      O.Z.vector_pairing_eq_basis_pairing a w (e 0)]
    grw [← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box]
    have hm := O.Z.measure_compl_digit_interval
    have E := integral_congr_ae $ Eventually.mono (mem_ae_iff.2 hm) fun _ ↦ hb.main_weight_mul_bump_eq h' hA
    rw [integral_add (by simpa using (w.mul w).integrable_of_moment_or_weight hm)
      ((w.integrable_of_moment_or_weight hm).const_mul _), integral_const_mul] at E
    simp (disch := omega) [← (@shear_fresh_into_base_images p j i).2.2, g, (O.totalValuation h hG w g _ 0).2, c,
      O.Z.pairing_F_F_eq_zero_of_independent a' w (basis_coordinates_independent g one_ne_zero),
      ↓E, recover_at_three_points_eq_upper_add h']
    linarith
  have W2 : radialNorm (windowPairModel D η l j η' l') ^ 2 = radialNorm ξ ^ 2 := by
    have h0 : IsDigitWeight p 0 := IsDigitWeight.const 0
    rw [G2, ← cone_pairing_self, windowPairModel, degreeDefect, degreeDefect, (weighted_pair_add_box_and_pairing D (successor_digit_weight_admissible w) (successor_digit_weight_admissible h0)
      (successor_digit_weight_admissible w) (successor_digit_weight_admissible h0) (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure).2, ← degreeDefect, ← degreeDefect,
      successor_digit_pairing h w w (even_residue_coordinate_digit_relation 0).unitIntervalMeasure, successor_digit_pairing h h0 h0 (even_residue_coordinate_digit_relation 1).unitIntervalMeasure]
    simp
    ring
  let v := boxReplicatedPairComplement j (thetaSeries η' l') u
  let b m := localSubspaceOrderHom fun i ↦ v (m+i)
  let δ (N : ℕ) := √(C / (N+1))
  have T : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  have M i : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} (windowUpperNNReal η' l')) (v i) := by
    refine eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i) ?_
    convert! (eventually_matched_of_coordinate_span_eq h hG (inward_shear_preserves_base_span i).symm hu.lift_eventually_shear_matched).box h hG
      ((residue_pair_complement_shear_matched h hG i).smul h hG (thetaSeries η' l'))
    simp [constant_coordinate_weights_pair zero_ne_one, recover_at_three_points_eq_upper_add h']
    abel
  have A m := IsEventuallyShearMatched.local_subspace_mem_closed h hG fun i ↦ M (m+i)
  have bound m N : dist (O.gradedTarget (b m N)) ξ ≤ δ N ∧ r m N ≤ δ N := by
    have L := pairing_lower_bound_barycenter (fun i ↦ R (m+i)) N
    erw [← embedding_preserves_matched_averages h hG O.T fun i ↦ (M (m+i)).stepBoxUnion_mem_sublattice] at L
    have e := dist_sq_eq_norm_sq_sub_pairing (O.gradedTarget (b m N)) ξ
    rw [embedding_preserves_filtration_norm] at e
    constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [hr m N]
  have tg m := tendsto_iff_dist_tendsto_zero.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (bound m N).1) T
  have iso m n i k := O.embedding_dist_eq_on_matched_closure h hG
    (A m i).stepBoxUnion_mem_sublattice (A n k).stepBoxUnion_mem_sublattice
  rcases cauchySeq_tendsto_of_complete (u := b 0) $ by
    simpa only [Metric.cauchySeq_iff, b, iso] using (tg 0).cauchySeq
  with ⟨Φ, t⟩
  have on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j I
    refine (common_fixed_set_is_closed_cone {γ}).2.mem_of_tendsto (t.congr_dist (f₂ := b m) $ by simpa only [b, iso, dist_self] using (tg 0).dist (tg m))
      (.of_forall fun N => ?_) γ rfl
    refine (uniform_barycenter_properties _ N).2.2.2 _ ((common_fixed_set_is_closed_cone {γ}).1.is_nonempty_closed_geodesic_convex (common_fixed_set_is_closed_cone {γ}).2) fun i _ _ e => ?_
    exact e ▸ complement_box_fixed_off_pair_union hu.fix _ (m + i) γ I hγ
      (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  have gt := tendsto_nhds_unique ((O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _).comp t) (tg 0)
  have mc : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l') := mem_closure_of_tendsto t (.of_forall (A 0))
  refine ⟨Φ, mc, gt, on, le_antisymm ?_ (ray_dist_nonneg ..), fun fix => ?_⟩
  · refine ge_of_tendsto' (by simpa using (tendsto_iff_dist_tendsto_zero.1 t).add (T.add T)) fun N ↦ (hx 0 N Φ on).trans ?_
    grw [dist_comm, add_assoc, (bound 0 N).2]
  · set P := restrictToDigitInterval W (thetaSeries η' l') u with hR
    have pr : ∀ i, P = projFixedOverVariable (evenResiduePair p j 0 1) (v i) :=
      fun i => by rw [hR, threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix, inward_shear_complement_eq_residue_sum]
                  rfl
    have cone := fixed_over_variable_is_closed_cone (X := W.M.F) (evenResiduePair p j 0 1)
    have h₁ : radialNorm P ^ 2 ≤ conePairing Φ P :=
      pairing_lower_bound_of_tendsto t fun N => pairing_lower_bound_barycenter (fun i => by
        rw [pr (0 + i)]
        exact (proj_closed_cone_properties cone.1 cone.2 _).2.1.ge) N
    have h₂ := (proj_closed_cone_properties cone.1 cone.2 (v 0)).2.2.2.2 Φ fix
    have h₃ := R 0
    rw [← projFixedOverVariable, ← pr 0] at h₂
    rw [← gt, embedding_preserves_filtration_norm,
      O.embedding_pairing_on_matched_closure h hG (M 0).stepBoxUnion_mem_sublattice (coordinateMatchedClosure.mem_closure_of_shear_matched mc)] at h₃
    exact (dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing Φ P])).symm
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} {G : PrimePowerFiltration W j}

/-- A constant successor lift on a containing set yields a bump lift for another flat window by restricting its projective test convolution. -/
theorem exists_cross_window_bump_lift [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l)
    (hG : IsDiscriminantCoprimePrime D η l j G) (h' : DigitFiltrations.FlatLocus p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η' l' ⊆ S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η' l')
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E => windowUpperNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open DigitFiltrations.FiniteDigitModels in by
  obtain ⟨g, hg⟩ := exists_test_slope_basis h
  obtain ⟨mainLineWeight, otherLineWeight, hb⟩ := exists_three_point_convolution_split h'
  have hu := CrossWindowConvolution.projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := CrossWindowConvolution.exists_limit_of_valuation_cauchy h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := two_standard_residue_inputs_uniform g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.exists_rename_pair_of_same_law hE
  have hG' := (lifted_prime_power_family_equivariant h hG).eqv.smul
  rw [← ProjectiveLiftEstimates.rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (hG' _) pl,
    ← hq.lift_box_eq_projective_pair h hG pl _ (is_unit_test_slope_matrix h) (6 : ZMod p)
      ((zero_digit_eq_residue_of_val 6).trans (by simp [testSlopeMatrix, zero_digit_of_prime_power_one])),
    hg.bundle_step_integral_eq_zero, hg.test_matrix_second_row_eq_even_input_one,
    (orbit_extension_equivariant_of_uniform (even_residue_coordinate_digit_relation 0).unitIntervalMeasure (IsGridStep.stabilizer_fixed_project _ Φ)).2,
    show indexedStep x _ (renameDigits σ _) (renameDigits σ _) = fun v => σ • indexedStep x _ _ _ v from
      funext fun v => (ProjectiveLiftEstimates.rename_projective_filtration_pair hx.is_equivariant_replication_family.eqv (hG' _) pl σ v).symm,
    ← smul_fiber_eq_fiber_smul, ← smul_restrictToDigitInterval _ (hu.fix.fixed_over_finite_digits_of_local base_pair_with_third_uniform.joint_uniform_fst.1),
    hΦ.cut (hΦ.idempotent_fixes_image h hG), cone_box_comm, ← hΦ.split h hG]

end Shukta.DigitFiltrationSynthesis
end
end
end
end
