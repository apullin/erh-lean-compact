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
  obtain ⟨u0, u1, -⟩ := locally_uniform_pair_iff.1 $ joint_uniform_of_unit_pair_matrix h hg
  have := substitutionPullback (D := D) (uniform_two_component_function h) g hg ![γ, γ'] (forall_fin_two.2 ⟨hγ, hγ'⟩) _
    (forall_fin_two.2 ⟨(weighted_digit_filtration_regular hγ).eqv.idempotent_fixes_image u0, (weighted_digit_filtration_regular hγ').eqv.idempotent_fixes_image u1⟩)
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
theorem even_residue_coordinate_digit_relation (l : ℕ) : DigitFiltrationRelations {evenResidueCoordinate p j l} (evenResidueInput p j l) := by
  refine ⟨LiftBasisCoordinates.standard_even_eval_uniform l, ?_⟩
  rw [evenResidueInput, evalEvenResidueVector, residueBasisVector, digit_linear_form_single_one]
  exact modular_digit_realizes_singleton_block SuccessorBasisFiltrations.two_le_succ_prime_power _
theorem even_residue_pair_digit_relation {a b : ℕ} (h : a ≠ b) : DigitFiltrationRelations (evenCoordinatePairSupport p j a b) (commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)) :=
  (even_residue_coordinate_digit_relation a).commonRefinement (even_residue_coordinate_digit_relation b) (Finset.disjoint_singleton.2 fun e ↦ h $ even_residue_coord_eq_iff.1 e)
omit [Fact p.Prime] in
theorem even_coordinate_pair_support_disjoint {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (evenCoordinatePairSupport p j a b) (evenCoordinatePairSupport p j c d) := by
  simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]
  omega
-- @[keep_shukta_api]
open ValuedFiltration in
/-- A finite digit comparison frame packages opposite reference filtrations controlling relative distances on coordinate pairs and compatibility with digit models and complements. -/
structure IsFiniteDigitComparisonFrame (W : PrimeFiberFilteredSystem p) (j d : ℕ) (Ξ oppositeFiltration : W.M.F) : Prop where
  opposite_pairs : IsOppositeFiltration Ξ oppositeFiltration
  inv : ∀ x : W.M.F, IsGloballyDigitFixed x → IsSplitAlongFiltration Ξ oppositeFiltration x ∧ conePairing Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, IsFixedOffCoordinates (evenCoordinatePairSupport p j a b) x →
    IsFixedOffCoordinates (evenCoordinatePairSupport p j a b) y →
    commonRayDistance Ξ x y = commonRayDistance (truncationSumFiltration W (j + 1) (evenResidueInput p j a) ⊞₂ truncationSumFiltration W (j + 1) (evenResidueInput p j b)) x y
  zmodBaseDigit : ∀ (D : SingleDigitFiltrationSystem W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsDigitWeight p (γ i)) → ∀ L, IsLocallyUniform L →
    (∀ i < j + 1, IsDeterminedBy (zmodBaseDigit p i ∘ L) fun ω (α : Fin d) ↦ zmodBaseDigit p i (evenResidueInput p j α ω)) →
    IsSplitAlongFiltration Ξ oppositeFiltration (weightedDigitFiltration D (j + 1) γ L)
  neg : ∀ I ⊆ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d, IsSplitAlongFiltration Ξ oppositeFiltration (digitSupportComplement W I)

variable [W.IsDense]
/-- Every finite coordinate range admits opposite reference filtrations satisfying the finite digit comparison conditions. -/
theorem exists_finite_digit_comparison_frame (W : PrimeFiberFilteredSystem p) [W.IsDense] (j d : ℕ) : ∃ Ξ oppositeFiltration, IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration := open Finset DigitProbabilityLemmas in by
  let E := evenResidueInput p j
  let J := prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  have hE : IsLocallyUniform fun ω (α : Fin d) ↦ E α ω := even_basis_family_uniform 1 Fin.valEmbedding
  obtain ⟨oppositeFiltration, opposite_pairs, ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported⟩, ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported⟩, -, hSingleDigitModelCompatible⟩ :=
    frame_truncation_has_opposite (W := W) hE $ by simpa [E, digit_linear_form_single_one evenIndexEmbedding] using prefix_digit_tuple_realizes_block evenIndexEmbedding hq d
  have secondCorePeriod y := compatible_with_invariant_of_opposite (p := y) opposite_pairs ⟨hReferenceTruncationNonnegative, hReferenceTruncationBlockSupported.finite_support_of_local_fixedness⟩ ⟨hReferenceOppositeNonnegative, hReferenceOppositeBlockSupported.finite_support_of_local_fixedness⟩
  obtain ⟨D⟩ := exists_uniform_digit_model (W := W)
  have C := opposite_compatible_set_is_cone opposite_pairs
  have split (D : SingleDigitFiltrationSystem W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
      {L} (hL : IsLocallyUniform L)
      (det : ∀ i < j + 1, IsDeterminedBy (zmodBaseDigit p i ∘ L) fun ω (α : Fin d) ↦ zmodBaseDigit p i (E α ω)) :=
    C.finsetBoxFold fun i hi ↦
      hSingleDigitModelCompatible i (mem_range.1 hi) _ $
        ((D.eqv _ $ hγ i).idempotent_fixes_image $ hL.comp $ equal_fiber_sizes_base_digit $ mem_range.1 hi).mono (det i $ mem_range.1 hi)
  have hCoordinateComplementsCompatible : ∀ I ⊆ J,
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (j + 1) fun α : Fin d ↦ E α) oppositeFiltration (kernelPartitionFiltration W $ restrictDigitCoordinates I) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ ↦ (secondCorePeriod _ fun g ↦ partitionFiltration_fixed_by_stabilizer
        (local_restrict_digit_coordinates ∅) g $ Subsingleton.elim _ _).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := mem_image.1 $ hI $ mem_insert_self _ _
      have basisPermutationAction := @even_residue_coordinate_digit_relation p _ j l
      have hd := disjoint_singleton_left.2 hn
      rw [insert_eq, partition_union_eq_box_of_disjoint hd, show kernelPartitionFiltration W (restrictDigitCoordinates {evenResidueCoordinate p j l}) = _ from basisPermutationAction.is.top]
      refine C.box _ ?_ _ (ih fun m hm ↦ hI $ mem_insert_of_mem hm)
      rw [← weighted_digits_one_eq_full (D := D) basisPermutationAction.unitIntervalMeasure]
      exact split D (fun _ ↦ .const 1) basisPermutationAction.unitIntervalMeasure
        fun _ _ _ _ e ↦ congrFun e ⟨l, mem_range.1 hl⟩
  have hTruncationSumSingletonSupported (α : ℕ) : IsFixedOffCoordinates {evenResidueCoordinate p j α} (truncationSumFiltration W (j + 1) $ E α) :=
    (even_residue_coordinate_digit_relation α).fixed_off_of_depends_on (truncation_sum_nonnegative_fixed (even_residue_coordinate_digit_relation α).unitIntervalMeasure).2
  refine ⟨_, oppositeFiltration, opposite_pairs, fun x hx ↦ (secondCorePeriod x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy ↦ ?_, fun D γ hγ L hL h ↦ split D hγ hL h,
    fun I hI ↦ ?_⟩
  · obtain ⟨𝒦, flat, mem, replication_bound⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2
      (x := fun α : Fin d ↦ truncationSumFiltration W (j + 1) $ E α) fun α ↦ truncation_sum_nonnegative_fixed $ (locally_uniform_pi_iff.1 hE).1 α
    have cone := flat.is_box_cone_of_additive_cone
    let i : Fin d := ⟨a, ha⟩
    let k : Fin d := ⟨b, hb⟩
    have ne : i ≠ k := fun e ↦ hab $ congrArg Fin.val e
    have := IsFlatSubcone.flat_box_interchange flat (mem i) flat.zero (mem k) $
      cone.finsetBoxFold (s := (univ.erase i).erase k) fun α _ ↦ mem α
    rw [box_zero_right, box_zero_left] at this
    rw [frameTruncationSum, ← insert_erase $ mem_univ i, ← insert_erase $ mem_erase.2 ⟨ne.symm, mem_univ k⟩,
      finset_box_fold_insert_of_mem_cone flat (by simp [ne]) fun i _ ↦ mem i,
      finset_box_fold_insert_of_mem_cone flat (by simp) fun i _ ↦ mem i]
    refine (congrArg (commonRayDistance · x y) this).trans $ relative_dist_unchanged_by_disjoint_box
      (J := ((univ.erase i).erase k).image fun α : Fin d ↦ evenResidueCoordinate p j (α : ℕ)) ?_
      (replication_bound _ $ cone.finsetBoxFold fun α _ ↦ mem α) ((fixed_off_is_closed_cone _).1.finsetBoxFold fun α ha1 ↦
        (hTruncationSumSingletonSupported α).mono $ singleton_subset_iff.2 $ mem_image_of_mem _ ha1)
      ((fixed_off_is_closed_cone _).1.box _ ((hTruncationSumSingletonSupported a).mono subset_union_left) _
        $ (hTruncationSumSingletonSupported b).mono subset_union_right) hx hy
    simp only [disjoint_left, mem_image, mem_erase, mem_union, mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ $ Fin.ext $ even_residue_coord_eq_iff.1 e, h₁ $ Fin.ext $ even_residue_coord_eq_iff.1 e]
  · rw [complement_eq_partition_box_union (J := J \ I) disjoint_sdiff, union_sdiff_of_subset hI]
    refine C.box _ (hCoordinateComplementsCompatible _ sdiff_subset) _ ?_
    have top := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 $ hCoordinateComplementsCompatible _ subset_rfl
    have par {x : W.M.F} (hx : (DigitBlock.replicatedSupport J).IsFinitelySupportedSubspace x) :=
      ((partition_and_support_complement_opposite (W := W) J).is_split_along_iff_pairing_sum_zero _).1
        (standard_block_on_iff_supported.1 hx).pairwise_split
    have p₁ := par hReferenceTruncationBlockSupported
    have p₂ := par hReferenceOppositeBlockSupported
    change ValuedFiltration.IsSplitAlongFiltration _ _ _
    rw [opposite_pairs.is_split_along_iff_pairing_sum_zero, cone_pairing_comm $ digitSupportComplement W _, cone_pairing_comm $ digitSupportComplement W _]
    rw [cone_pairing_comm $ kernelPartitionFiltration W _, cone_pairing_comm $ kernelPartitionFiltration W _] at top
    linarith
end
section
variable {j : ℕ}

/-- Pairs the residue inputs at two even embedded coordinates. -/
abbrev evenResiduePair (p j a b : ℕ) : DigitSampleSpace → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := commonRefinement (evenResidueInput p j a) (evenResidueInput p j b)

/-- Expands both even residue inputs into their base prime digit tuples. -/
def evenDigitTuplePair (p j a b : ℕ) [Fact p.Prime] :=
  Prod.map (restrictZModDigitCoordinates p (j + 1)) (restrictZModDigitCoordinates p (j + 1)) ∘ evenResiduePair p j a b

/-- Gives the complement of the sum of the base residue pair and a second residue pair on their combined support. -/
def residuePairSumComplement (W : PrimeFiberFilteredSystem p) (j m m' : ℕ) : W.M.F :=
  sumInputComplement W (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j m m') (evenResiduePair p j 0 1) (evenResiduePair p j m m')

/-- Convolves a filtration with the scaled residue complement from the base pair and the indexed fresh pair. -/
def boxReplicatedPairComplement (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • residuePairSumComplement W j (2 * i + 2) (2 * i + 3)

/-- Convolves the truncation sum filtrations for even residue inputs zero and one. -/
def evenPairTruncationSum (W : PrimeFiberFilteredSystem p) (j : ℕ) : W.M.F := truncationSumFiltration W (j + 1) (evenResidueInput p j 0) ⊞₂ truncationSumFiltration W (j + 1) (evenResidueInput p j 1)

/-- Distinct even indices give digit filtration relations on their pair support. -/
theorem even_digit_pair_filtration_relations {a b : ℕ} (h : a ≠ b) : DigitFiltrationRelations (evenCoordinatePairSupport p j a b) (evenDigitTuplePair p j a b) :=
  (even_residue_pair_digit_relation h).digit_relation_comp_bijective
    ((Equiv.bijective _).prodMap $ Equiv.bijective _)

theorem joint_uniform_add_keep_second {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement e e')) :
    IsLocallyUniform (commonRefinement (fun ω ↦ e ω + e' ω) e') := DigitCombination.joint_uniform_add_keep_second h

variable [W.IsDense] {d : ℕ} {Ξ oppositeFiltration : W.M.F}

omit [W.IsDense] in
theorem IsFiniteDigitComparisonFrame.weighted_even_digit_opposite_compatible (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration) (D : SingleDigitFiltrationSystem W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsDigitWeight p (γ i)) {a : ℕ}
    (ha : a < d) : ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (weightedDigitFiltration D (j + 1) γ (evenResidueInput p j a)) :=
  R.zmodBaseDigit D γ hγ _ (even_residue_coordinate_digit_relation a).unitIntervalMeasure
    fun _ _ _ _ h ↦ congrFun h ⟨a, ha⟩

/-- The carryless sum is split along the reference pair and models the residue sum. -/
theorem IsFiniteDigitComparisonFrame.residue_sum_equiv_carryless_sum (R : IsFiniteDigitComparisonFrame W j d Ξ oppositeFiltration)
    (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {a b} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    let x := evenResidueInput p j a
    let y := evenResidueInput p j b
    let t := kernelPartitionFiltration W $ carrylessLinearPairCombination 1 1 x y
    ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration t ∧
      IsReductionCompatible Ξ (kernelPartitionFiltration W fun ω ↦ x ω + y ω) t := by
  have h := @even_residue_pair_digit_relation p _ j a b hab
  have ht := (carryless_linear_pair_uniform_of_ne one_ne_zero 1 h.unitIntervalMeasure).joint_uniform_fst
  refine ⟨?_, ?_⟩
  · rw [← weighted_digits_one_eq_full (D := D) ht]
    refine R.zmodBaseDigit _ _ (fun _ ↦ .const 1) _ ht fun i hi ↦ ?_
    rw [digit_carryless_linear_pair_combination _ _ _ _ hi]
    exact fun _ _ e ↦ congrArg (fun f ↦ 1 * f ⟨a, ha⟩ + 1 * f ⟨b, hb⟩) e
  have fixed {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (evenResiduePair p j a b)) :=
    h.fixed_off_of_depends_on $ (partitionFiltration_fixed_by_stabilizer (W := W) $ h.unitIntervalMeasure.1.local_of_determined_by hf).mono hf
  refine (R.two a ha b hb hab _ _ (fixed $ determined_by_of_comp _ $ Function.uncurry (· + ·))
    $ fixed fun _ _ h ↦ by grind [carrylessLinearPairCombination]).trans (?_ : IsReductionCompatible _ _ _)
  replace h := h.unitIntervalMeasure
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod $ p ^ (j + 1))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u0, u1, -⟩ := locally_uniform_pair_iff.1 $ joint_uniform_of_unit_pair_matrix h hg
  have := pair_matrix_equiv_residue_digit_model D hp h hg (γ := fun _ ↦ 1) (γ' := 0) (fun _ ↦ .const 1) fun _ ↦ .const 0
  simp [zero_digit_eq_cast_hom] at this u0 u1
  rw [weighted_digit_filtration_zero D u1, weighted_digit_filtration_zero D $ (carryless_linear_pair_uniform_of_ne one_ne_zero 0 h).joint_uniform_fst, box_zero_right, box_zero_right, weighted_digits_one_eq_full u0, weighted_digits_one_eq_full ht] at this
  convert this using 2
  funext ω
  simp [windowLogLinearForm]

-- @[keep_shukta_api]
open Function in
theorem isSplitSurjective_fromRows_left (D : SingleDigitFiltrationSystem W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
    (hγ' : ∀ i, IsDigitWeight p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : IsFixedOverVariable (evenResiduePair p j 0 1) u)
    (tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u (weightedDigitFiltration D (j + 1) γ (evenResidueInput p j 0) ⊞₂ weightedDigitFiltration D (j + 1) γ' (evenResidueInput p j 1)))
    (hξ : ξ = weightedDigitFiltration D (j + 1) (γ - fun _ _ ↦ θ) (evenResidueInput p j 0) ⊞₂
      weightedDigitFiltration D (j + 1) (γ' - fun _ _ ↦ θ) (evenResidueInput p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      radialNorm (localSubspaceOrderHom (fun i ↦ boxReplicatedPairComplement j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ radialNorm ξ ^ 2 + C / (N + 1) ∧
      ∀ x, IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) x →
        commonRayDistance (evenPairTruncationSum W j) x ξ ≤ dist x (localSubspaceOrderHom (fun i ↦ boxReplicatedPairComplement j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  let T := evenDigitTuplePair p j
  let V f g := subspaceTensorBox (digitTupleWeightedFiltration D f) (digitTupleWeightedFiltration D g) (T 0 1)
  let w f a := weightedDigitFiltration D j.succ f $ evenResidueInput p j a
  let c : ℕ → ℝ → ℝ≥0 := fun _ _ ↦ θ
  let b := w γ 0 ⊞₂ w γ' 1
  have rel := @even_digit_pair_filtration_relations p _ j 0 1 zero_ne_one
  have base := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  have hU := base.unitIntervalMeasure
  have hs {g : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p $ g i) :
      (∀ i, IsDigitWeight p $ (g - c) i) ∧ ∀ i, IsDigitWeight p ((g ⊓ c) i) :=
    ⟨fun i ↦ (h i).subtractProfiles measurable_const, fun i ↦ (h i).min measurable_const⟩
  obtain ⟨ha, hb0⟩ := hs hγ
  obtain ⟨ha', hb0'⟩ := hs hγ'
  have box f g : V f g = w f 0 ⊞₂ w g 1 := by
    simp [V, w, T, subspaceTensorBox, digitTupleWeightedFiltration, evenDigitTuplePair, comp_def]
  have eb : b = ξ ⊞₂ V (γ ⊓ c) (γ' ⊓ c) := by
    have sum (f : ℕ → ℝ → ℝ≥0) : f - c + f ⊓ c = f := funext fun _ ↦ funext fun _ ↦ tsub_add_min ..
    rw [hξ, box (γ ⊓ c) $ γ' ⊓ c]
    simpa only [sum γ, sum γ'] using (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).1
  have hxf : IsFixedOverVariable (T 0 1) ξ := by
    rw [hξ, ← box (γ - c) (γ' - c)]
    exact product_filtration_fixed_by_pair (digit_tuple_filtration_regular D ha).eqv
      (digit_tuple_filtration_regular D ha').eqv rel.unitIntervalMeasure
  refine ⟨radialNorm (V (c - γ) (c - γ')) ^ 2, fun m N ↦ ?_⟩
  let d := 2 * (m + N) + 4
  obtain ⟨Ξ, oppositeFiltration, R⟩ := exists_finite_digit_comparison_frame W j d
  let a i := 2 * (m + i) + 2
  let J i := evenCoordinatePairSupport p j (a i) (a i + 1)
  let U i := T (a i) $ a i + 1
  let y i := b ⊞₂ θ • sumInputComplement W
    (evenCoordinatePairSupport p j 0 1 ∪ J i) (T 0 1) (U i)
  let x i := boxReplicatedPairComplement j θ u $ m + i
  have B := ((digit_tuple_weights_complementary D hγ θ).subspaceTensorBox
    $ digit_tuple_weights_complementary D hγ' θ).localSubspaceOrderHom rel
      (J := J) (w := U)
      (fun i ↦ even_digit_pair_filtration_relations $ by omega)
      (fun i ↦ even_coordinate_pair_support_disjoint $ by dsimp [a]; omega)
      (fun i i' h ↦ even_coordinate_pair_support_disjoint $ by grind) hxf (by
        have h1 : ℕ → IsDigitWeight p (1 : ℝ → ℝ≥0) := fun _ ↦ .const 1
        have pair a {f g : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p $ f i) (hg : ∀ i, IsDigitWeight p $ g i) :=
          (weighted_digits_add_smul_pairing (D := D) hf hg 0 (even_residue_coordinate_digit_relation (j := j) a).unitIntervalMeasure).2.2
        obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 hU
        simp only [V, T, w] at box
        rw [rel.is.top.symm.trans base.is.top, (partition_joint_eq_box_of_indep ind).1,
          ← weighted_digits_one_eq_full u0, ← weighted_digits_one_eq_full u1,
          box, hξ,
          (weighted_pair_add_box_and_pairing D ha ha' h1 h1 hU).2,
          (weighted_pair_add_box_and_pairing D ha ha' hb0 hb0' hU).2,
          pair 0 ha h1, pair 1 ha' h1, pair 0 ha hb0, pair 1 ha' hb0']
        simp [mul_add, Finset.mul_sum, ← integral_const_mul]
        have mulCap (a : ℝ≥0) : (θ : ℝ) * (↑(a - θ) * 1) = ↑(a - θ) * ↑(a ⊓ θ) := by
          rcases le_total a θ with h | h <;> simp [h, tsub_eq_zero_of_le, mul_comm]
        aesop) N
  rw [← eb] at B
  have hxy i (hi : i ≤ N) : IsReductionCompatible Ξ (x i) (y i) ∧
      ValuedFiltration.IsSplitAlongFiltration Ξ oppositeFiltration (y i) := by
    let k := 2 * (m + i) + 2
    let k' := k + 1
    obtain ⟨hmm, hk, hk', d0, d1, h0, h1⟩ :
        k ≠ k' ∧ k < d ∧ k' < d ∧
        0 < d ∧ 1 < d ∧ 0 ≠ k ∧ 1 ≠ k' := by omega
    have hb : IsFixedOverVariable (evenResiduePair p j 0 1) b :=
      product_filtration_fixed_by_pair (weighted_digit_filtration_regular hγ).eqv (weighted_digit_filtration_regular hγ').eqv hU
    have hScaledFiltrationFixed := R.opposite_pairs.is_split_along_box
      (R.weighted_even_digit_opposite_compatible D hγ d0) (R.weighted_even_digit_opposite_compatible D hγ' d1)
    let K := @kernelPartitionFiltration _ _ W
    let P := evenResiduePair p j
    let E := restrictZModDigitCoordinates p j.succ
    let F := E.prodCongr E
    let r := fun ω ↦ P 0 1 ω + P k k' ω
    let t := fun ω ↦ T 0 1 ω + T k k' ω
    have o := R.opposite_pairs
    have C := opposite_compatible_set_is_cone o
    have rb := @pairing_le_of_ray_equiv _ _ _ _ _ o
    let I := evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j k k'
    have hs := R.neg I (by
      simp [I, evenCoordinatePairSupport, prefixDigitCoordinates, Finset.insert_subset_iff]
      aesop)
    have rrel := @even_residue_pair_digit_relation p _ j
    have hdj := @even_coordinate_pair_support_disjoint p j 0 1 k k' $ by omega
    have h := base.commonRefinement (rrel hmm) hdj
    have hi := (rrel h0).indep_generated_of_disjoint_supports (rrel h1) $ even_coordinate_pair_support_disjoint $ by omega
    have hr := partition_joint_eq_box_of_indep (W := W)
      $ hi.mono (determined_by_of_comp _ $ uncurry (· + ·)) $ determined_by_of_comp _ $ uncurry (· + ·)
    let l a b := carrylessLinearPairCombination (1 : ZMod p) 1 (evenResidueInput p j a) $ evenResidueInput p j b
    have det a b : IsDeterminedBy (l a b) (P a b) := by
      intro _ _ h
      grind [carrylessLinearPairCombination]
    have ht := partition_joint_eq_box_of_indep (W := W) $ hi.mono (det 0 k) $ det 1 k'
    have he := (show K t = _ by
      rw [show t = F ∘ commonRefinement (l 0 k) (l 1 k') by funext ω; simp [t, T, F, E, l, evenDigitTuplePair, carrylessLinearPairCombination]]
      exact partitionFiltration_eq_of_mutual_factor (determined_by_of_comp _ _) fun _ _ e ↦ F.injective e).trans ht.1
    obtain ⟨hA, rA⟩ := R.residue_sum_equiv_carryless_sum D hp d0 hk h0
    obtain ⟨hB, rB⟩ := R.residue_sum_equiv_carryless_sum D hp d1 hk' h1
    have htc := he.symm ▸ C.box _ hA _ hB
    have hc : IsReductionCompatible Ξ (K r) (K t) := by
      rw [he, show K r = _ from hr.1]
      exact (rb hA hB rA rB).2 (ht.2.trans hr.2.symm).le
    have pair {Γ : Type} {Z : DigitSampleSpace → Γ} (hf : IsDeterminedBy Z (commonRefinement (P 0 1) $ P k k')) :
        conePairing (K Z) (digitSupportComplement W I) = -radialNorm (K Z) ^ 2 := by
      have hloc := h.unitIntervalMeasure.1.local_of_determined_by hf
      have flat := partition_compatible_of_disjoint $ block_support_of_input_fixed h.is
        $ (partitionFiltration_fixed_by_stabilizer (W := W) hloc).mono hf
      rw [MetricCone.FlatLocus, h.is.top, standard_block_neg_eq_coord_complement, cone_pairing_comm $ kernelPartitionFiltration W Z,
        pairing_partition_of_factors_through h.unitIntervalMeasure.1 hf, ← norm_sq_partitionFiltration (W := W) hloc] at flat
      linarith
    have bc := C.smul θ _ $ C.box _ htc _ hs
    have ub := (R.two 0 d0 1 d1 zero_ne_one _ _ (base.fixed_off_of_depends_on hu)
        $ base.fixed_off_of_depends_on hb).trans tendsto_of_approximation
    have comp {i} (hi : i < d) :=
      weighted_digits_one_eq_full (D := D) (even_residue_coordinate_digit_relation i).unitIntervalMeasure ▸
        R.weighted_even_digit_opposite_compatible D (fun _ ↦ .const 1) hi
    have basePair := (partition_joint_eq_box_of_indep (W := W) (locally_uniform_pair_iff.1 hU).2.2).1.symm ▸
      C.box _ (comp d0) _ (comp d1)
    have le := pairing_le_of_ray_dist o hScaledFiltrationFixed basePair (x := u)
    obtain ⟨_, B, e⟩ := (exists_common_sum_complement_blocks (W := W) base (rrel hmm) hdj).1
    obtain ⟨_, B', e'⟩ := (exists_common_sum_complement_blocks (W := W)
      rel (even_digit_pair_filtration_relations hmm) hdj).1
    have pu := partition_compatible_of_disjoint $ block_support_of_input_fixed B hu
    have pb := partition_compatible_of_disjoint $ block_support_of_input_fixed B' $ hb.mono fun _ _ e ↦ F.injective e
    rw [MetricCone.FlatLocus, B.top, e] at pu
    rw [MetricCone.FlatLocus, B'.top, e', (rel.is.top (W := W)).symm.trans base.is.top] at pb
    rw [ub, zero_mul, add_zero] at le
    refine ⟨(rb hScaledFiltrationFixed bc ub $ relative_equiv_nnreal_smul ((rb htc hs hc $ relative_equiv_refl _ _).2 $ by
      rw [pair (Z := t) (determined_by_of_comp _ fun q : _ × _ ↦ F q.1 + F q.2),
        pair (Z := r) $ determined_by_of_comp _ $ uncurry (· + ·), hc.slopeMeasure.2.1]) θ).2 ?_,
      C.box _ hScaledFiltrationFixed _ bc⟩
    simp [cone_pairing_smul_right]
    simp only [sumInputComplement] at pu pb ⊢
    gcongr
    linarith
  have q i := hxy (min i N) $ min_le_right ..
  have A := barycenter_norm_sq_add_ray_dist_sq_le R.opposite_pairs (fun i ↦ (q i).2) (fun i ↦ (q i).1) N
  have avg (f : ℕ → W.M.F) := filtration_average_congr_prefix (u := fun i ↦ f $ min i N)
    fun i hi ↦ congrArg f $ min_eq_left hi
  rw [avg x, avg y] at A
  let X := localSubspaceOrderHom x N
  let Y := localSubspaceOrderHom y N
  refine ⟨commonRayDistance Ξ X Y, ray_dist_nonneg .., A.trans B.1, fun z hz ↦ ?_⟩
  unfold evenPairTruncationSum
  rw [← R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz $ rel.fixed_off_of_depends_on hxf]
  have hD := Real.le_sqrt_of_sq_le B.2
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

/-- Exchanges two prime power basis coordinates by a finitary linear automorphism. -/
def coordinateSwapAutomorphism (p j a b : ℕ) : PrimePowerFinitaryAut p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn ↦ by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem coordinate_swap_apply_basis (a b l : ℕ) : (coordinateSwapAutomorphism p j a b).1 (residueBasisVector l) = residueBasisVector (Equiv.swap a b l) := by
  simp [coordinateSwapAutomorphism]

/-- Shears each fresh basis vector by adding its corresponding base vector. -/
def shearFreshIntoBase (p j i : ℕ) :=
  shearTransform p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

/-- Swaps the two base coordinates with the two coordinates of the indexed fresh pair. -/
def baseFreshPairSwap (p j i : ℕ) := coordinateSwapAutomorphism p j 0 (2 * i + 2) * coordinateSwapAutomorphism p j 1 (2 * i + 3)

/-- The inward shear adds the two base vectors to their fresh counterparts and fixes every other basis vector. -/
theorem shear_fresh_into_base_images (i : ℕ) : basisImage (shearFreshIntoBase p j i) (2 * i + 2) = residueBasisVector 0 + residueBasisVector (2 * i + 2) ∧
    basisImage (shearFreshIntoBase p j i) (2 * i + 3) = residueBasisVector 1 + residueBasisVector (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (shearFreshIntoBase p j i) l = residueBasisVector l := by
  refine ⟨?_, ?_, fun l ha hb ↦ ?_⟩ <;>
    simp (disch := omega) [basisImage, shearFreshIntoBase, shearTransform, add_comm]

/-- The pair swap exchanges the two base vectors with their fresh counterparts and fixes every other basis vector. -/
theorem pair_swap_basis_images (i : ℕ) :
    basisImage (baseFreshPairSwap p j i) 0 = residueBasisVector (2 * i + 2) ∧ basisImage (baseFreshPairSwap p j i) 1 = residueBasisVector (2 * i + 3) ∧
    basisImage (baseFreshPairSwap p j i) (2 * i + 2) = residueBasisVector 0 ∧ basisImage (baseFreshPairSwap p j i) (2 * i + 3) = residueBasisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (baseFreshPairSwap p j i) l = residueBasisVector l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h1 h2 h3 h4 ↦ ?_⟩ <;>
    simp [basisImage, baseFreshPairSwap, coordinate_swap_apply_basis, Equiv.swap_apply_def, *]

end Frames

/-- Forms a digit block from an even residue pair support and the renaming induced by a finitary automorphism. -/
def transformedEvenPairBlock (g : PrimePowerFinitaryAut p j) (a b : ℕ) : DigitBlock := ⟨asymptoticSlope _ evenIndexEmbedding g, evenCoordinatePairSupport p j a b⟩

private theorem rename_digits_pair (g : PrimePowerFinitaryAut p j) (a b : ℕ) :
    renameDigits (asymptoticSlope _ evenIndexEmbedding g) (commonRefinement (evenResidueInput p j a) $ evenResidueInput p j b) = commonRefinement (evalEvenResidueVector $ basisImage g a) (evalEvenResidueVector $ basisImage g b) := by
  simp [← finitary_rename_digit_linear_form evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power]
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

theorem inward_shear_complement_eq_residue_sum (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).negateInput W = residuePairSumComplement W j (2 * i + 2) (2 * i + 3) := by
  have rel := @even_residue_pair_digit_relation p _ j (2 * i + 2) (2 * i + 3) $ by omega
  have hR : Renaming (asymptoticSlope _ evenIndexEmbedding $ shearFreshIntoBase p j i).1
      (evenCoordinatePairSupport p j 0 1 ∪ evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) := by
    refine (finitary_renaming_on_support_union evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power (s := {2 * i + 2, 2 * i + 3})
      fun l hl ↦ ?_).mono ?_
    · simp at hl
      exact (shear_fresh_into_base_images i).2.2 l (by omega) $ by omega
    · simp [Finset.subset_iff, evenCoordinatePairSupport, evenResidueCoordinate, shearFreshIntoBase, shearTransform]
      grind [Finsupp.mem_support_iff, Finsupp.single_apply]
  simp [DigitBlock.negateInput, transformedEvenPairBlock]
  rw [rel.complement_eq_partition_box_union $ even_coordinate_pair_support_disjoint $ by omega]
  rw [smul_box_eq, DigitIntervalProjection.smul_digit_complement_eq_of_renaming hR,
    smul_partitionFiltration _ rel.is.localExpansion, residuePairSumComplement, sumInputComplement]
  congr 2
  rw [rename_digits_pair, (shear_fresh_into_base_images i).1, (shear_fresh_into_base_images i).2.1]
  ext ω <;> simp [hom_eval_add]

theorem inward_shear_block_is_base_residue_pair (i : ℕ) : (transformedEvenPairBlock (shearFreshIntoBase p j i) 0 1).Is (evenResiduePair p j 0 1) := by
  have f := (@shear_fresh_into_base_images p j i).2.2
  simpa (disch := omega) [f] using transformed_even_pair_block_is (shearFreshIntoBase p j i) zero_ne_one

open Finset in
/-- The off block setoid agrees with the complement partition of a fresh pair when its images are the base vectors. -/
theorem off_block_setoid_eq_of_pair_images {g : PrimePowerFinitaryAut p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : basisImage g m = residueBasisVector 0)
    (h₁ : basisImage g m' = residueBasisVector 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → basisImage g l = residueBasisVector l) :
    (transformedEvenPairBlock g 0 1).offBlockSetoid = complCoordPartition (evenCoordinatePairSupport p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  have hq := ProjectiveLiftEstimates.two_le_succ_prime_power p j
  set σ := (asymptoticSlope _ evenIndexEmbedding g).1.symm
  let E := evenResidueCoordinate p j
  have fixed n (hn : n ∉ Set.range E) z : σ z n = z n :=
    HasSpliceSupportBounds.complCoordPartition_iff.1
      ((finitary_renaming_on_prefix_support evenIndexEmbedding hq hd).renaming_inv.1 z) n
      fun h ↦ hn ((mem_image.1 h).imp fun l h ↦ h.2)
  have activeFiberSum {l l'} (e : basisImage g l = residueBasisVector l') (x y : DigitSampleSpace) :
      σ x (E l) = σ y (E l) ↔ x (E l') = y (E l') := by
    rw [← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq hq, ← digit_linear_form_single_one evenIndexEmbedding, ← digit_linear_form_single_one evenIndexEmbedding]
    have t := finitary_rename_digit_linear_form evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power g $ residueBasisVector l
    rw [show g.1 _ = _ from e] at t
    rw [← t]
    rfl
  ext x y
  change complCoordPartition (evenCoordinatePairSupport p j 0 1) (σ x) (σ y) ↔ _
  simp only [HasSpliceSupportBounds.complCoordPartition_iff, evenCoordinatePairSupport,
    mem_union, mem_singleton, not_or]
  have eq {n} (a : n ≠ E 0) (b : n ≠ E 1) (c : n ≠ E m) (d : n ≠ E m') :
      σ x n = σ y n ↔ x n = y n := by
    by_cases hn : n ∈ Set.range E
    · obtain ⟨l, rfl⟩ := hn
      exact activeFiberSum (h l (by grind) (by grind) (by grind) (by grind)) x y
    · rw [fixed n hn, fixed n hn]
  have ne {a b} (hab : a ≠ b) : E a ≠ E b := mt even_residue_coord_eq_iff.1 hab
  constructor <;> intro e n hn
  · by_cases a : n = E 0
    · subst n
      exact (activeFiberSum h₀ x y).1 $ e _ ⟨ne (by omega), ne (by omega)⟩
    by_cases b : n = E 1
    · subst n
      exact (activeFiberSum h₁ x y).1 $ e _ ⟨ne (by omega), ne (by omega)⟩
    exact (eq a b hn.1 hn.2).1 $ e _ ⟨a, b⟩
  · by_cases c : n = E m
    · subst n
      exact (activeFiberSum h₀ x y).2 $ e _ ⟨ne (by omega), ne (by omega)⟩
    by_cases d : n = E m'
    · subst n
      exact (activeFiberSum h₁ x y).2 $ e _ ⟨ne (by omega), ne (by omega)⟩
    exact (eq hn.1 hn.2 c d).2 $ e _ ⟨c, d⟩

omit [Fact p.Prime] in
theorem exists_translate_dist_sq_eq_two_norm_sq (I : Finset RichIndex) :
    ∃ m, ∀ i ≥ m, Disjoint (evenCoordinatePairSupport p j (2 * i + 2) (2 * i + 3)) I := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (SpecialFiberModel.eventually_digit_coord_not_mem (p := p ^ (j + 1)) evenIndexEmbedding I)
  exact ⟨m, fun i hi ↦ by
    simpa [evenCoordinatePairSupport, Finset.disjoint_union_left] using
      And.intro (hm (2 * i + 2) (by omega)) (hm (2 * i + 3) (by omega))⟩

/-- Assigns a constant real weight to each selected coordinate and zero elsewhere. -/
def constantCoordinateWeights (s : Finset ℕ) (ϱ : ℝ≥0) := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

abbrev CoordinateSubspace (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)

omit [Fact p.Prime] in
theorem coordinate_pair_span_eq_of_images_eq {g g' : PrimePowerFinitaryAut p j} {a b a' b' : ℕ} (h : basisImage g a = basisImage g' a') (h' : basisImage g b = basisImage g' b') :
    CoordinateSubspace g {a, b} = CoordinateSubspace g' {a', b'} := by
  simp_all [CoordinateSubspace]

/-- Takes the closure of filtrations eventually shear matched to constant weights on a finite coordinate set. -/
def coordinateMatchedClosure (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (ϱ : ℝ≥0) :=
  closure {x | IsEventuallyShearMatched G g (constantCoordinateWeights s ϱ) x}

theorem coordinateMatchedClosure.mem_closure_of_shear_matched {G : PrimePowerFiltration W j} {g : PrimePowerFinitaryAut p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ coordinateMatchedClosure G g s ϱ) : x ∈ shearMatchedClosure G g :=
  closure_mono (fun _ hy ↦ (⟨_, hy⟩ : ∃ β, IsEventuallyShearMatched G g β _)) h

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

/-- Equal coordinate spans give the same eventual shear matching condition for constant weights. -/
theorem eventually_matched_of_coordinate_span_eq (e : CoordinateSubspace g s = CoordinateSubspace g' s') (hx : IsEventuallyShearMatched G g (constantCoordinateWeights s ϱ) x) : IsEventuallyShearMatched G g' (constantCoordinateWeights s' ϱ) x :=
  hx.congr h hG (constant_weight_models_eq_of_span_eq h hG g g' s s' e ϱ _ _ (by simp [constantCoordinateWeights, Finsupp.single_apply]) (by simp [constantCoordinateWeights, Finsupp.single_apply]))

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

theorem six_not_mem_projective_test_nodes (h : FlatLocus p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ projectiveTestNodes p := by
  have t (b : ℕ) (hb : b < 6 := by decide) : (6 : ZMod p) ≠ b := by
    simpa using ProjectiveDigit.natCast_ne_of_lt_seven h.seven_le_prime (a := 6) (b := b) (by omega) (by decide) (by omega)
  simpa [projectiveTestNodes] using And.intro (t 0) (And.intro (t 2) (t 3))

def recoverAtThreePoints (p : ℕ) (l : ℝ) := ((projectiveTestNodes p).card : ℝ≥0) * l.toNNReal

theorem recover_at_three_points_eq_upper_add (h : FlatLocus p η l) : recoverAtThreePoints p l = windowUpperNNReal η l + thetaSeries η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, recoverAtThreePoints, ProjectiveDigit.three_point_card h.seven_le_prime, thetaSeries, windowUpperNNReal, windowUpperEndpoint]
  push_cast
  repeat rw [Real.coe_toNNReal _ $ by nlinarith [h.scale_at_least_one, h.width_pos, h.width_lt_one_quarter]]
  ring

-- @[keep_shukta_api]
/-- Records the two line weights, their window bounds, and the projective convolution identity at the test endpoint. -/
structure IsThreePointConvolutionSplit (p : ℕ) [Fact p.Prime] (η l : ℝ) (mainLineWeight otherLineWeight : ℝ → ℝ≥0) : Prop where
  hp : IsDigitWeight p mainLineWeight
  hm : IsDigitWeight p otherLineWeight
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, otherLineWeight μ ≤ thetaSeries η l ∧ mainLineWeight μ - thetaSeries η l = windowBump η l μ
  projectiveConvolution : ∀ (M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)) (B : DigitFiltrationModel p M) (d d' : DigitVector p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      realPlaceFourierKernel p (projectiveTestNodes p) (fun v ↦ B.F (S.indicator fun _ ↦ l.toNNReal) (projectiveLineVector p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator mainLineWeight) (projectiveLineVector p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator otherLineWeight) (projectiveLineVector p d d' (2 : ZMod p))

/-- Multiplying an indicator weight by a window or its complement restricts the weight to the intersection or difference, respectively. -/
theorem indicator_mul_window_and_complement (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ truncateAtLevel η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ truncateAtLevel η l).indicator γ := by
  constructor <;> ext x <;> by_cases x ∈ S <;> by_cases x ∈ truncateAtLevel η l <;> simp [windowIndicator, *]

variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

open Set in
/-- In the ambient set containing the window, the cutoff leaves the bump, and multiplying by the bump expands the main weight. -/
theorem IsThreePointConvolutionSplit.main_weight_mul_bump_eq (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (h : FlatLocus p η l)
    (hA : truncateAtLevel η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    S.indicator mainLineWeight μ - thetaSeries η l = windowBump η l μ ∧
    (S.indicator mainLineWeight μ * windowBump η l μ : ℝ) = windowBump η l μ * windowBump η l μ + thetaSeries η l * windowBump η l μ := by
  have e := (hb.val μ hμ).2
  by_cases hw : μ ∈ truncateAtLevel η l
  · rw [indicator_of_mem $ hA hw]
    refine ⟨e, ?_⟩
    have t := tsub_add_cancel_of_le (tsub_pos_iff_lt.1 $ e ▸ (h.bump_le_and_pos_iff_mem μ).2.2 hw).le
    rw [e] at t
    simp [← t, add_mul]
  · have z : windowBump η l μ = 0 := by simpa [hw] using (h.bump_le_and_pos_iff_mem μ).2
    rw [z] at e ⊢
    exact ⟨tsub_eq_zero_of_le ((indicator_le_self S mainLineWeight μ).trans (tsub_eq_zero_iff_le.1 e)), by simp⟩

variable [W.IsDense] (D : SingleDigitFiltrationSystem W)

theorem IsThreePointConvolutionSplit.specialFiberSingleDigitFiltration (hb : IsThreePointConvolutionSplit p η l mainLineWeight otherLineWeight) (hS : MeasurableSet S)
    {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) :
    realPlaceFourierKernel p (projectiveTestNodes p) (fun v ↦ D.specialFiberSingleDigitFiltration (S.indicator fun _ ↦ l.toNNReal) (projectiveLinearDigit e e' v))
        (6 : ZMod p) =
      D.specialFiberSingleDigitFiltration (S.indicator mainLineWeight) (fun ω ↦ 1 * e ω + 6 * e' ω) ⊞₂
        D.specialFiberSingleDigitFiltration (S.indicator otherLineWeight) fun ω ↦ 1 * e ω + 2 * e' ω := open Finsupp SpecialFiberModel in by
  obtain ⟨g, hg⟩ : ∃ g : DigitRenamingGroup, ∀ γ, IsDigitWeight p γ → ∀ v, D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) =
      g • (D.B $ .refl ℕ).F γ (projectiveLineVector p (single 0 1) (single 1 1) v) := by
    have hc : IsLocallyUniform (commonRefinement (tensorFunctional p 0) (tensorFunctional p 1)) := by
      simpa [DigitFiltrations.e, digit_linear_form_single_one] using joint_uniform_of_independent_vectors (ι := .refl ℕ)
        (linearIndependent_digit_basis_pair (p := p))
    obtain ⟨g, rfl, rfl⟩ := hc.exists_rename_pair_of_same_law he
    refine ⟨g, fun γ hγ v ↦ ?_⟩
    have nz := SuccessorBasisFiltrations.standard_projective_line_ne_zero v
    rw [D.link _ γ _ hγ nz, D.eqv γ hγ g _ (uniform_linear_digit_of_ne_zero nz)]
    congr 1
    cases v <;> funext ω <;> simp only [projectiveLineVector, projectiveLinearDigit, hom_eval_add,
      digit_linear_form_smul, digit_linear_form_single_one, ZMod.natCast_zmod_val, renameDigits, Function.comp_apply] <;> rfl
  rw [funext (hg _ $ (IsDigitWeight.const _).nonneg_memLp_indicator hS), ← smul_fiber_eq_fiber_smul, hb.projectiveConvolution _ _ _ _
    (SuccessorBasisFiltrations.linear_independent_distinct_basis_pair zero_ne_one) S hS, smul_box_eq,
    ← hg _ $ hb.hp.nonneg_memLp_indicator hS, ← hg _ $ hb.hm.nonneg_memLp_indicator hS]
  simp [projectiveLinearDigit]

end
section
variable {j : ℕ} {η l : ℝ}

theorem basis_coordinates_independent (g : PrimePowerFinitaryAut p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduceFinsuppModPrime (basisImage g a), reduceFinsuppModPrime (basisImage g b)] := by
  let A := (DigitFrameOperations.inducedValuation g).1
  convert (SuccessorBasisFiltrations.linear_independent_distinct_basis_pair (p := p) h).map' A.toLinearMap A.ker using 1
  ext1 i
  fin_cases i <;> simp [A, basisImage, ← DigitFrameOperations.reduce_aut_apply_vector, SuccessorBasisFiltrations.reduce_residue_basis_vector]
/-- Lifts a prime residue to a prime power ring using its least natural representative. -/
abbrev liftResidueRepresentative (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
/-- Forms the two by two matrix whose rows have slopes six and two lifted to the prime power ring. -/
def testSlopeMatrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, liftResidueRepresentative j (6 : ZMod p); 1, liftResidueRepresentative j (2 : ZMod p)]
theorem is_unit_lifted_test_slope_sub (h : FlatLocus p η l) : IsUnit (liftResidueRepresentative j (6 : ZMod p) - liftResidueRepresentative j (2 : ZMod p)) := by
  rw [is_unit_iff_lowest_digit_ne_zero, zero_digit_eq_cast_hom, map_sub, ← zero_digit_eq_cast_hom, ← zero_digit_eq_cast_hom,
    DigitFrameOperations.zero_digit_nat_lift_eq, DigitFrameOperations.zero_digit_nat_lift_eq]
  exact sub_ne_zero.2 fun e ↦ ProjectiveDigit.six_ne_two_projective h.seven_le_prime $ congrArg _ e
theorem is_unit_test_slope_matrix (h : FlatLocus p η l) : IsUnit (testSlopeMatrix p j) := by
  simpa [Matrix.isUnit_iff_isUnit_det, testSlopeMatrix, Matrix.det_fin_two_of] using
    ((is_unit_lifted_test_slope_sub (j := j) h).neg)
structure Base (g : PrimePowerFinitaryAut p j) : Prop where
  main_line_eq_first_basis : basisImage g 0 + liftResidueRepresentative j (6 : ZMod p) • basisImage g 1 = residueBasisVector 0
  two : basisImage g 0 + liftResidueRepresentative j (2 : ZMod p) • basisImage g 1 = residueBasisVector 1
  sp : CoordinateSubspace g {0, 1} = CoordinateSubspace 1 {0, 1}

open SuccessorBasisFiltrations in
/-- Every flat digit window admits a finitary basis realizing the two test slopes in the standard coordinate plane. -/
theorem exists_test_slope_basis (h : FlatLocus p η l) : ∃ g : PrimePowerFinitaryAut p j, Base g := open Finset Submodule SuccessorBasisFiltrations in by
  obtain ⟨u, hu⟩ := is_unit_lifted_test_slope_sub h
  set mainSlopeLift := liftResidueRepresentative j (6 : ZMod p)
  set c2 := liftResidueRepresentative j (2 : ZMod p)
  let Y : PrimePowerCoordinateModule p j := (↑u⁻¹ : ZMod (p ^ (j + 1))) • (residueBasisVector 0 - residueBasisVector 1)
  have hY : (mainSlopeLift - c2) • Y = residueBasisVector 0 - residueBasisVector 1 := by
    unfold Y
    rw [smul_smul, ← hu, Units.mul_inv, one_smul]
  have hBasisOrProductIdentity := sub_add_cancel (residueBasisVector 0 : PrimePowerCoordinateModule p j) $ mainSlopeLift • Y
  have e2 : residueBasisVector 0 - mainSlopeLift • Y + c2 • Y = residueBasisVector 1 := by linear_combination (norm := module) -hY
  have w := linear_independent_distinct_basis_pair (p := p) zero_ne_one
  rw [← reduce_residue_basis_vector, ← reduce_residue_basis_vector, ← hBasisOrProductIdentity, ← e2] at w
  simp only [mainSlopeLift, c2, reduce_residue_vector_add, ProjectiveLiftEstimates.reduce_residue_vector_smul] at w
  obtain ⟨g, hNonnegativeOrCompatible, g1⟩ := LiftBasisCoordinates.exists_aut_first_two_of_reduce_indep (a := residueBasisVector 0 - mainSlopeLift • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1) (d := 2)).1
      (by simpa only [one_smul] using w)).1
  refine ⟨g, by rw [hNonnegativeOrCompatible, g1, hBasisOrProductIdentity], by rw [hNonnegativeOrCompatible, g1, e2], ?_⟩
  apply eq_of_forall_ge_iff
  intro P
  simp [CoordinateSubspace, span_le, Set.insert_subset_iff, hNonnegativeOrCompatible, g1, identity_basis_image]
  constructor
  · rintro ⟨x, y⟩
    exact ⟨hBasisOrProductIdentity ▸ P.add_mem x (P.smul_mem _ y), e2 ▸ P.add_mem x (P.smul_mem _ y)⟩
  · rintro ⟨x, y⟩
    have t : Y ∈ P := P.smul_mem _ (P.sub_mem x y)
    exact ⟨P.sub_mem x (P.smul_mem _ t), t⟩
namespace Base
variable {g : PrimePowerFinitaryAut p j} (hg : Base g)
include hg
theorem bundle_step_integral_eq_zero :
    windowLogLinearForm (testSlopeMatrix p j 0) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 0 ∧
    windowLogLinearForm (testSlopeMatrix p j 1) ![evalEvenResidueVector (basisImage g 0), evalEvenResidueVector (basisImage g 1)] = evenResidueInput p j 1 := by
  constructor <;> funext ω
  · simpa [windowLogLinearForm, testSlopeMatrix, hom_eval_add, digit_linear_form_smul] using congrArg (evalEvenResidueVector · ω) hg.1
  · simpa [windowLogLinearForm, testSlopeMatrix, hom_eval_add, digit_linear_form_smul] using congrArg (evalEvenResidueVector · ω) hg.2
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem joint_uniform_rotate_triple {a : DigitSampleSpace → Γ} {b : DigitSampleSpace → Δ} {c : DigitSampleSpace → Θ} (h : IsLocallyUniform (commonRefinement (commonRefinement a b) c)) :
    IsLocallyUniform (commonRefinement b (commonRefinement a c)) :=
  uniform_comp_bijective h (((Equiv.prodComm Γ Δ).prodCongr $ Equiv.refl Θ).trans
    $ Equiv.prodAssoc Δ Γ Θ).bijective
/-- Padding by the scaled shift partition makes the convolution invariant under adding the independent shift to the input. -/
theorem box_shift_eq_with_independent_padding [W.IsDense] [AddCommGroup Γ] {x : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E ↦ ϱ • kernelPartitionFiltration W E) {L A : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement (commonRefinement L Y) A))
    {y : W.M.F}
    (hN : IsNonpositiveOnFixedPoints y) (hy : IsFixedOverVariable Y y) :
    (y ⊞₂ x fun ω ↦ L ω + A ω) ⊞₂ ϱ • kernelPartitionFiltration W A = (y ⊞₂ x L) ⊞₂ ϱ • kernelPartitionFiltration W A := by
  obtain ⟨_, u, i⟩ := locally_uniform_pair_iff.1 $ joint_uniform_rotate_triple h
  obtain ⟨l, a, j⟩ := locally_uniform_pair_iff.1 u
  have s := ((fixed_over_variable_is_closed_cone A).1.smul ϱ _ $
    partitionFiltration_fixed_by_stabilizer (W := W) a.1).mono $ determined_by_pair_right L A
  erw [← (box_dist_assoc_of_indep i hN hy ((hx.idempotent_fixes_image (joint_uniform_add_keep_second u).joint_uniform_fst).mono $
      fun _ _ e ↦ congrArg (fun z ↦ z.1 + z.2) e) s).2,
    ← (box_dist_assoc_of_indep i hN hy ((hx.idempotent_fixes_image l).mono $ determined_by_pair_left L A) s).2,
    (box_shift_eq_of_le_scaled_partition hx hle l j id : x (fun ω ↦ L ω + A ω) ⊞₂ _ = _)]

end Shift

variable {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}
-- @[keep_shukta_api]
structure FiniteGradedFamilyFiltration (O : SuccessorFiltrationRealization D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : IsFixedOverVariable (evenResiduePair p j 0 1) u
  lift_eventually_shear_matched : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} c) u
  gradedTarget : O.gradedTarget u = c • (O.G' (residueBasisVector 0) ⊞₂ O.G' (residueBasisVector 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) u (degreeDefect D η l j c a (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j c a' (evenResidueInput p j 1))
  shift : ∃ τ : DigitRenamingGroup, renameDigits τ (evenResidueInput p j 0) = (fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j 2 ω) ∧
    renameDigits τ (evenResidueInput p j 1) = (fun ω ↦ evenResidueInput p j 1 ω + evenResidueInput p j 2 ω) ∧ renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 ∧
    τ • (c • kernelPartitionFiltration W (evenResidueInput p j 2) ⊞₂ u) = c • kernelPartitionFiltration W (evenResidueInput p j 2) ⊞₂ u

theorem base_pair_with_third_uniform : IsLocallyUniform (commonRefinement (evenResiduePair p j 0 1) (evenResidueInput p j 2)) :=
  ((even_residue_pair_digit_relation zero_ne_one).commonRefinement (even_residue_coordinate_digit_relation 2)
    $ by simp [evenCoordinatePairSupport, even_residue_coord_eq_iff]).unitIntervalMeasure
variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem graded_target_basis_pair_sum (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b) = O.gradedTarget (basisFiltrationSum G g {a, b}) := by
  have m i := (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g i).stepBoxUnion_mem_sublattice
  rw [basisFiltrationSum, convolution_pair_of_ne hab, O.embedding_box_on_matched_closure h hG (m a) (m b)]
variable {O}
omit hG in
/-- The lower digits of the endpoint pair use the source window, and its two line weights use the test window. -/
private theorem endpoint_convolution_eq_line_lifts {η' l' : ℝ} {a b : ℝ → ℝ≥0} (hb : IsThreePointConvolutionSplit p η' l' a b)
    {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ≥0) {X Y : DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform (commonRefinement X Y)) :
    c • pairWindowBaseFiltration D η l j X Y ⊞₂
        endpointDigitPlaneConvolution D η l j (S.indicator fun _ ↦ l'.toNNReal) (projectiveTestNodes p) X Y (6 : ZMod p) =
      degreeDefect D η l j c (S.indicator a) (carrylessLinearPairCombination 1 6 X Y) ⊞₂
        degreeDefect D η l j c (S.indicator b) (carrylessLinearPairCombination 1 2 X Y) := open Finset Matrix in by
  obtain ⟨hX, hY, -⟩ := locally_uniform_pair_iff.1 hE
  have target_block_represents_sample := joint_uniform_swap $ carryless_linear_pair_uniform_of_ne one_ne_zero 2 hE
  have eA : carrylessLinearPairCombination 1 6 X Y = carrylessLinearPairCombination 4 1 Y (carrylessLinearPairCombination 1 2 X Y) := funext fun ω ↦ by
    simp [carrylessLinearPairCombination]
    module
  have four : (4 : ZMod p) ≠ 0 := by
    intro e
    apply ProjectiveDigit.six_ne_two_projective h.seven_le_prime
    congr 1
    linear_combination e
  have hAB := eA ▸ carryless_linear_pair_uniform_of_ne four 1 target_block_represents_sample
  obtain ⟨hA, hB, -⟩ := locally_uniform_pair_iff.1 hAB
  let L i := if i < j then windowIndicator η l else 0
  let lo : ℕ → ℝ → ℝ≥0 := c • L
  have w i := (isDigitWeight_windowIndicator (p := p) η l).isLeftConst_ite_le (i < j)
  have low i : IsDigitWeight p (lo i) := (w i).smul c
  have base {U} (hU : IsLocallyUniform U) :
      c • (windowDigitFiltration D η l j).up (j + 1) U = weightedDigitFiltration D (j + 1) lo U := by
    rw [windowDigitFiltration, weighted_digits_up_eq_zero_extend j.le_succ (fun _ ↦ isDigitWeight_windowIndicator η l) hU,
      ← (weighted_digits_add_smul_pairing w w c hU).2.1]
  have cap {γ} (hγ : IsDigitWeight p γ) (n i : ℕ) := hγ.isLeftConst_ite_le (i = n)
  have q0 {γ} (hγ : IsDigitWeight p γ) := cap (hγ.mul $ complement_indicator_admissible η l) 0
  have qj {γ} (hγ : IsDigitWeight p γ) := cap (hγ.mul $ isDigitWeight_windowIndicator η l) j
  have e : ∀ γ, successorDigitWeight η l j c γ = lo + ((fun i ↦ if i = 0 then γ * (1 - windowIndicator η l) else 0) +
      fun i ↦ if i = j then γ * windowIndicator η l else 0) := by
    intro γ
    funext i
    by_cases hi : i < j <;> simp [successorDigitWeight, lo, L, hi, add_assoc]
  have hp := hb.hp.nonneg_memLp_indicator hS
  have hm := hb.hm.nonneg_memLp_indicator hS
  simp_rw [degreeDefect, e]
  rw [(weighted_pair_add_box_and_pairing D (δ := _ + _) (δ' := _ + _) low low (fun i ↦ (q0 hp i).add $ qj hp i)
      (fun i ↦ (q0 hm i).add $ qj hm i) hAB).1, (weighted_pair_add_box_and_pairing D (q0 hp) (q0 hm) (qj hp) (qj hm) hAB).1,
    weighted_digits_single_weight D j.succ_pos _ hA, weighted_digits_single_weight D j.succ_pos _ hB,
    weighted_digits_single_weight D j.lt_succ_self _ hA, weighted_digits_single_weight D j.lt_succ_self _ hB, endpointDigitPlaneConvolution,
    (indicator_mul_window_and_complement S _).1, (indicator_mul_window_and_complement S _).2,
    hb.specialFiberSingleDigitFiltration D (S := S \ truncateAtLevel η l) (hS.diff measurableSet_Ioo) $ uniform_digit_of_lt_length hE j.succ_pos,
    hb.specialFiberSingleDigitFiltration D (S := S ∩ truncateAtLevel η l) (hS.inter measurableSet_Ioo) $ uniform_digit_of_lt_length hE j.lt_succ_self]
  congr 1
  · rw [pairWindowBaseFiltration, smul_box_distrib, base hX, base hY, eA,
      weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) target_block_represents_sample four 1,
      cone_box_comm $ weightedDigitFiltration D (j + 1) lo Y,
      weighted_digits_box_carryless_shear D low low (fun _ _ _ ↦ le_rfl) hE one_ne_zero 2]
  simp [indicator_mul_window_and_complement, digit_carryless_linear_pair_combination]

-- @[keep_shukta_api]
open ProjectiveLiftEstimates in
theorem projectiveConvolution {η' l' : ℝ} {mainLineWeight otherLineWeight : ℝ → ℝ≥0} (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) {S : Set ℝ} (hS : MeasurableSet S)
    {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ ↦ l'.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E ↦ l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) (6 : ZMod p)) := open Finset Matrix in by
  have hE := even_basis_first_pair_uniform g
  have hy := O.scaled_up_is_zero_weight_lift h hG l'.toNNReal
  have unit := is_unit_test_slope_matrix (j := j) h
  obtain ⟨hSelectedPairUniform, hThirdInputUniform, hBasePairIndepThird⟩ := locally_uniform_pair_iff.1 $ base_pair_with_third_uniform (p := p) (j := j)
  let X := evalEvenResidueVector (basisImage g 0)
  let Y := evalEvenResidueVector (basisImage g 1)
  let z := indexedStep x (fun E ↦ l'.toNNReal • G.up (j + 1) E) X Y
  have det : IsDeterminedBy (commonRefinement X Y) (evenResiduePair p j 0 1) := by
    intro v w e
    rw [evenResiduePair, ← hg.bundle_step_integral_eq_zero.1, ← hg.bundle_step_integral_eq_zero.2] at e
    have t : ![X v, Y v] = ![X w, Y w] := Matrix.mulVec_injective_of_isUnit unit
      (funext $ Fin.forall_fin_two.2 $ Prod.ext_iff.1 e)
    exact Prod.ext (congrFun t 0) (congrFun t 1)
  have ind := hBasePairIndepThird.mono det fun _ _ e ↦ e
  have fix v : IsFixedOverVariable (commonRefinement X Y) (z v) := by
    obtain ⟨unif, det, -⟩ := projective_pair_uniform_and_equivalent hE v
    exact (product_filtration_fixed_by_pair hx.is_equivariant_replication_family.eqv hy.is_equivariant_replication_family.eqv unif).mono det
  constructor
  · exact ((is_fiber_cone_variable_fixed _).fib _ _ _ fun v _ ↦ fix v).mono det
  ·
    refine eventually_matched_of_coordinate_span_eq h hG hg.sp ?_
    convert IsEventuallyShearMatched.evaluationFiber h hG (projectiveTestNodes p)
      (fun v _ ↦ (hx.lift_projective_pair_matched_and_split h hG g v).1) (6 : ZMod p) using 1
    simp [constantCoordinateWeights, Finset.sum_pair zero_ne_one, recoverAtThreePoints, ProjectiveDigit.three_point_card h.seven_le_prime]
  · have red := And.intro (congrArg reduceFinsuppModPrime hg.1) (congrArg reduceFinsuppModPrime hg.2)
    simp only [SuccessorBasisFiltrations.reduce_residue_vector_add, reduce_residue_vector_smul,
      SuccessorBasisFiltrations.reduce_residue_basis_vector] at red
    rw [hx.embedding_preserves_plane_convolution h hG g _ _,
      hb.projectiveConvolution _ _ _ _ (basis_coordinates_independent g zero_ne_one) S hS,
      graded_target_basis_pair_sum O h hG g zero_ne_one, lifted_basis_sum_eq_of_span_eq h hG g 1 _ _ hg.sp,
      ← graded_target_basis_pair_sum O h hG 1 zero_ne_one]
    simp only [projectiveLineVector, red.1, red.2]
    rfl
  ·
    have n1 := (hx.lift_plane_equiv_endpoint_model h hG hE _ (ProjectiveDigit.three_point_card h.seven_le_prime).ge $ six_not_mem_projective_test_nodes h).1
    rw [endpoint_convolution_eq_line_lifts (D := D) h hb hS _ hE, frameTruncationSum, finset_box_fold_split_two] at n1
    let weight f := successorDigitWeight η l j (recoverAtThreePoints p l') $ S.indicator f
    have n2 := pair_matrix_equiv_residue_digit_model D (by linarith [h.seven_le_prime]) hE unit
      (γ := weight mainLineWeight)
      (γ' := weight otherLineWeight)
      (successor_digit_weight_admissible $ hb.hp.nonneg_memLp_indicator hS)
      $ successor_digit_weight_admissible $ hb.hm.nonneg_memLp_indicator hS
    rw [hg.bundle_step_integral_eq_zero.1, hg.bundle_step_integral_eq_zero.2] at n2
    simp only [testSlopeMatrix, of_apply, cons_val_zero, cons_val_one,
      zero_digit_eq_cast_hom, map_one, liftResidueRepresentative, map_natCast, ZMod.natCast_zmod_val] at n2
    have e := (frame_sum_unit_matrix_invariant (W := W) (uniform_two_component_function hE) _ unit).1
    simp only [frameTruncationSum, finset_box_fold_split_two, cons_val_zero, hg.bundle_step_integral_eq_zero.1, hg.bundle_step_integral_eq_zero.2] at e
    rw [evenPairTruncationSum, e]
    exact relative_equiv_trans n1 $ relative_equiv_symm n2
  ·
    let τ : DigitRenamingGroup := asymptoticSlope _ evenIndexEmbedding $ shearTransform p j (a := 0) (b := 2) (c := 1) (d := 2) $ by omega
    have act (a : PrimePowerCoordinateModule p j) : renameDigits τ (evalEvenResidueVector a) = fun ω ↦ evalEvenResidueVector a ω + (a 0 + a 1) * evenResidueInput p j 2 ω := by
      rw [finitary_rename_digit_linear_form evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power]
      change evalEvenResidueVector (a + (a 0 • residueBasisVector 2 + a 1 • residueBasisVector 2)) = _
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
    have t2 : renameDigits τ (evenResidueInput p j 2) = evenResidueInput p j 2 := by simp [act]
    refine ⟨τ, by simp [act], by simp [act], t2, ?_⟩
    rw [cone_box_comm, recoverAtThreePoints, ← fiber_box_indep_scaled_partition hThirdInputUniform ind.symm _ _ (fun v _ ↦ fix v), smul_fiber_eq_fiber_smul]
    have t11 : renameDigits τ X = fun ω ↦ X ω + evenResidueInput p j 2 ω := by simp [X, act, S0]
    have t21 : renameDigits τ Y = Y := by simp [Y, act, S1]
    have r := hx.is_equivariant_replication_family
    have s := hy.is_equivariant_replication_family
    refine congrArg (realPlaceFourierKernel p _ · _) $ funext fun v ↦ ?_
    obtain ⟨u, c, -⟩ := projective_pair_uniform_and_equivalent hE v
    obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 u
    erw [smul_box_eq, smul_comm τ l'.toNNReal, smul_partitionFiltration τ hThirdInputUniform.1, t2,
      rename_projective_filtration_pair r.eqv s.eqv hE, t11, t21]
    cases v with
    | infty =>
      exact box_shift_eq_with_independent_padding s.eqv hy.le (locally_uniform_pair_iff.2 ⟨hE, hThirdInputUniform, ind⟩)
        (r.replication_bound _ a) $ r.eqv.idempotent_fixes_image a
    | coe q =>
      simp only [z, indexedStep, projectiveLinearDigit, projectiveComplementDigit, add_right_comm _ (evenResidueInput p j 2 _)]
      rw [cone_box_comm $ x _, cone_box_comm $ x _]
      exact box_shift_eq_with_independent_padding r.eqv hx.le (locally_uniform_pair_iff.2 ⟨u, hThirdInputUniform, ind.mono c fun _ _ e ↦ e⟩)
        (s.replication_bound _ b) $ s.eqv.idempotent_fixes_image b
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
theorem pairing_lower_bound_of_tendsto {v : ℕ → X} (lim : Tendsto u atTop (𝓝 x))
    (h : ∀ i, c ≤ conePairing (v i) z) (e : ∀ i, u i = localSubspaceOrderHom v i) : c ≤ conePairing x z :=
  ge_of_tendsto' ((continuous_cone_pairing.tendsto _).comp $ lim.prodMk_nhds tendsto_const_nhds)
    fun i ↦ (pairing_lower_bound_barycenter h i).trans_eq $ congrArg (conePairing · z) (e i).symm
end Cone

/-- Convolves the scaled graded base pair with the window bump filtration on the first reduced vector. -/
def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (a b : PrimePowerCoordinateModule p j) (r : ℝ≥0 := windowUpperNNReal η l) (w := windowBump η l) :=
  r • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F w (reduceFinsuppModPrime a)
/-- Convolves the window bump lift on the first even input with the zero top weight lift on the second. -/
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (r : ℝ≥0 := windowUpperNNReal η l) (w := windowBump η l) :=
  degreeDefect D η l j r w (evenResidueInput p j 0) ⊞₂ degreeDefect D η l j r 0 (evenResidueInput p j 1)

variable [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
theorem lifted_prime_power_family_equivariant : IsEquivariantReplicationFamily (G.up (j + 1)) :=
  SuccessorBasisFiltrations.lifted_filtration_regular h hG
theorem digit_orthogonal_of_graded_box {a b : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) (hb : reduceFinsuppModPrime b ≠ 0) : O.Z.IsDigitOrthogonal
    (O.G' a ⊞₂ O.G' b) :=
  O.Z.is_fiber_cone_digit_orthogonal.cone.box _ (O.lifted_vector_is_negligible h hG ha) _ $ O.lifted_vector_is_negligible h hG hb
theorem lifted_digit_pairing_eq_zero {L L' : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform (commonRefinement L L')) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  rcases locally_uniform_pair_iff.1 hL with ⟨a, b, i⟩
  rcases lifted_prime_power_family_equivariant h hG with ⟨n, r⟩
  exact pairing_eq_zero_of_indep i (r _ a) (n.idempotent_fixes_image a) $ n.idempotent_fixes_image b
variable {O} {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
-- @[keep_shukta_api]
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η l)
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j)
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η l) u = Φ

omit [W.IsDense] h hG in
private theorem successor_weights_sub_test_theta {η' l' : ℝ} (h' : FlatLocus p η' l')
    {a b : ℝ → ℝ≥0} {μ} (e : a μ - thetaSeries η' l' = b μ) (i : ℕ) :
    successorDigitWeight η l j (recoverAtThreePoints p l') a i μ - thetaSeries η' l' =
      successorDigitWeight η l j (windowUpperNNReal η' l') b i μ := by
  unfold successorDigitWeight
  by_cases hw : μ ∈ truncateAtLevel η l <;> split_ifs <;> simp_all [windowIndicator, recover_at_three_points_eq_upper_add h']

open SuccessorBasisFiltrations in
theorem exists_limit_of_valuation_cauchy {η' l' : ℝ} (h' : FlatLocus p η' l')
    (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) :
    let ρ := windowUpperNNReal η' l'
    let β := windowBump η' l'
    let ξ := gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ρ β
    let model := windowPairModel D η l j ρ β
    ∃ Φ, Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ ∧ O.gradedTarget Φ = ξ ∧
      IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ ∧
      IsReductionCompatible (evenPairTruncationSum W j) Φ model ∧
      (IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ) := open Finset DigitBlock in by
  intro ρ β ξ model
  let θ := thetaSeries η' l'
  have htheta := recover_at_three_points_eq_upper_add h'
  have a := hb.hp.nonneg_memLp_indicator hS
  have a' := hb.hm.nonneg_memLp_indicator hS
  let v := boxReplicatedPairComplement j θ u
  have w := @isDigitWeight_windowBump p _ η' l'
  have e := @LiftBasisCoordinates.reduced_standard_basis_ne_zero p _ j
  have d := @(digit_orthogonal_of_graded_box O h hG (e 0) $ e 1).filtrationEntropyProfile
  have n : radialNorm (O.G' (residueBasisVector 0) ⊞₂ O.G' (residueBasisVector 1)) ^ 2 = _ :=
    ProjectiveLiftEstimates.two_lifted_basis_norm_sq O h hG 1
  have G2 : radialNorm ξ ^ 2 = ρ ^ 2 * (2 * (j * windowLogWidth η)) + ∫ μ, (β μ * β μ : ℝ) ∂logDigitMeasure p :=
    by
      dsimp only [ξ, gradedWindowPair]
      erw [radial_norm_sq_box, cone_pairing_smul_left,
        (d w).1 _ $ e 0,
        radial_norm_smul, mul_pow, n, ← cone_pairing_self,
        O.Z.vector_pairing_eq_basis_pairing w w $ e 0, O.slopeMeasure h hG]
      simp [β]
  have W2 : radialNorm model ^ 2 = radialNorm ξ ^ 2 := by
    rw [G2, ← cone_pairing_self]
    have u := @two_standard_residue_inputs_uniform p _ j
    obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 u
    have z := @IsDigitWeight.const p _ 0
    have adm := @successor_digit_weight_admissible p _ η l j ρ
    have A := adm w
    have B := adm z
    refine (weighted_pair_add_box_and_pairing D A B A B u).2.trans ?_
    erw [successor_digit_pairing h w w a, successor_digit_pairing h z z b]
    simp
    ring
  have EM i : IsEventuallyShearMatched G 1 (constantCoordinateWeights {0, 1} ρ) (v i) ∧
      radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget (v i)) ξ := by
    let g := shearFreshIntoBase p j i
    have sp : CoordinateSubspace g {0, 1} = CoordinateSubspace 1 {0, 1} := by
      simp [CoordinateSubspace, g, basisImage, shearFreshIntoBase, shearTransform]
    have up := eventually_matched_of_coordinate_span_eq h hG sp.symm hu.lift_eventually_shear_matched
    have neg k := signed_model_eventually_shear_matched h hG g $ Finsupp.single k (-1)
    simp only [LiftBasisCoordinates.signed_basis_neg_single_eq_complement] at neg
    have sc := ((neg 0).box h hG $ neg 1).smul h hG θ
    rw [← pair_block_negate_eq_box _ zero_ne_one, inward_shear_complement_eq_residue_sum] at sc
    constructor
    · refine eventually_matched_of_coordinate_span_eq h hG sp ?_
      convert! up.box h hG sc
      simp [constantCoordinateWeights, Finset.sum_pair zero_ne_one, htheta]
      abel
    have M k := (neg k).stepBoxUnion_mem_sublattice
    have c k m : conePairing (O.gradedTarget $ (transformedCoordinateBlock evenIndexEmbedding g k).negateInput W) (O.G' $ basisImage g m) =
        if k = m then -(j * windowLogWidth η) else 0 := by
      refine (O.embedding_pairing_on_matched_closure h hG (M k)
        $ (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g m).stepBoxUnion_mem_sublattice).trans ?_
      rcases hG.up_filtration_properties h j.le_succ with ⟨⟨a, -⟩, -, -, -, f, -⟩
      split_ifs with e
      · subst m
        have b := even_basis_eval_uniform g k
        have q := even_basis_block_is_coordinate g k
        have t := partition_compatible_of_disjoint $ (a.idempotent_fixes_image b).on q.ge
        rw [MetricCone.FlatLocus, q.top, cone_pairing_comm, f _ b, cone_pairing_comm] at t
        linarith
      · exact pairing_block_away_eq_zero (replication_bound _).2 (finitely_supported_top _).2 $
          a.equivariant_other_coord_outside_block g e
    rw [G2]
    dsimp only [ξ, gradedWindowPair, v, θ, ρ, β]
    erw [← O.slopeMeasure h hG,
      O.embedding_box_on_matched_closure h hG up.stepBoxUnion_mem_sublattice sc.stepBoxUnion_mem_sublattice,
      O.embedding_preserves_nnreal_smul, ← inward_shear_complement_eq_residue_sum, pair_block_negate_eq_box _ zero_ne_one,
      O.embedding_box_on_matched_closure h hG (M 0) $ M 1, hu.gradedTarget, cone_pairing_comm]
    grw [← pairing_sum_le_pairing_box, ← OrthogonalFiltrationGeometry.pairing_box_translate_expand,
      ← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box,
      cone_pairing_smul_right $ thetaSeries η' l', cone_pairing_comm _ $ _ ⊞₂ _,
      ← OrthogonalFiltrationGeometry.pairing_box_translate_expand]
    simp only [cone_pairing_smul_left, cone_pairing_smul_right, cone_pairing_self, n,
      ← @reduce_residue_basis_vector p _ j,
      (d a).1 _ $ e 0, (d a').1 _ $ e 1,
      cone_pairing_comm $ O.Z.F (windowBump η' l') _, (d w).1 _ $ e 0,
      O.Z.vector_pairing_eq_basis_pairing a w $ e 0]
    grw [← pairing_sum_le_pairing_box, ← pairing_sum_le_pairing_box]
    have hm := O.Z.measure_compl_digit_interval
    have eInt := integral_congr_ae $ Eventually.mono (mem_ae_iff.2 hm) fun _ hμ ↦ (hb.main_weight_mul_bump_eq h' hA hμ).2
    rw [integral_add (by simpa using (w.mul w).integrable_of_moment_or_weight hm)
      $ (w.integrable_of_moment_or_weight hm).const_mul _, integral_const_mul] at eInt
    simp (disch := omega) [← (@shear_fresh_into_base_images p j i).2.2, g, (O.totalValuation h hG w g _ 0).2, c,
      O.Z.pairing_F_F_eq_zero_of_independent a' w $ basis_coordinates_independent g one_ne_zero,
      ↓eInt, htheta]
    linarith
  have M i := (EM i).1
  have E i := (EM i).2
  rcases isSplitSurjective_fromRows_left D (by linarith [h.seven_le_prime])
    (successor_digit_weight_admissible a) (successor_digit_weight_admissible a') (θ)
    hu.fix hu.tendsto_of_approximation (ξ := model) $ by
      symm
      unfold model windowPairModel
      congr 1 <;> refine weighted_digits_eq_of_eq_on_interval D
        (fun i ↦ (successor_digit_weight_admissible ?_ i).subtractProfiles measurable_const)
        (successor_digit_weight_admissible ?_) (fun _ hi _ t ↦ ?_) (even_residue_coordinate_digit_relation _).unitIntervalMeasure
      exacts [a, w, successor_weights_sub_test_theta h' (hb.main_weight_mul_bump_eq h' hA t).1 _,
        a', .const 0, successor_weights_sub_test_theta h' (tsub_eq_zero_of_le $
          (Set.indicator_le_self S otherLineWeight _).trans (hb.val _ t).1) _]
  with ⟨C, hc⟩
  choose r _ hr hx using hc
  let b m := localSubspaceOrderHom fun i ↦ v $ m+i
  let δ (N : ℕ) := √(C / (N+1))
  have T : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  have A m := IsEventuallyShearMatched.local_subspace_mem_closed h hG fun i ↦ M $ m+i
  have bound m N : dist (O.gradedTarget $ b m N) ξ ≤ δ N ∧ r m N ≤ δ N := by
    have L := pairing_lower_bound_barycenter (fun i ↦ E $ m+i) N
    erw [← embedding_preserves_matched_averages h hG O.T fun i ↦ (M $ m+i).stepBoxUnion_mem_sublattice] at L
    have H := hr m N
    rw [W2] at H
    have e := dist_sq_eq_norm_sq_sub_pairing (O.gradedTarget $ b m N) ξ
    rw [SuccessorFiltrationRealization.embedding_preserves_filtration_norm] at e
    constructor <;> apply Real.le_sqrt_of_sq_le <;> nlinarith
  have tg m := tendsto_iff_dist_tendsto_zero.2 $ squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (bound m N).1) T
  have iso m n i k := O.embedding_dist_eq_on_matched_closure h hG
    (A m i).stepBoxUnion_mem_sublattice (A n k).stepBoxUnion_mem_sublattice
  rcases cauchySeq_tendsto_of_complete (u := b 0) $ by
    simpa only [Metric.cauchySeq_iff, b, v, iso] using (tg 0).cauchySeq
  with ⟨Φ, t⟩
  have F : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ := fun g I hg hd ↦ by
    obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j I
    have K := common_fixed_set_is_closed_cone (X := W.M.F) {g}
    refine K.2.mem_of_tendsto (t.congr_dist (f₂ := b m) ?_) (.of_forall fun N ↦ ?_) g rfl
    · simpa only [b, v, iso, dist_self] using (tg 0).dist (tg m)
    exact (uniform_barycenter_properties _ N).2.2.2 _ (K.elim IsBoxCone.is_nonempty_closed_geodesic_convex) fun i _ _ e ↦
      e ▸ ((fixed_off_is_closed_cone _).1.box _
        ((even_residue_pair_digit_relation zero_ne_one).fixed_off_of_depends_on hu.fix |>.mono Finset.subset_union_left) _
        ((fixed_off_is_closed_cone _).1.smul θ _ $ sum_complement_supported_on_union
          (even_residue_pair_digit_relation zero_ne_one) (even_residue_pair_digit_relation $ by omega)
          $ even_coordinate_pair_support_disjoint $ by omega)) g I hg (disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  have td := tendsto_iff_dist_tendsto_zero.1 t
  have mc : Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ := mem_closure_of_tendsto t (.of_forall (A 0))
  have gt := tendsto_nhds_unique ((O.T.gradedTarget.lipschitz_filtration_morphism.continuous.tendsto _).comp t) (tg 0)
  refine ⟨Φ, mc, gt, F, le_antisymm ?_ (ray_dist_nonneg ..), fun hF ↦ ?_⟩
  · refine ge_of_tendsto' (by simpa using td.add $ T.add T) fun N ↦ (hx 0 N Φ F).trans ?_
    grw [dist_comm, add_assoc, (bound 0 N).2]
  let P := restrictToDigitInterval W (θ) u
  have pc i := (fixed_over_variable_is_closed_cone $ evenResiduePair p j 0 1).elim fun K C ↦ proj_closed_cone_properties K C $ v i
  have eq i := threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair i) hu.fix $ θ
  simp [inward_shear_complement_eq_residue_sum, projFixedOverVariable] at eq
  simp [v, boxReplicatedPairComplement, ← eq] at pc
  have L := pairing_lower_bound_of_tendsto t (fun i ↦ (pc $ 0+i).2.1.ge) fun _ ↦ rfl
  have L' := (pc 0).2.2.2.2 Φ hF
  have H := E 0
  rw [← gt, SuccessorFiltrationRealization.embedding_preserves_filtration_norm,
    O.embedding_pairing_on_matched_closure h hG (M 0).stepBoxUnion_mem_sublattice (coordinateMatchedClosure.mem_closure_of_shear_matched mc)] at H
  change P = Φ
  simp only [v, boxReplicatedPairComplement] at H
  exact (ConeCalculus.eq_of_norm_sq_sum_le_pairing (by nlinarith)).symm
end
section
variable {j : ℕ} {η l : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {B : DigitFiltrationModel p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : DigitVector p}
theorem flat_locus_of_nonzero_digit_coordinate (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.FlatLocus (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  (B.opposite_pairs hγ (coordinate_covector_is_finite i) hd).is_split_along_iff_flat_locus.1
    ((hy.filtrationEntropyProfile hγ).2.2 d _ (coordinate_covector_is_finite i) hd)
theorem digit_orthogonal_box_assoc (hγ : IsDigitWeight p γ) (hy : B.IsDigitOrthogonal y) (hy' : B.IsDigitOrthogonal y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  rw [cone_box_comm _ y', ← FlatLocus.box_assoc_on_compatible_points
    (B.opposite_pairs hγ (coordinate_covector_is_finite i) hi)
    (flat_locus_of_nonzero_digit_coordinate hγ hy' hi) $ flat_locus_of_nonzero_digit_coordinate hγ hy hi, cone_box_comm y' y]
/-- A coordinate separating two independent digit vectors lets the two digit orthogonal parts be convolved together before the digit parts. -/
theorem box_exchange_of_separating_coordinate {δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hδ : IsDigitWeight p δ)
    (hy : B.IsDigitOrthogonal y) (hy' : B.IsDigitOrthogonal y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {φ : DigitCovector p}
    (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) (hd' : φ d' = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F δ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F δ d') := open FlatLocus in by
  have hn : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.opposite_pairs hγ hφ hd
  have f {z} (hz : B.IsDigitOrthogonal z) :=
    o.is_split_along_iff_flat_locus.1 ((hz.filtrationEntropyProfile hγ).2.2 _ _ hφ hd)
  have q : MetricCone.FlatLocus (B.F γ d) (B.H γ φ) (B.F δ d') := by
    rw [MetricCone.FlatLocus, cone_pairing_comm, B.pairing_F_F_eq_zero_of_independent hγ hδ ind,
      B.pairing_F_H_eq_zero_of_annihilates hδ hγ hφ hn hd', add_zero]
  have e := box_assoc_on_compatible_points o (box o (f hy') q) (f hy)
  have e' := box_assoc_on_compatible_points o (box o (f hy') (f hy)) q
  grind only [cone_box_comm, digit_orthogonal_box_assoc]
end DigitFiltrationModel
variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {u Φ : W.M.F}
-- @[keep_shukta_api]
theorem ConfigurationConvergence.replication_bound {ρ : ℝ≥0} {γ : ℝ → ℝ≥0}
    (w : IsDigitWeight p γ) (on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ)
    (approx : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j ρ γ)) :
    IsNonpositiveOnFixedPoints Φ := by
  obtain ⟨_, _, R⟩ := exists_finite_digit_comparison_frame W j 2
  have adm := @successor_digit_weight_admissible p _ η l j $ ρ
  have a := adm w
  have b := adm $ .const 0
  have reg := @weighted_digit_filtration_regular p _ W D _ $ j + 1
  have x := reg a
  have y := reg b
  have d := @even_residue_pair_digit_relation p _ j 0 1 zero_ne_one
  simpa using IsReductionCompatible.replication_bound R.opposite_pairs
    (R.opposite_pairs.is_split_along_box (R.weighted_even_digit_opposite_compatible D a two_pos)
      $ R.weighted_even_digit_opposite_compatible D b one_lt_two) ((R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ on
      $ d.fixed_off_of_depends_on $ product_filtration_fixed_by_pair x.eqv y.eqv d.unitIntervalMeasure).trans approx)
    (product_filtration_nonnegative x y d.unitIntervalMeasure) R.inv 0
include h hG
theorem act_on_graded_lifted_vector (g : PrimePowerFinitaryAut p j) {v : W.M.F} {c : ℝ≥0} {γ : ℝ → ℝ≥0}
    (hγ : IsDigitWeight p γ)
    (e : O.gradedTarget v = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) c γ) :
    O.gradedTarget (asymptoticSlope _ evenIndexEmbedding g • v) = gradedWindowPair O (basisImage g 0) (basisImage g 1) c γ := by
  have L := (lifted_prime_power_family_equivariant h hG).eqv
  have nz := @LiftBasisCoordinates.reduced_standard_basis_ne_zero p _ j
  have A {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
      O.T.b.actOnFiltration2 g (O.G' a) = O.G' (g.1 a) := by
    simp only [O.T.ultralimit_embedding_equivariant, even_basis_action_apply, L.equivariance_eval_even_vector g ha]
  rw [SuccessorFiltrationRealization.gradedTarget, ← even_basis_action_apply, ← O.T.ultralimit_embedding_equivariant,
    ← SuccessorFiltrationRealization.gradedTarget, e]
  simp [gradedWindowPair, ← A (nz 0), ← A (nz 1), ← O.realization_step_equivariant h hG hγ g (nz 0),
    SubspaceSystemAction.actOnFiltration2, map_filtration_convolution, map_filtration_smul]
open SuccessorBasisFiltrations in
/-- Convolving a translated copy of the configuration with the sheared copy agrees with convolving it with the original. -/
theorem graded_target_box_of_two_basis_pairs {ρ : ℝ≥0} {γ : ℝ → ℝ≥0}
    (hγ : IsDigitWeight p γ) {Φ : W.M.F} (i : ℕ)
    (mem : Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ)
    (base : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ρ γ) :
    asymptoticSlope _ evenIndexEmbedding (shearFreshIntoBase p j i * baseFreshPairSwap p j i) • Φ ⊞₂
      asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ =
    Φ ⊞₂ asymptoticSlope _ evenIndexEmbedding (baseFreshPairSwap p j i) • Φ := open coordinateMatchedClosure Finset Submodule in by
  let σ := baseFreshPairSwap p j i
  let τ := shearFreshIntoBase p j i
  obtain ⟨sa, sb, -⟩ := @pair_swap_basis_images p j i
  obtain ⟨A, B, -⟩ := @shear_fresh_into_base_images p j i
  have img {a b} (e : basisImage σ a = residueBasisVector b) :
      basisImage (τ * σ) a = basisImage τ b := congrArg τ.1 e
  let r := 2 * i + 2
  let s := 2 * i + 3
  let g := shearTransform p j (a := 0) (b := r) (c := 1) (d := s) (by dsimp [r, s]; omega)
  obtain ⟨a, b, fixed⟩ : basisImage g 0 = residueBasisVector 0 + residueBasisVector r ∧
      basisImage g 1 = residueBasisVector 1 + residueBasisVector s ∧
      ∀ l, l ≠ 0 → l ≠ 1 → basisImage g l = residueBasisVector l := by
    refine ⟨?_, ?_, fun l h0 h1 ↦ ?_⟩ <;> simp [g, r, s, basisImage, shearTransform, *]
  have c := fixed r (by omega) $ by omega
  have d := fixed s (by omega) $ by omega
  have f0 := (img sa).trans A
  have f1 := (img sb).trans B
  have mc (g : PrimePowerFinitaryAut p j) :
      asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} ρ := by
    simpa using coordinateMatchedClosure.move h hG mem g
  have ea := act_on_graded_lifted_vector h hG (τ * σ) hγ base
  have ec := act_on_graded_lifted_vector h hG σ hγ base
  have x := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (f0.trans a.symm) $ f1.trans b.symm) (mc $ τ * σ)
  have y := finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (sa.trans c.symm) $ sb.trans d.symm) (mc σ)
  have z := finiteCoordinateSubmodule h hG (g' := 1) (coordinate_pair_span_eq_of_images_eq sa sb) (mc σ)
  have hd : Disjoint ({0, 1} : Finset ℕ) {r, s} := by
    simp [Finset.disjoint_left, r, s] <;> omega
  let S : Finset ℕ := {0, 1} ∪ {r, s}
  have span : CoordinateSubspace 1 S = CoordinateSubspace g S := by
    apply eq_of_forall_ge_iff
    intro P
    simp only [CoordinateSubspace, span_le, Set.subset_def, Set.forall_mem_image,
      S, Finset.mem_coe, forall_mem_union, forall_mem_insert, mem_singleton, forall_eq, a, b, c, d]
    exact and_congr_left fun ⟨c, d⟩ ↦ and_congr (P.add_mem_iff_left c).symm (P.add_mem_iff_left d).symm
  apply O.embedding_inj_on_matched_closure h hG (mem_closure_of_shear_matched $ box h hG hd x y)
    $ mem_closure_of_shear_matched $ finiteCoordinateSubmodule h hG span $ box h hG hd mem z
  simp (disch := exact mem_closure_of_shear_matched $ by assumption) only
    [O.embedding_box_on_matched_closure h hG, gradedWindowPair, ea, ec, base, f0, f1]
  rw [sa, sb]
  have ind (g : PrimePowerFinitaryAut p j) := basis_coordinates_independent g (show 0 ≠ r by omega)
  have li0 := ind 1
  simp [basisImage] at li0
  have li := ind g
  have nz := b ▸ reduced_basis_image_ne_zero g 1
  rw [a, c] at li
  have orth {a b} ha hb :=
    O.Z.is_fiber_cone_digit_orthogonal.cone.smul (ρ) _ $ digit_orthogonal_of_graded_box O h hG (a := a) (b := b) ha hb
  have n := @LiftBasisCoordinates.reduced_standard_basis_ne_zero p _ j
  have k := orth (n r) $ n s
  let U (g : PrimePowerFinitaryAut p j) a := G.up (j + 1) (evalEvenResidueVector (basisImage g a))
  have grad (g : PrimePowerFinitaryAut p j) (a b c d : ℕ) :
      (O.G' (basisImage g a) ⊞₂ O.G' (basisImage g b)) ⊞₂ (O.G' (basisImage g c) ⊞₂ O.G' (basisImage g d)) =
        O.gradedTarget ((U g a ⊞₂ U g b) ⊞₂ (U g c ⊞₂ U g d)) := by
    dsimp only [U]
    have k := (shear_matched_closure_is_closed_cone h hG g).1
    have U i := (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG g i).stepBoxUnion_mem_sublattice
    simp (disch := solve_by_elim [U, k.box]) only
      [O.embedding_box_on_matched_closure h hG]
  have e1 := grad g 0 1 r s
  simp (disch := omega) only [U, a, b, fixed, evalEvenResidueVector, hom_eval_add] at e1
  have le := (hG.up_filtration_properties h j.le_succ).2.1
  have u := lifted_prime_power_family_equivariant h hG
  have e := product_filtration_mono u u u.eqv u.eqv le le _ _
    ((even_residue_pair_digit_relation zero_ne_one).commonRefinement
      (even_residue_pair_digit_relation (show r ≠ s by omega))
      $ even_coordinate_pair_support_disjoint $ by omega).unitIntervalMeasure
  have ex {d d' : DigitVector p} (he : LinearIndependent (ZMod p) ![d, d']) {x y}
      (hx : O.Z.IsDigitOrthogonal x) (hy : O.Z.IsDigitOrthogonal y) :=
    box_exchange_of_separating_coordinate hγ hγ hx hy he (show IsFiniteNonzeroCovector p (Finsupp.lapply 0) from coordinate_covector_is_finite 0)
  rw [ex li (orth (by simpa using li.ne_zero 0) nz) k,
    ex li0 (orth (n 0) $ n 1) k,
    reduce_residue_vector_add, O.Z.vector_basis_shear_box hγ li0, ← smul_box_distrib, ← smul_box_distrib, e1.trans $ (congrArg O.gradedTarget e).trans (grad 1 0 1 r s).symm] <;>
    first | rfl | simp [reduce_residue_vector_add, reduce_residue_basis_vector]

-- @[keep_shukta_api]
theorem ConfigurationConvergence.idempotent_fixes_image {ρ : ℝ≥0} {γ : ℝ → ℝ≥0} (w : IsDigitWeight p γ)
    (on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ)
    (mem : Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ)
    (base : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ρ γ)
    (nonpos : IsNonpositiveOnFixedPoints Φ) : IsFixedOverVariable (evenResiduePair p j 0 1) Φ := by
  have support (g : PrimePowerFinitaryAut p j) :
      (transformedEvenPairBlock g 0 1).IsFinitelySupportedSubspace (asymptoticSlope _ evenIndexEmbedding g • Φ) := by
    simpa [DigitBlock.IsFinitelySupportedSubspace, transformedEvenPairBlock] using on
  intro γ hγ
  obtain ⟨J, r⟩ := γ.2
  obtain ⟨m, hm⟩ := @exists_translate_dist_sq_eq_two_norm_sq p j $ J ∪ evenCoordinatePairSupport p j 0 1
  obtain ⟨hJ, h0⟩ := Finset.disjoint_union_right.1 $ hm m le_rfl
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
    (support _)
  have t := transformed_even_pair_block_is (τ * σ) zero_ne_one
  simp only [(img sa).trans A, (img sb).trans B, hom_eval_add] at t
  have off := off_block_setoid_eq_of_pair_images (by omega) ((img c).trans $ fix 0 (by omega) $ by omega)
    ((img d).trans $ fix 1 (by omega) $ by omega) fun l a b c d ↦ (img $ f l a b c d).trans $ fix l c d
  have hy := smul_eq_self_of_block_fiber_preserving (γ := γ) (support (τ * σ))
    (fun ω ↦ t ▸ by
      simpa only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
        using! (congrFun (congrArg₂ (· + ·) hγ $ Renaming.rename_eq_of_disjoint_support r hJ.symm rel.dependsOn_of_digit_relation) $ γ.1 ω).symm)
    (by
      intro a b e
      rw [off] at e ⊢
      rw [← PartitionSupport.complCoord_move_disjoint r hJ.symm]
      simpa only [HasSpliceSupportBounds.partition_move_iff, Equiv.symm_apply_apply] using e)
  have fl := graded_target_box_of_two_basis_pairs h hG w m mem base
  have e := congrArg (γ • ·) fl
  rw [smul_box_eq, smul_box_eq, hy, standard_block_on_iff_supported.1 hx γ J r hJ] at e
  have away := on.complCoordPartition h0
  apply dist_eq_zero.1
  rw [← (box_dist_assoc_of_away (nonpos.g _) hx
    (standard_block_outside_iff.2 $ away.g r hJ) $ standard_block_outside_iff.2 away).1,
    cone_box_comm _ $ γ • Φ, cone_box_comm _ Φ, ← e, fl, dist_self]
end
section
variable {j : ℕ} {η l : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}

variable [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {u Φ : W.M.F}
private theorem proj_fixed_left {K : Type} [Field K] {V : FilteredSubspaceSystem K} {Γ : Type} (Z : DigitSampleSpace → Γ) (x : V.M.F) :
    IsFixedOverVariable Z (projFixedOverVariable Z x) :=
  (fixed_over_variable_is_closed_cone Z).elim fun K C ↦ (proj_closed_cone_properties K C x).1
include h hG
/-- A converged configuration convolved with the third lifted input equals its swapped configuration convolved with the second lifted input. -/
theorem ConfigurationConvergence.box_lifted_third_eq_swap_box_second {ρ : ℝ≥0} {γ : ℝ → ℝ≥0}
    (hγ : IsDigitWeight p γ) (mem : Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ)
    (base : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ρ γ) :
    Φ ⊞₂ ρ • G.up (j + 1) (evenResidueInput p j 2) =
      asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂
        ρ • G.up (j + 1) (evenResidueInput p j 1) := by
  have nz := @LiftBasisCoordinates.reduced_standard_basis_ne_zero p _ j
  have ub := (shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)).1
  have U i : G.up (j + 1) (evenResidueInput p j i) ∈ shearMatchedClosure G 1 :=
    (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG 1 i).stepBoxUnion_mem_sublattice
  have R i := ub.smul ρ _ $ U i
  let g := coordinateSwapAutomorphism p j 1 2
  have mv : asymptoticSlope _ evenIndexEmbedding g • Φ ∈ coordinateMatchedClosure G g {0, 1} ρ := by
    simpa using coordinateMatchedClosure.move h hG mem g
  have E := act_on_graded_lifted_vector h hG g hγ base
  have M := coordinateMatchedClosure.mem_closure_of_shear_matched mem
  have s0 : basisImage (coordinateSwapAutomorphism p j 1 2) 0 = residueBasisVector 0 := coordinate_swap_apply_basis 1 2 0
  have s1 : basisImage (coordinateSwapAutomorphism p j 1 2) 1 = residueBasisVector 2 := coordinate_swap_apply_basis 1 2 1
  have sU := coordinateMatchedClosure.mem_closure_of_shear_matched $ coordinateMatchedClosure.finiteCoordinateSubmodule h hG (coordinate_pair_span_eq_of_images_eq (g' := 1) s0 s1) mv
  have L := lifted_prime_power_family_equivariant h hG
  have F i := L.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 1 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 1 2) b) :=
    (box_dist_assoc_of_indep (locally_uniform_pair_iff.1
      (base_pair_with_third_uniform.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _)) :
        IsLocallyUniform (commonRefinement (evenResidueInput p j 0) (evenResiduePair p j 1 2)))).2.2
      (L.replication_bound _ (even_residue_coordinate_digit_relation 0).unitIntervalMeasure) (F 0) ha hb).2
  have k a := O.Z.is_fiber_cone_digit_orthogonal.cone.smul ρ _
    $ O.lifted_vector_is_negligible h hG $ nz a
  have e a b := O.Z.is_fiber_cone_digit_orthogonal.cone.smul ρ _
    $ digit_orthogonal_of_graded_box O h hG (nz a) $ nz b
  have assoc a b := digit_orthogonal_box_assoc hγ (e 0 a) (k b) (nz 0)
  apply O.embedding_inj_on_matched_closure h hG (ub.box _ M _ $ R 2) $ ub.box _ sU _ $ R 1
  rw [O.embedding_box_on_matched_closure h hG M $ R 2, O.embedding_box_on_matched_closure h hG sU $ R 1,
    O.embedding_preserves_nnreal_smul, O.embedding_preserves_nnreal_smul, base, E, gradedWindowPair, gradedWindowPair, s0, s1, assoc 1 2,
    assoc 2 1, ← smul_box_distrib, ← smul_box_distrib]
  simp (disch := solve_by_elim [U, ub.box]) only [← O.embedding_box_on_matched_closure h hG (g := 1)]
  rw [← c ((F 1).mono $ determined_by_pair_left _ _) $ (F 2).mono $ determined_by_pair_right _ _, cone_box_comm $ G.up _ $ evenResidueInput p j 1,
    c ((F 2).mono $ determined_by_pair_right _ _) $ (F 1).mono $ determined_by_pair_left _ _]
theorem ConfigurationConvergence.split {ρ : ℝ≥0} (hfix : IsFixedOverVariable (evenResiduePair p j 0 1) Φ)
    (sw : Φ ⊞₂ ρ • G.up (j + 1) (evenResidueInput p j 2) =
      asymptoticSlope _ evenIndexEmbedding (coordinateSwapAutomorphism p j 1 2) • Φ ⊞₂ ρ • G.up (j + 1) (evenResidueInput p j 1)) :
    Φ = ρ • G.up (j + 1) (evenResidueInput p j 1) ⊞₂ projFixedOverVariable (evenResidueInput p j 0) Φ := open Prod in by
  set g := asymptoticSlope _ evenIndexEmbedding $ coordinateSwapAutomorphism p j 1 2
  have n := regular_filtration_nnreal_smul (lifted_prime_power_family_equivariant h hG) $ ρ
  have A i := n.replication_bound _ (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have B i := n.eqv.idempotent_fixes_image (even_residue_coordinate_digit_relation i).unitIntervalMeasure
  have ren i : renameDigits g (evenResidueInput p j i) = evenResidueInput p j (Equiv.swap 1 2 i) := by
    rw [finitary_rename_digit_linear_form evenIndexEmbedding SuccessorBasisFiltrations.two_le_succ_prime_power]
    exact congrArg evalEvenResidueVector $ coordinate_swap_apply_basis 1 2 i
  have e4 : renameDigits g (evenResidueInput p j 0) = evenResidueInput p j 0 := ren 0
  have e5 : renameDigits g (evenResidueInput p j 1) = evenResidueInput p j 2 := ren 1
  have hComplementSupported : IsFixedOverVariable (evenResiduePair p j 0 2) (g • Φ) := by
    rw [evenResiduePair, ← e4, ← e5]
    exact hfix.smul _
  have hLimitFixedOverSwappedPair : IsFixedOverVariable (evenResiduePair p j 1 0) Φ :=
    hfix.mono fun _ _ e ↦ Prod.ext (congrArg snd e) $ congrArg fst e
  have h₁ := (joint_uniform_rotate_triple (@base_pair_with_third_uniform p _ j)).indep_generated_of_disjoint_supports
  have h₂ : Indep (evenResidueInput p j 2) (evenResiduePair p j 1 0) := (locally_uniform_pair_iff.1 base_pair_with_third_uniform).2.2.symm.mono
    (fun _ _ e ↦ e) (determined_by_of_comp _ Prod.swap)
  let P (x : W.M.F) := projFixedOverVariable (evenResiduePair p j 1 0) x
  have e := congrArg P sw
  dsimp only [P] at e
  rw [cone_box_comm Φ, cone_box_comm (g • Φ),
    proj_box_eq_proj_right_of_indep h₂ (fun _ _ e ↦ e) (A 2) (B 2) hLimitFixedOverSwappedPair,
    proj_joint_box_of_indep h₁ (determined_by_pair_left _ _) (A 1) (B 1) hComplementSupported, ← e4,
    ← smul_proj_over_variable, proj_fixed_left _ _ g e4] at e
  rwa [projFixedOverVariable,
    proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone _).elim IsBoxCone.is_nonempty_closed_geodesic_convex)
      hLimitFixedOverSwappedPair] at e
theorem ConfigurationConvergence.lift {η' l' : ℝ} (h' : FlatLocus p η' l') :
    let E := evenResidueInput p j
    let ρ := windowUpperNNReal η' l'
    let β := windowBump η' l'
    ∀ (on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ)
      (mem : Φ ∈ coordinateMatchedClosure G 1 {0, 1} ρ)
      (base : O.gradedTarget Φ = gradedWindowPair O (residueBasisVector 0) (residueBasisVector 1) ρ β)
      (approx : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j ρ β))
      (cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ)
      {a a' : ℝ → ℝ≥0} (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') a a' u),
        O.Lift ρ β (extendOnVariableOrbit (E 0) (projFixedOverVariable (E 0) Φ)) ∧
          restrictToDigitInterval W (thetaSeries η' l') u = projFixedOverVariable (E 0) Φ ⊞₂ ρ • G.up (j + 1) (E 1) :=
  open Prod IsDigitWeight in by
  intro E ρ β on mem base approx cut a a' hu
  have htheta := recover_at_three_points_eq_upper_add h'
  have L := lifted_prime_power_family_equivariant h hG
  have w := isDigitWeight_windowBump (p := p) η' l'
  have nonpos := replication_bound w on approx
  have hfix := idempotent_fixes_image h hG w on mem base nonpos
  have sp := split h hG hfix $
    box_lifted_third_eq_swap_box_second h hG w mem base
  unfold gradedWindowPair at base
  unfold windowPairModel at approx
  set y := projFixedOverVariable (E 0) Φ
  obtain ⟨u0, u1, ind⟩ := locally_uniform_pair_iff.1 (@base_pair_with_third_uniform p _ j).joint_uniform_fst
  have up0 := L.eqv.idempotent_fixes_image u0
  have fy : IsFixedOverVariable (E 0) y := proj_fixed_left _ _
  obtain ⟨eqv, qy⟩ := orbit_extension_equivariant_of_uniform u0 fy
  set q := extendOnVariableOrbit (E 0) y
  have Ls := regular_filtration_nnreal_smul L $ ρ
  have a1 := Ls.replication_bound _ u1
  have b1 := Ls.eqv.idempotent_fixes_image u1
  have cf {Γ : Type} (Z : DigitSampleSpace → Γ) := (fixed_over_variable_is_closed_cone (X := W.M.F) Z).1
  have ny : IsNonpositiveOnFixedPoints y := by
    rw [nonpositive_on_fixed_iff_proj_eq_zero, ← (invariant_part_box_of_indep ind.symm a1 b1 fy).1, ← sp, ← nonpositive_on_fixed_iff_proj_eq_zero]
    exact nonpos
  have reg : IsEquivariantReplicationFamily q := ⟨eqv, fun L hL ↦ by
    obtain ⟨g, rfl⟩ := IsLocallyUniform.conj u0 hL
    rw [← eqv g _ u0, qy]
    exact ny.g g⟩
  have U i : G.up (j + 1) (E i) ∈ shearMatchedClosure G 1 :=
    (SuccessorFiltrationRealization.up_coord_eventually_shear_matched h hG 1 i).stepBoxUnion_mem_sublattice
  have nz := @LiftBasisCoordinates.reduced_standard_basis_ne_zero p _ j
  have orth a := O.lifted_vector_is_negligible h hG $ nz a
  have sm {z} := O.Z.is_fiber_cone_digit_orthogonal.cone.smul ρ z
  have d0 : reduceFinsuppModPrime (residueBasisVector 0 : PrimePowerCoordinateModule p j) 0 ≠ 0 := by
    simp [SuccessorBasisFiltrations.reduce_residue_basis_vector]
  have pair F (hF : IsLocallyUniform F) : conePairing (q F) (G.up (j + 1) F) = ρ * (j * windowLogWidth η) := by
    obtain ⟨g, rfl⟩ := IsLocallyUniform.conj u0 hF
    rw [← eqv g _ u0, ← L.eqv g _ u0, pairing_smul_eq, qy,
      ← indep_box_pairing_eq_right ind.symm a1 b1 fy up0, ← sp,
      ← O.embedding_pairing_on_matched_closure h hG (coordinateMatchedClosure.mem_closure_of_shear_matched mem) (U 0)]
    rw [base, cone_pairing_comm,
      MetricCone.FlatLocus.pairing_sum_le_pairing_box (O.Z.opposite_pairs w (coordinate_covector_is_finite 0) d0)
        (flat_locus_of_nonzero_digit_coordinate w (sm $ digit_orthogonal_of_graded_box O h hG (nz 0) $ nz 1) d0)
        (flat_locus_of_nonzero_digit_coordinate w (orth 0) d0),
      ((orth 0).filtrationEntropyProfile w).1 _ $ nz 0, cone_pairing_smul_right, cone_box_comm,
      pairing_left_box, ← cone_pairing_self (O.G' $ residueBasisVector 0)]
    erw [O.embedded_lift_self_pairing h hG 1 0, O.embedding_pairing_on_matched_closure h hG (U 0) (U 1)]
    simp [E, ρ, lifted_digit_pairing_eq_zero h hG (even_residue_pair_digit_relation zero_ne_one).unitIntervalMeasure]
  have le : Le q fun F ↦ ρ • kernelPartitionFiltration W F := by
    obtain ⟨τ, t0, t1, t2, fixed⟩ := hu.shift
    obtain ⟨-, secondTableWidth, i2⟩ := locally_uniform_pair_iff.1 $ base_pair_with_third_uniform (p := p) (j := j)
    have pl := IsFixedOverVariable.fixed_over_finite_digits_of_local (Z := commonRefinement (evenResiduePair p j 0 1) $ E 2) ((cf _).box _
        (((cf _).smul (recoverAtThreePoints p l') _ $ partitionFiltration_fixed_by_stabilizer secondTableWidth.1).mono $ determined_by_pair_right _ _) _ $ hu.fix.mono $ determined_by_pair_left _ _)
      base_pair_with_third_uniform.1
    have e := smul_restrictToDigitInterval τ pl $ thetaSeries η' l'
    rw [fixed, restrict_box_scaled_partition_of_indep secondTableWidth i2.symm hu.fix $ htheta ▸ le_add_self, htheta,
      add_tsub_cancel_right, cut hfix, sp, ← qy, smul_box_eq, smul_box_eq, smul_comm, smul_comm τ,
      smul_partitionFiltration τ secondTableWidth.1, eqv τ _ u0,
      L.eqv τ _ u1, t0, t1, t2, cone_box_comm, cone_box_comm $ _ • kernelPartitionFiltration W _] at e
    have rot := joint_uniform_rotate_triple (@base_pair_with_third_uniform p _ j)
    obtain ⟨-, hRotatedPairUniform, i1⟩ := locally_uniform_pair_iff.1 rot
    have u3 : IsLocallyUniform (commonRefinement (commonRefinement (E 1) fun ω ↦ E 0 ω + E 2 ω) $ E 2) :=
      rot.comp $ equal_fiber_sizes_of_equiv $
        ((Equiv.refl _).prodCongr (Equiv.prodCongrLeft Equiv.addRight)).trans (Equiv.prodAssoc _ _ _).symm
    have hSecondBaseInputUniform := u3.joint_uniform_fst.snd
    have c {a b : W.M.F} (ha : IsFixedOverVariable (evenResiduePair p j 0 2) a) (hb : IsFixedOverVariable (evenResiduePair p j 0 2) b) :=
      box_dist_assoc_of_indep i1 a1 b1 ha hb
    have f2 := ((cf _).smul ρ _ $ partitionFiltration_fixed_by_stabilizer secondTableWidth.1).mono $ determined_by_pair_right (E 0) _
    have f0 := (eqv.idempotent_fixes_image u0).mono $ determined_by_pair_left _ $ E 2
    have f1 := (eqv.idempotent_fixes_image hSecondBaseInputUniform).mono $ determined_by_of_comp (evenResiduePair p j 0 2) fun x ↦ x.1 + x.2
    have base : (q fun ω ↦ E 0 ω + E 2 ω) ⊞₂ ρ • kernelPartitionFiltration W (E 2) =
        q (E 0) ⊞₂ ρ • kernelPartitionFiltration W (E 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f1 _ f2) $ (cf _).box _ f0 _ f2).1, (c f1 f2).2,
        (c f0 f2).2,
        ← e, dist_eq_zero, cone_box_comm _ $ q _, cone_box_comm _ $ q _]
      exact (box_shift_eq_with_independent_padding Ls.eqv ((hG.up_filtration_properties h j.le_succ).2.2.1.smul $ ρ) u3 (reg.replication_bound _ hSecondBaseInputUniform)
        $ eqv.idempotent_fixes_image hSecondBaseInputUniform).symm
    intro X Y hE
    obtain ⟨g, rfl, rfl⟩ := hRotatedPairUniform.exists_rename_pair_of_same_law hE
    have := congrArg (g • ·) base
    simp [smul_box_eq] at this
    rwa [eqv g _ hSecondBaseInputUniform, eqv g _ u0, smul_comm, smul_partitionFiltration g secondTableWidth.1] at this
  refine ⟨⟨w, reg, le, pair, ?_, fun L hL ↦ ?_⟩, (cut hfix).trans (sp.trans $ cone_box_comm ..)⟩
  · have e : O.gradedTarget Φ = ρ • O.G' (residueBasisVector 1) ⊞₂ O.gradedTarget y := by
      rw [← O.T.embedding_preserves_nnreal_smul, sp]
      exact O.embedding_box_on_matched_closure h hG ((shear_matched_closure_is_closed_cone h hG 1).1.smul _ _ $ U 1)
        $ qy ▸ (eventually_matched_single_of_pairing h hG 1 0 eqv le pair).stepBoxUnion_mem_sublattice
    obtain ⟨opposite_pairs, pairwise_split⟩ := O.erased_limit_opposite_with_outside h hG 1 1
    have off {x : W.M.F} (hx : IsFixedOverVariable (E 0) x) : (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) 1).IsOffDivisor W x := by
      rw [transformedCoordinateBlock, map_one]
      exact standard_block_outside_iff.2 $ ((even_residue_coordinate_digit_relation 0).fixed_off_of_depends_on hx).complCoordPartition $ by simp [even_residue_coord_eq_iff]
    have par {x} hx := (compatible_of_opposite_pair_member (x := x) opposite_pairs hx).flat_locus_smul_directions ρ
    have C := opposite_compatible_set_is_cone opposite_pairs
    rw [base, smul_box_distrib, ← digit_orthogonal_box_assoc w (sm $ orth 0) (sm $ orth 1) $ nz 0, cone_box_comm _ $ O.gradedTarget y] at e
    rw [qy, ← SuccessorBasisFiltrations.reduce_residue_basis_vector (j := j), ← dist_eq_zero, ← FlatLocus.dist_box_le_sum_dist (smul_box_eq_zero_of_box_eq_zero opposite_pairs $ ρ)
      (par (pairwise_split _ $ off fy).1) $ par $ C.box _
        (C.smul _ _ (pairwise_split _ $ off up0).1) _
        (O.weighted_line_compatible_with_erase h hG w 1 1 (nz 0)).1, dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := IsLocallyUniform.conj u0 hL
    have adm := @successor_digit_weight_admissible p _ η l j ρ
    have p1 := weighted_digit_filtration_regular (D := D) (j := j + 1) (adm w)
    have az := adm (.const 0)
    have p2 := weighted_digit_filtration_regular (D := D) (j := j + 1) az
    rw [← eqv g _ u0, ← truncation_sum_equivariant _ g _ u0, degreeDefect, ← p1.eqv g _ u0, qy]
    simp only [IsReductionCompatible, commonRayDistance, ← smul_comm g, ← smul_box_eq, _root_.dist_smul]
    refine le_antisymm (le_trans (relative_dist_le_of_shifted_dist_le fun t ↦ ?_) approx.le) $ ray_dist_nonneg _ _ _
    have hp : 3 ≤ p := by linarith [h.seven_le_prime]
    have cv := (cf (E 0)).is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone (X := W.M.F) (E 0)).2
    let T := truncationSumFiltration W (j + 1)
    have fx {i} (hi : IsLocallyUniform (E i)) := (cf _).smul t _ (truncation_sum_nonnegative_fixed (W := W) hi).2
    have pr : ∀ {a b : W.M.F}, IsNonpositiveOnFixedPoints a → IsFixedOverVariable (E 1) a → IsNonpositiveOnFixedPoints (a ⊞₂ t • T (E 1)) →
        IsFixedOverVariable (E 0) b →
          projFixedOverVariable (E 0) ((a ⊞₂ b) ⊞₂ t • evenPairTruncationSum W j) = b ⊞₂ t • T (E 0) :=
      fun hAtomlessLaw fa na' fb ↦ by
        have secondFixedFiltrationWitness := (cf _).box _ fb _ (fx u0)
        rw [evenPairTruncationSum, cone_box_comm $ truncationSumFiltration W _ _, smul_box_distrib,
          (box_product_identities_of_indep ind.symm hAtomlessLaw ((truncation_sum_nonnegative_fixed u1).1.smul t) na' fa (fx u1) fb (fx u0)).2.2,
          proj_box_eq_proj_right_of_indep ind.symm (fun _ _ e ↦ e) na' ((cf _).box _ fa _ (fx u1)) secondFixedFiltrationWitness, projFixedOverVariable,
          proj_eq_self_of_mem_closed_convex cv secondFixedFiltrationWitness]
    rw [← pr a1 b1 (((((O.up_is_zero_weight_lift h hG).smul h hG $ ρ).tendsto_of_approximation _ u1).zmodBaseDigit u1 hp
        $ successor_digit_weight_admissible $ (const 0).smul _).1 t) fy,
      ← pr (p2.replication_bound _ u1) (p2.eqv.idempotent_fixes_image u1)
        (((relative_equiv_refl _ _).zmodBaseDigit u1 hp az).1 t) $ p1.eqv.idempotent_fixes_image u0, ← sp,
      cone_box_comm $ weightedDigitFiltration D _ _ $ E 1]
    exact ((lipschitzWith_proj_closed_convex cv).dist_le_mul _ _).trans_eq $ one_mul _
end
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} [W.IsDense]
private theorem exists_bump_lift_shared (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
    {η' l' : ℝ} (h' : FlatLocus p η' l')
    {S : Set ℝ} (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S) {x : PrimePowerFiltration W $ j + 1}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ ↦ l'.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η' l')
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E ↦ l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E ↦ windowUpperNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open ProjectiveLiftEstimates in by
  obtain ⟨a, b, ha, hb, hs, hc⟩ := exists_three_point_window_weights h'
  have hb : IsThreePointConvolutionSplit p η' l' a b := ⟨ha, hb, fun μ hμ ↦ (hs μ hμ).imp_right And.left, hc⟩
  obtain ⟨g, hg⟩ := exists_test_slope_basis h
  have hu := projectiveConvolution h hG hb hS hx hg
  obtain ⟨Φ, mc, gt, on, approx, cut⟩ := exists_limit_of_valuation_cauchy h hG h' hb hS hA hu
  obtain ⟨hq, eq⟩ := ConfigurationConvergence.lift h hG h' on mc gt approx cut hu
  refine ⟨_, hq, fun E₁ E₂ hE ↦ ?_⟩
  have h0 := ProjectiveLiftEstimates.even_basis_first_pair_uniform g
  obtain ⟨σ, rfl, rfl⟩ := h0.exists_rename_pair_of_same_law hE
  have hG' := (lifted_prime_power_family_equivariant h hG).eqv.smul
  rw [← rename_projective_filtration_pair hq.is_equivariant_replication_family.eqv (hG' _) h0, ← hq.lift_box_eq_projective_pair h hG h0 _ (is_unit_test_slope_matrix h) (6 : ZMod p)
    (by simp [testSlopeMatrix, liftResidueRepresentative, zero_digit_eq_cast_hom]), hg.bundle_step_integral_eq_zero.1, hg.bundle_step_integral_eq_zero.2,
    (orbit_extension_equivariant_of_uniform (even_residue_coordinate_digit_relation 0).unitIntervalMeasure (proj_fixed_left _ Φ)).2,
    show indexedStep x _ (renameDigits σ _) (renameDigits σ _) = fun v ↦ σ • indexedStep x _ _ _ v from
    funext fun v ↦ (rename_projective_filtration_pair hx.is_equivariant_replication_family.eqv (hG' _) h0 σ v).symm, ← smul_fiber_eq_fiber_smul,
    ← smul_restrictToDigitInterval _ $ hu.fix.fixed_over_finite_digits_of_local base_pair_with_third_uniform.joint_uniform_fst.1,
    eq]


end Shukta.DigitFiltrations.FiniteDigitModels
namespace Shukta.DigitFiltrations.ShiftedDigitProjections
open MetricCone CompleteCAT0Space

section ValuedFiltration

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Compatible comparison frames for every finite prefix yield a squared norm and ray distance bound for the two barycenter limits. -/
theorem limit_norm_sq_add_ray_dist_sq_le {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (localSubspaceOrderHom x) atTop $ 𝓝 x₀)
    (hy : Tendsto (localSubspaceOrderHom y) atTop $ 𝓝 y₀)
    (h : ∀ N, ∃ prefixComparisonRay disjointShiftFiltration, ValuedFiltration.IsOppositeFiltration prefixComparisonRay disjointShiftFiltration ∧ (∀ i ≤ N, ValuedFiltration.IsSplitAlongFiltration prefixComparisonRay disjointShiftFiltration (y i) ∧ IsReductionCompatible prefixComparisonRay (x i) (y i)) ∧
      commonRayDistance Ξ x₀ y₀ ≤ commonRayDistance prefixComparisonRay x₀ y₀) : radialNorm x₀ ^ 2 + commonRayDistance Ξ x₀ y₀ ^ 2 ≤ radialNorm y₀ ^ 2 := by
  have key N : radialNorm (localSubspaceOrderHom x N) ^ 2 +
      max (commonRayDistance Ξ x₀ y₀ - dist x₀ (localSubspaceOrderHom x N) - dist (localSubspaceOrderHom y N) y₀) 0 ^ 2 ≤ radialNorm (localSubspaceOrderHom y N) ^ 2 := by
    obtain ⟨R, _, ho, hk, hle⟩ := h N
    have b := barycenter_norm_sq_add_ray_dist_sq_le ho (fun i ↦ (hk _ $ min_le_right i N).1)
      (fun i ↦ (hk _ $ min_le_right i N).2) N
    have e (z : ℕ → M.F) : localSubspaceOrderHom (fun i ↦ z $ min i N) N = localSubspaceOrderHom z N :=
      FiniteDigitModels.filtration_average_congr_prefix fun i hi ↦ by simp_all
    simp only [e] at b
    refine le_trans (add_le_add le_rfl $ pow_le_pow_left₀ (le_max_right ..) (max_le ?_ $ ray_dist_nonneg ..) _) b
    set X := localSubspaceOrderHom x N
    set Y := localSubspaceOrderHom y N
    linarith [ray_dist_triangle R x₀ X y₀, ray_dist_triangle R X Y y₀,
      ray_dist_le_dist R x₀ X, ray_dist_le_dist R Y y₀]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    $ (((tendsto_const_nhds.sub $ tendsto_const_nhds.dist hx).sub $ hy.dist tendsto_const_nhds).max
      tendsto_const_nhds).pow 2)
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left $ ray_dist_nonneg Ξ x₀ y₀] at this

end ValuedFiltration

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem indep_of_joint_local_uniform {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) : Indep E E' :=
  h.indep_generated_of_disjoint_supports
end Vars

section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

end
section
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i))
  (hγ' : ∀ i, IsDigitWeight p (γ' i)) {E E' : DigitSampleSpace → Fin n → ZMod p}

include hγ

include hγ'

/-- Projecting the convolution of two weighted tuples along an independent additive shift gives the filtration of their pointwise minimum. -/
theorem proj_shifted_digit_tuple_eq_inf {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, γ i μ ≤ ϱ) (hE : IsLocallyUniform $ commonRefinement E E') :
    projFixedOverVariable E (digitTupleWeightedFiltration D γ E' ⊞₂ digitTupleWeightedFiltration D γ' fun ω ↦ E ω + E' ω) = digitTupleWeightedFiltration D (γ' ⊓ γ) E := by
  let δ := γ' ⊓ γ
  let α := ϱ⁻¹ • (γ - δ)
  have hx0 (i) : IsDigitWeight p (δ i) := (hγ' i).min (hγ i).1
  have hb0 (i) : IsDigitWeight p ((γ' - δ) i) := (hγ' i).subtractProfiles (hx0 i).1
  have hr (i) : IsDigitWeight p ((γ - δ) i) := (hγ i).subtractProfiles (hx0 i).1
  have ha0 (i) : IsDigitWeight p (α i) := (hr i).smul ϱ⁻¹
  have hc0 (i) : IsDigitWeight p ((1 - α) i) := (IsDigitWeight.const 1).subtractProfiles (ha0 i).1
  have hle : α ≤ 1 := fun i μ ↦
    (mul_le_mul_of_nonneg_left (tsub_le_self.trans $ hShiftNonneg i μ) (bot_le : (0 : ℝ≥0) ≤ ϱ⁻¹)).trans_eq $ inv_mul_cancel₀ h0
  have z (i μ) : (γ' - δ) i μ * α i μ = 0 := by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [δ, α, h]
  have uni {e : DigitSampleSpace → Fin n → ZMod p} (h : IsLocallyUniform e) :=
    h.comp $ equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm
  have compl (e : DigitSampleSpace → Fin n → ZMod p) (he : IsLocallyUniform e) :
      digitTupleWeightedFiltration D α e ⊞₂ digitTupleWeightedFiltration D (1 - α) e = kernelPartitionFiltration W e := by
    rw [digitTupleWeightedFiltration, digitTupleWeightedFiltration, ← (weighted_digits_add_smul_pairing ha0 hc0 0 $ uni he).1,
      add_tsub_cancel_of_le hle]
    refine (weighted_digits_one_eq_full (D := D) $ uni he).trans ?_
    exact partitionFiltration_eq_of_mutual_factor (DigitCombination.determined_by_of_comp _ _) fun _ _ e ↦
      (restrictZModDigitCoordinates p n).symm.injective e
  have add {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p (f i)) (e : DigitSampleSpace → Fin n → ZMod p) (he : IsLocallyUniform e) :=
    let ⟨C, flat, m, _⟩ := D.flat $ DigitCombination.uniform_full_digit_tuple $ uni he
    have mem {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, IsDigitWeight p (g i)) : digitTupleWeightedFiltration D g e ∈ C :=
      flat.finset_box_fold_mem_cone fun i hi ↦ m _ ⟨i, Finset.mem_range.1 hi⟩ $ hg i
    flat.add _ (mem ha0) _ (mem hc0) _ $ mem hf
  rw [show digitTupleWeightedFiltration D γ E' = digitTupleWeightedFiltration D δ E' ⊞₂ ϱ • digitTupleWeightedFiltration D α E' by
    unfold digitTupleWeightedFiltration
    rw [← (weighted_digits_add_smul_pairing ha0 ha0 ϱ $ uni hE.snd).2.1, smul_inv_smul₀ h0 _,
      ← (weighted_digits_add_smul_pairing hx0 hr 0 $ uni hE.snd).1, add_tsub_cancel_of_le inf_le_right]]
  let Γ := Fin n → ZMod p
  let F := digitTupleWeightedFiltration (n := n) D
  let a := F α
  let b := F (γ' - δ)
  let c := F (1 - α)
  let x := F δ
  let y := F γ'
  have reg {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, IsDigitWeight p $ g i) := digit_tuple_filtration_regular (n := n) D hg
  have ha := reg ha0
  have hb := reg hb0
  have hc : IsEquivariantReplicationFamily c := reg hc0
  have hx := reg hx0
  have hy := reg hγ'
  have wt {f g} (hf : ∀ i, IsDigitWeight p (f i)) (hg : ∀ i, IsDigitWeight p (g i)) (h : f ≤ g) :
      Le (F f) (F g) := by
    intro A B u
    have e := equal_fiber_sizes_of_equiv (restrictZModDigitCoordinates p n).symm
    dsimp only [F, digitTupleWeightedFiltration]
    convert FiniteDigitModels.weighted_digits_box_carryless_shear D hf hg (fun i μ _ ↦ h i μ)
      (DigitCombination.joint_uniform_comp_uniform_maps u e e) one_ne_zero 1 using 3
    funext ω
    simp [FiniteDigitModels.carrylessLinearPairCombination]
  have flat := wt hc0 hc0 le_rfl
  have xx := wt hx0 hx0 le_rfl
  have le : Le x y := wt hx0 hγ' inf_le_left
  have h := hE
  obtain ⟨u, v, i⟩ := locally_uniform_pair_iff.1 h
  have ht : IsLocallyUniform (commonRefinement E fun ω ↦ E ω + E' ω) := (h.swap.shearTransform Equiv.addLeft).swap
  obtain ⟨-, w, k⟩ := locally_uniform_pair_iff.1 ht
  have j := indep_of_joint_local_uniform $ DigitCombination.joint_uniform_add_keep_second h
  set T := fun ω ↦ E ω + E' ω with hT
  obtain ⟨B, hB⟩ := h.exists_block_of_uniform
  have fc := hc.eqv.idempotent_fixes_image v
  have fa := ha.eqv.idempotent_fixes_image v
  have fp := partitionFiltration_fixed_by_stabilizer (W := W) u.1
  have np := partitionFiltration_replication_bound (W := W) u.1
  have onB {z : W.M.F} {Z : DigitSampleSpace → Γ} (hz : IsFixedOverVariable Z z)
      (d : IsDeterminedBy Z (commonRefinement E E')) := (hz.mono d).on hB.ge
  have l := DigitCombination.determined_by_pair_left E E'
  have s := DigitCombination.determined_by_pair_right E E'
  have zero {F : (DigitSampleSpace → Γ) → W.M.F} {U V : DigitSampleSpace → Γ} {z} (f : IsEquivariantReplicationFamily F)
      (e : IsLocallyUniform U) (d : Indep U V) (hz : IsFixedOverVariable V z) :=
    (cone_pairing_comm _ _).trans $ pairing_eq_zero_of_indep d (f.replication_bound _ e)
      (f.eqv.idempotent_fixes_image e) hz
  set P := kernelPartitionFiltration W E ⊞₂ c E' with hP
  have top : a E' ⊞₂ P = DigitBlock.top W B := by
    rw [hB.top, (partition_joint_eq_box_of_indep i).1, ← compl E' v, hP,
      cone_box_comm, ← (box_dist_assoc_of_indep i np fp fc fa).2, cone_box_comm $ c E']
  obtain ⟨op, -, -, test⟩ := complementPair ⟨ha.replication_bound _ v, onB fa s⟩
    ⟨(invariant_part_box_of_indep i np fp fc).2 $ hc.replication_bound _ v,
      (block_fixed_set_is_closed_cone B).1.box _ (onB fp l) _ $ onB fc s⟩ top
  have fx := hx.eqv.idempotent_fixes_image u
  have fx' := hx.eqv.idempotent_fixes_image v
  have fy := hy.eqv.idempotent_fixes_image w
  have fb := hb.eqv.idempotent_fixes_image w
  have par z (hz : IsFixedOverVariable E z) := op.is_split_along_iff_flat_locus.1 $ (test z $ onB hz l).2 $ by
    rw [hB.top, (pairing_joint_full_of_indep i hz).1, zero ha v i.symm hz, zero_add]
    simpa only [add_zero, zero hc v i.symm hz] using pairing_sum_le_pairing_box z (kernelPartitionFiltration W E) (c E')
  have q := op.is_split_along_iff_flat_locus.1 $ (test _ $ onB fx' s).2 $ by
    rw [hB.top, (partition_joint_eq_box_of_indep i).1, cone_box_comm, ← (partition_joint_eq_box_of_indep i.symm).1,
      (pairing_joint_full_of_indep i.symm fx').1]
    have a := pairing_sum_le_pairing_box (x E') (kernelPartitionFiltration W E) (c E')
    rw [(pairing_joint_full_of_indep i.symm fx').2, zero_add] at a
    rw [← compl _ v]
    exact (add hx0 E' v).le.trans $ add_le_add le_rfl a
  have dis : conePairing (b T) (kernelPartitionFiltration W T) ≤ conePairing (b T) (c T) := by
    rw [← compl _ w]
    refine (add hb0 T w).le.trans ?_
    have hz := (weighted_digits_add_smul_pairing (D := D) hb0 ha0 0 $ uni w).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, integral_zero, Finset.sum_const_zero] at hz
    exact (add_le_add hz.le le_rfl).trans_eq $ zero_add _
  have bT := op.is_split_along_iff_flat_locus.1 $ (test _ $ onB fb fun _ _ ↦ congrArg fun z : Γ × Γ ↦ z.1 + z.2).2 $ by
    have split : P = a E ⊞₂ (c T ⊞₂ c E') := by
      rw [flat E E' h, hP, ← compl E u, cone_box_comm $ a E,
        cone_box_comm $ c E ⊞₂ a E, cone_box_comm $ a E, cone_box_comm (c E) $ c E',
        (box_dist_assoc_of_indep i.symm (hc.replication_bound _ v) fc
          (hc.eqv.idempotent_fixes_image u) $ ha.eqv.idempotent_fixes_image u).2]
    rw [hB.top, partitionFiltration_eq_of_mutual_factor (Z' := commonRefinement T E')
      (fun _ _ e ↦ by aesop) fun _ _ e ↦ by simp_all, (pairing_joint_full_of_indep j fb).1, ← hP, split]
    linarith [zero ha v j.symm fb, zero hc v j.symm fb, zero ha u k fb, dis,
      pairing_sum_le_pairing_box (b T) (a E) $ c T ⊞₂ c E', pairing_sum_le_pairing_box (b T) (c T) $ c E']
  have row : MetricCone.FlatLocus (a E') (P ⊞₂ B.negateInput W) (x E' ⊞₂ y T) := by
    have sum : y T = x T ⊞₂ b T := by
      dsimp only [x, y, b, F, digitTupleWeightedFiltration]
      rw [← (weighted_digits_add_smul_pairing hx0 hb0 0 $ uni w).1, add_tsub_cancel_of_le inf_le_left]
    rw [sum, (box_dist_assoc_of_indep j.symm (hx.replication_bound _ v) fx'
      (hx.eqv.idempotent_fixes_image w) fb).2, cone_box_comm $ x E', xx E E' h]
    exact ((par _ fx).box op q).box op bT
  have sh : x E' ⊞₂ y T = x E ⊞₂ y T := by
    have neg : x (fun ω ↦ -E ω) = x E := by
      refine finset_box_fold_congr_on fun i hi ↦ ?_
      simp at hi
      simpa [Function.comp_def, digit_of_inverse_digit_equiv _ hi] using
        D.toActionUnit (hx0 i) ((uni u).comp $ equal_fiber_sizes_base_digit hi) (neg_ne_zero.2 one_ne_zero)
    simpa only [hT, neg_add_cancel_left, neg] using
      le (fun ω ↦ -E ω) T $ ht.comp $ equal_fiber_sizes_of_equiv $ (Equiv.neg Γ).prodCongr $ Equiv.refl Γ
  have K := fixed_over_variable_is_closed_cone (X := W.M.F) E
  have ar := (fixed_over_variable_is_closed_cone E').1.smul ϱ _ fa
  rw [projFixedOverVariable, proj_eq_of_pairing_eq_on_cone K.1 K.2 (z' := x E) fun z hz ↦ ?_]
  · exact proj_eq_self_of_mem_closed_convex (K.1.is_nonempty_closed_geodesic_convex K.2) fx
  rw [cone_box_comm, (box_dist_assoc_of_indep j (hy.replication_bound _ w) fy fx' ar).2,
    cone_box_comm _ $ x E', cone_pairing_comm, (row.flat_locus_smul_directions ϱ).pairing_sum_le_pairing_box
      (smul_box_eq_zero_of_box_eq_zero op ϱ) $ (par z hz).flat_locus_smul_directions ϱ, sh,
    cone_pairing_comm z, cone_pairing_comm z, pairing_eq_zero_of_indep i.symm ((ha.replication_bound _ v).smul ϱ) ar hz,
    add_zero, cone_box_comm, DigitCombination.pairing_box_right_of_indep k.symm (hy.replication_bound _ w) fy fx hz]

end
open FiniteDigitModels (restrictZModDigitCoordinates digit_of_inverse_digit_equiv digitTupleWeightedFiltration digit_tuple_filtration_regular)

section Seq

variable {Γ : Type} [Fintype Γ]

/-- Requires the tuple indexed by any finite family of distinct positions to be locally uniform. -/
def IsJointlyUniformDigitSequence (E : ℕ → DigitSampleSpace → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), IsLocallyUniform fun ω α ↦ E (i α) ω

variable {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E)

include hE

-- @[keep_shukta_api]
theorem IsJointlyUniformDigitSequence.commonRefinement {a b : ℕ} (h : a ≠ b) : IsLocallyUniform (commonRefinement (E a) $ E b) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv (hE (Fin 2) ⟨![a, b], by simp_all⟩) (piFinTwoEquiv fun _ ↦ _)

end Seq

section ShiftedProjectionEstimates

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
/-- Barycenters of an equivariant pair filtration over independent copies converge to the projection fixed over the first input. -/
theorem IsJointlyUniformDigitSequence.tendsto_pair_barycenter_to_projection {E : ℕ → DigitSampleSpace → Γ} (hE : IsJointlyUniformDigitSequence E) {z : (DigitSampleSpace → Γ) → (DigitSampleSpace → Γ) → W.M.F}
    (hz : ∀ (g : DigitRenamingGroup) L L', IsLocallyUniform (DigitFiltrations.commonRefinement L L') → g • z L L' = z (renameDigits g L) (renameDigits g L')) :
    Tendsto (localSubspaceOrderHom fun i ↦ z (E 0) $ E $ i + 1) atTop (𝓝 $ projFixedOverVariable (E 0) $ z (E 0) $ E 1) := open Prod in by
  choose g h using fun i : ℕ ↦ (hE.commonRefinement zero_ne_one).exists_rename_pair_of_same_law
    (hE.commonRefinement i.succ_ne_zero.symm)
  have hg : IsIndependentRenamedCopySequence (E 0) (fun i ↦ E (i + 1)) g :=
    ⟨fun i ↦ (h i).1, fun i ↦ (h i).2, fun i ↦
      indep_of_disjoint_uniform_coordinates (hE (Fin (i + 2)) Fin.valEmbedding) (· = Fin.last (i + 1))
        (fun _ _ e ↦ e _ rfl) fun _ _ e ↦ Prod.ext (e 0 (by simp)) (funext fun l ↦ e l.succ.castSucc (by simp))⟩
  have h01 := hE.commonRefinement zero_ne_one
  refine ((renamed_copy_averages_converge hg (u := z (E 0) $ E 1) fun g' hg' ↦ ?_).2).congr fun N ↦ FiniteDigitModels.filtration_average_congr_prefix fun i _ ↦ ?_
  · rw [hz g' _ _ h01, show renameDigits g' (E 0) = E 0 from congrArg (fst ∘ ·) hg',
      show renameDigits g' (E 1) = E 1 from congrArg (snd ∘ ·) hg']
  rw [hz (g i) _ _ h01, hg.keep i]
  exact congrArg (z _) $ hg.move i

/-- Convolves the filtration at the second input with the scaled partition filtration of the sum of the inputs. -/
def shiftedPartitionBox (c : ℝ≥0) (y : (DigitSampleSpace → Γ) → W.M.F) (L L' : DigitSampleSpace → Γ) : W.M.F :=
  y L' ⊞₂ c • kernelPartitionFiltration W fun ω ↦ L ω + L' ω

theorem rename_shifted_partition_box {y : (DigitSampleSpace → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : DigitRenamingGroup) (L L' : DigitSampleSpace → Γ)
    (h : IsLocallyUniform $ commonRefinement L L') :
    g • shiftedPartitionBox c y L L' = shiftedPartitionBox c y (renameDigits g L) (renameDigits g L') := by
  unfold shiftedPartitionBox
  rw [smul_box_eq, hy g L' h.snd, smul_comm,
    smul_partitionFiltration g (DigitCombination.joint_uniform_add_keep_second h).joint_uniform_fst.1]
  rfl

end ShiftedProjectionEstimates

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

/-- Convolves the weighted second digit tuple with a constant weight filtration of the digitwise sum. -/
def shiftedDigitBox (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : DigitSampleSpace → ZMod (p ^ n)) : W.M.F :=
  digitTupleWeightedFiltration D β (restrictZModDigitCoordinates p n ∘ L') ⊞₂ digitTupleWeightedFiltration D (fun _ _ ↦ c) fun ω ↦ restrictZModDigitCoordinates p n (L ω) + restrictZModDigitCoordinates p n (L' ω)

variable [W.IsDense] (D : SingleDigitFiltrationSystem W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i))

include hβ

open Finset in
theorem isSplitSurjective_fromRows_left (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hShiftNonneg : ∀ i μ, β i μ ≤ ϱ) {x : PrimePowerFiltration W (n + 1)}
    (hx : Eqv x)
    (tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (n + 1) L) (x L) (weightedDigitFiltration D (n + 1) β L))
    {E : ℕ → DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsJointlyUniformDigitSequence E) :
    radialNorm (shiftedProjection W c x (E 0)) ^ 2 +
      commonRayDistance (truncationSumFiltration W (n + 1) (E 0)) (shiftedProjection W c x (E 0))
          (weightedDigitFiltration D (n + 1) ((fun _ _ ↦ c) ⊓ β) (E 0)) ^ 2 ≤
        radialNorm (weightedDigitFiltration D (n + 1) ((fun _ _ ↦ c) ⊓ β) (E 0)) ^ 2 := by
  have rename (g : DigitRenamingGroup) (L L' : DigitSampleSpace → ZMod (p ^ (n + 1))) (h : IsLocallyUniform $ commonRefinement L L') :
      g • shiftedDigitBox D c β L L' = shiftedDigitBox D c β (renameDigits g L) (renameDigits g L') := by
    have u := DigitCombination.joint_uniform_comp_uniform_maps h
      (equal_fiber_sizes_of_equiv $ restrictZModDigitCoordinates p (n + 1)) $ equal_fiber_sizes_of_equiv $ restrictZModDigitCoordinates p (n + 1)
    unfold shiftedDigitBox
    rw [smul_box_eq]
    exact congrArg₂ _ ((digit_tuple_filtration_regular D hβ).eqv g _ u.snd)
      $ (digit_tuple_filtration_regular D fun _ ↦ .const c).eqv g _ (u.joint_uniform_add_fiberwise id).joint_uniform_fst
  have folds (L L' : DigitSampleSpace → ZMod (p ^ (n + 1))) : shiftedDigitBox D c β L L' =
      finsetBoxFold (range (n + 1)) (fun i ↦ D.specialFiberSingleDigitFiltration (β i) $ zmodBaseDigit p i ∘ L') ⊞₂
        finsetBoxFold (range (n + 1)) fun i ↦
          D.specialFiberSingleDigitFiltration (fun _ ↦ c) fun ω ↦ zmodBaseDigit p i (L ω) + zmodBaseDigit p i (L' ω) := by
    unfold shiftedDigitBox digitTupleWeightedFiltration
    simp [Function.comp_def]
    congr 1
    refine finset_box_fold_congr_on fun i hi ↦ congrArg _ (funext fun ω ↦ ?_)
    simp [digit_of_inverse_digit_equiv _ $ mem_range.1 hi]
    rfl
  have h := hE.commonRefinement zero_ne_one
  have u0 := h.joint_uniform_fst
  have hy' := hE.tendsto_pair_barycenter_to_projection $ rename
  let e := restrictZModDigitCoordinates p (n + 1)
  have u := equal_fiber_sizes_of_equiv e
  have cap := proj_shifted_digit_tuple_eq_inf D hβ (fun _ ↦ .const c) h0 hShiftNonneg $
    DigitCombination.joint_uniform_comp_uniform_maps h u u
  rw [← proj_over_eq_of_mutual_determination (Z := E 0) (Z' := e ∘ E 0)
    (fun _ _ t ↦ e.injective t) $ DigitCombination.determined_by_of_comp _ _] at cap
  change projFixedOverVariable (E 0) (shiftedDigitBox D c β (E 0) (E 1)) = _ at cap
  rw [cap] at hy'
  simp only [digitTupleWeightedFiltration, e, Function.comp_def, Equiv.symm_apply_apply] at hy'
  have lim := hE.tendsto_pair_barycenter_to_projection (rename_shifted_partition_box hx c)
  erw [← shiftedProjection_eq_of_joint_uniform hx c h] at lim
  refine limit_norm_sq_add_ray_dist_sq_le lim hy' fun N ↦ ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨B, hB⟩ := hU.exists_block_of_uniform
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, pairwise_split⟩ :=
    frame_truncation_has_opposite (W := W) hU hB
  refine ⟨_, oppositeFiltration, opposite_pairs, fun i hi ↦ ?_, ?_⟩
  · have u := hE.commonRefinement i.succ_ne_zero.symm
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by simp⟩
    have fx {z : _ → _ → W.M.F}
        (hz : ∀ g : DigitRenamingGroup, g • z (E 0) (E $ i + 1) = z (renameDigits g $ E 0) (renameDigits g $ E $ i + 1)) :
          IsFixedOverVariable (fun ω β ↦ E (emb β) ω) (z (E 0) $ E $ i + 1) := fun g hg ↦ by
      exact (hz g).trans (congrArg₂ z
        (funext fun ω ↦ congrFun (congrFun hg ω) 0) (funext fun ω ↦ congrFun (congrFun hg ω) 1))
    rw [frame_relative_equiv_iff_subframe hU emb
      (fx fun g ↦ rename_shifted_partition_box hx c g _ _ u) $ fx fun g ↦ rename g _ _ u]
    set L := E 0
    set R := E (i+1)
    constructor
    · have C := (is_fiber_cone_of_opposite_pair W.mass opposite_pairs).cone
      rw [folds]
      refine C.box _ (C.finsetBoxFold fun j hj ↦ ?_) _ (C.finsetBoxFold fun j hj ↦ ?_) <;>
        simp only [mem_range] at hj <;> apply pairwise_split j hj
      · exact ((D.eqv _ $ hβ j).idempotent_fixes_image
          (FiniteDigitModels.uniform_digit_of_lt_length u hj).snd).mono fun _ _ t ↦ congrFun t ⟨i+1, by omega⟩
      · exact ((D.eqv _ $ .const c).idempotent_fixes_image ((FiniteDigitModels.uniform_digit_of_lt_length u hj).joint_uniform_add_fiberwise id).joint_uniform_fst).mono
          fun _ _ t ↦ congrArg₂ (· + ·) (congrFun t 0) (congrFun t ⟨i+1, by omega⟩)
    have U := (DigitCombination.joint_uniform_add_keep_second u).joint_uniform_fst
    let g : Matrix (Fin 2) (Fin 2) (ZMod $ p ^ (n + 1)) := !![0, 1; 1, 1]
    have l0 : windowLogLinearForm (g 0) ![L, R] = R := by ext; simp [windowLogLinearForm, g]
    have l1 : windowLogLinearForm (g 1) ![L, R] = fun ω ↦ L ω + R ω := by ext; simp [windowLogLinearForm, g]
    have ch := substitutionPullback (D := D) u.uniform_fin_two_tuple_of_pair g (by simp [g, Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ ↦ c]
      (Fin.forall_fin_two.2 ⟨hβ, fun _ ↦ .const c⟩)
      ![x R, c • kernelPartitionFiltration W fun ω ↦ L ω + R ω]
      (Fin.forall_fin_two.2 ⟨by rw [l0]; exact hx.idempotent_fixes_image u.snd,
        by rw [l1]; exact (fixed_over_variable_is_closed_cone _).1.smul c _ $ partitionFiltration_fixed_by_stabilizer U.1⟩)
      (Fin.forall_fin_two.2 ⟨by rw [l0]; exact tendsto_of_approximation R u.snd,
        by rw [l1]; simp [FiniteDigitModels.weighted_digits_const_eq_smul_full D c U, IsReductionCompatible, commonRayDistance]⟩) hp
    simp [FiniteDigitModels.finset_box_fold_split_two] at ch
    rw [shiftedPartitionBox, folds]
    convert ch using 2
    · funext β; fin_cases β <;> rfl
    all_goals
      congr 1
      funext j
      congr 1
      funext ω
      simp [linearCombinationAtDigit, windowLogLinearForm, g, Fin.sum_univ_two, zero_digit_eq_cast_hom]
  · let a : Fin (N+2) := 0
    have T α := truncation_sum_nonnegative_fixed (W := W) $ (locally_uniform_pi_iff.1 hU).1 α
    obtain ⟨_, flat, mem, nb⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hU).2 T
    rw [frameTruncationSum, ← insert_erase $ mem_univ a,
      finset_box_fold_insert_of_mem_cone flat (notMem_erase a _) fun α _ ↦ mem α, cone_box_comm]
    refine (relative_dist_box_indep (Y' := E 0) (Y := fun ω (β : {b // b ≠ a}) ↦ E β.val ω)
      (indep_of_disjoint_uniform_coordinates hU (· ≠ a)
        (fun _ _ t ↦ funext fun b ↦ t b b.2) fun _ _ t ↦ t a $ not_not.2 rfl)
      (nb _ $ flat.finset_box_fold_mem_cone fun α _ ↦ mem α)
      ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun β hβ ↦ (T β).2.mono fun _ _ t ↦ congrFun t ⟨β, ne_of_mem_erase hβ⟩)
      (T a).2 ((shiftedProjection_equivariant hx c).idempotent_fixes_image u0)
      $ (weighted_digit_filtration_regular fun i ↦ (IsDigitWeight.const c).min (hβ i).1).eqv.idempotent_fixes_image u0).ge

end
open SuccessorBasisFiltrations LiftBasisCoordinates
variable {p : ℕ} [Fact p.Prime]

section DigitFiltrationModel
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
  (hγ' : IsDigitWeight p γ') {d d' : DigitVector p} {φ φ' : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hφ' : IsFiniteNonzeroCovector p φ')
include hγ hγ' hφ hφ'
/-- The squared integral of a common lower weight bounds the pairing against the convolution on the second vector and the vector sum. -/
theorem digit_inf_norm_sq_le_shear_pairing (hd2 : IsDigitWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ conePairing (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.subtractProfiles hd2.1
  have hb := hγ'.subtractProfiles hd2.1
  have hd : d ≠ 0 := by aesop
  have pair {v} (hv : φ' v ≠ 0) : LinearIndependent (ZMod p) ![d, v] :=
    LinearIndependent.pair_iff.2 fun s t e ↦ by
      have := congrArg φ' e
      simp at this
      simp_all
  have li := pair (v := d') (by simp [h₄])
  have hDigitAndSumIndependent := pair (v := d + d') (by simp [h₃, h₄])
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
theorem signed_basis_two_nonnegative_terms (g : PrimePowerFinitaryAut p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} :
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
    rw [cone_box_comm $ (c + δ) • w, ← box_ray_shift_add, cone_box_comm $ c • v]
  simp_all
section
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
include h hG
include hx hm
omit hx hm in
theorem graded_residue_basis_norm_sq (m : ℕ) : radialNorm (O.G' $ residueBasisVector m) ^ 2 = j * windowLogWidth η := by
  rw [← cone_pairing_self]
  exact O.embedded_lift_self_pairing h hG 1 m
open SuccessorFiltrationRealization in
/-- A shifted basis pair lies in the matched closure, with a lower bound on its graded pairing. -/
theorem eventually_le_rank_bound (le : c ≤ ϱ) :
    let z := shiftedPartitionBox c x (evalEvenResidueVector $ residueBasisVector 0) (evalEvenResidueVector $ residueBasisVector m)
    z ∈ shearMatchedClosure G 1 ∧
    c * c * (j * windowLogWidth η) + ∫ μ, (((fun _ ↦ c) ⊓ β) μ * ((fun _ ↦ c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      conePairing (O.gradedTarget z)
        (c • O.G' (residueBasisVector 0) ⊞₂ O.Z.F ((fun _ ↦ c) ⊓ β) (Finsupp.single 0 1)) := open Finsupp FiniteDigitModels in by
  let g := shearTransform p j (a := 0) (b := m) (c := m + 1) (d := m) (by omega)
  have g0 : basisImage g 0 = residueBasisVector 0 + residueBasisVector m := by
    simp [g, basisImage, shearTransform]
  have gm : basisImage g m = residueBasisVector m := by
    simp (disch := omega) [g, basisImage, shearTransform]
  have span : CoordinateSubspace g {m, 0} = CoordinateSubspace 1 {m, 0} := by
    apply eq_of_forall_ge_iff
    intro P
    rw [Finset.pair_comm]
    simp [CoordinateSubspace, Submodule.span_le, Set.insert_subset_iff, g0, gm, identity_basis_image]
    exact fun h ↦ P.add_mem_iff_left h
  have sm := hx.lift_eventually_shear_matched h hG g m
  rw [gm] at sm
  have full : IsEventuallyShearMatched G g (single 0 (c : ℝ)) (c • kernelPartitionFiltration W (evalEvenResidueVector $ basisImage g 0)) :=
    ((full_coord_eventually_shear_matched h hG g 0).smul h hG c).congr h hG $ congrArg _ $ by simp
  have ev : evalEvenResidueVector (basisImage g 0) =
      fun ω ↦ evenResidueInput p j 0 ω + evenResidueInput p j m ω := by
    rw [g0]; exact hom_eval_add evenIndexEmbedding _ _
  dsimp only [shiftedPartitionBox]
  unfold evenResidueInput at ev
  rw [← ev]
  constructor
  · refine subset_closure ⟨single m (ϱ : ℝ) + single 0 (c : ℝ), (sm.box h hG full).congr h hG ?_⟩
    have hb i : (single m (c : ℝ) + single 0 (c : ℝ) : ℕ →₀ ℝ) i =
        if i ∈ ({m, 0} : Finset ℕ) then (c : ℝ) else 0 := by
      by_cases i = 0 <;> by_cases i = m <;> simp_all
    have key := constant_weight_models_eq_of_span_eq h hG g 1 {m, 0} {m, 0} span c _ _ hb hb
    simp only [signed_basis_two_nonnegative_terms _ hm, gm, identity_basis_image] at key ⊢
    exact box_eq_of_common_smul_increase le key
  have u := (even_basis_sequence_joint_uniform (p := p) (j := j)).commonRefinement hm.symm
  have hp := DigitCombination.joint_uniform_add_keep_second u
  have hs : IsLocallyUniform (commonRefinement (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j))
      (evalEvenResidueVector $ basisImage g 0)) := by
    rw [ev]
    exact (u.swap.shearTransform Equiv.addLeft).swap
  rw [← ev] at hp
  have b0 : reduceFinsuppModPrime (basisImage g 0) = single 0 1 + single m 1 := by
    simp [g0, reduce_residue_vector_add, reduce_residue_basis_vector]
  have u0 := hp.joint_uniform_fst
  have n0 := reduced_basis_image_ne_zero g 0
  have fix := (fixed_over_variable_is_closed_cone (X := W.M.F) $ evalEvenResidueVector $ basisImage g 0).1
  have lift := (O.successor_is_unit_weight_lift h hG).smul h hG c
  have pre : IsEventuallyShearMatched G g (single 0 (c : ℝ)) (c • prependDigitFiltration G (evalEvenResidueVector $ basisImage g 0)) :=
    (((O.successor_is_unit_weight_lift h hG).lift_eventually_shear_matched h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have tail := fix.smul c _ $ (hG.tail_complement_filtration_regular h).eqv.idempotent_fixes_image u0
  have r := hx.is_equivariant_replication_family
  have A := (box_dist_assoc_of_indep hp.indep_generated_of_disjoint_supports.symm (r.replication_bound _ hp.snd)
    (r.eqv.idempotent_fixes_image hp.snd)
    (fix.smul c _ $ (hG.successor_filtration_regular h).eqv.idempotent_fixes_image u0)
    tail).2.symm
  rw [← smul_box_distrib, hG.prepend_box_tail_complement_eq_full h u0] at A
  have pair := graded_target_basis_pair_sum O h hG
  have hV := (pair g hm).trans $ (congrArg O.gradedTarget $
    lifted_basis_sum_eq_of_span_eq h hG g 1 {m, 0} {m, 0} span).trans (pair 1 hm).symm
  rw [gm, identity_basis_image, identity_basis_image] at hV
  have expansion := (O.embedding_box_on_matched_closure h hG sm.stepBoxUnion_mem_sublattice pre.stepBoxUnion_mem_sublattice).trans $ by
    rw [hx.embed_lift_eval_eq_up_box_line h hG $ reduced_standard_basis_ne_zero m, reduce_residue_basis_vector,
      lift.embed_lift_eval_eq_up_box_line h hG n0, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ ↦ c from funext fun _ ↦ by simp, b0]
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone

  have emb := (congrArg O.gradedTarget A.symm).trans $ (O.T.embedding_isometric_and_box_of_add $ by
    filter_upwards [sm.box h hG full, sm.box h hG pre, eventually_base_pairing_tail_zero h hG g 0] with n e1 e2 e3
    rw [A, e1.2, ← e2.2, cone_pairing_smul_right, e3, mul_zero, add_zero]).2
  have km := cone.smul ϱ _ $ O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero m
  have ind := basis_coordinates_independent g hm.symm
  rw [b0, gm, reduce_residue_basis_vector] at ind
  have ex := box_exchange_of_separating_coordinate (.const c) hx.filtrationEntropyProfile
    (cone.smul c _ $ O.lifted_vector_is_negligible h hG n0)
    km ind (coordinate_covector_is_finite 0) (by simp [coordinateCovector, hm.symm])
      (by simp [coordinateCovector, hm.symm])
  have base := box_eq_of_common_smul_increase le (w := O.G' $ residueBasisVector m)
    (a := O.G' $ basisImage g 0) (b := O.G' $ residueBasisVector 0) $ by
      rw [← smul_box_distrib, ← smul_box_distrib, hV]
  rw [emb, ← gradedTarget, ← gradedTarget, expansion, cone_box_comm (ϱ • _ ⊞₂ _), ex, cone_box_comm (c • _),
    cone_box_comm (O.Z.F (fun _ ↦ c) _), base]
  have hd1 := (IsDigitWeight.const (p := p) c).min hx.filtrationEntropyProfile.1
  have up := (O.up_is_zero_weight_lift h hG).is_equivariant_replication_family
  have k0 := O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero 0
  have hWindowTargetPairingBound := pairing_sum_le_pairing_box (O.G' $ residueBasisVector 0) (ϱ • O.G' (residueBasisVector m)) $ c • O.G' (residueBasisVector 0)
  rw [cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_self, graded_residue_basis_norm_sq h hG] at hWindowTargetPairingBound
  have hGradedDigitPairingLower := pairing_sum_le_pairing_box (O.G' $ residueBasisVector 0) (O.Z.F β $ single m 1)
    $ O.Z.F (fun _ ↦ c) $ single 0 1 + single m 1
  rw [(k0.filtrationEntropyProfile hx.filtrationEntropyProfile).1 _ $ by simp, (k0.filtrationEntropyProfile $ .const c).1 _ fun e ↦ by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at hGradedDigitPairingLower
  have hShearSupportOrPairing := mul_nonneg ϱ.coe_nonneg $ (lifted_digit_pairing_eq_zero h hG u).ge.trans $ O.pairing_le_embedding_pairing _ _
  have hIndependentPairingControl := (pairing_eq_zero_of_indep (indep_of_joint_local_uniform hs) (up.replication_bound _ $ hs.joint_uniform_fst) (up.eqv.idempotent_fixes_image $ hs.joint_uniform_fst)
    tail).ge.trans $ O.pairing_le_embedding_pairing _ _
  have hGradedBoxCompatibility := ((cone.box _ km _ $ cone.smul c _ k0).filtrationEntropyProfile hd1).1 (single 0 1) $ by simp
  rw [cone_pairing_comm] at hGradedBoxCompatibility
  have hShearedDigitPairingLower := digit_inf_norm_sq_le_shear_pairing O.Z hx.filtrationEntropyProfile (.const c) (coordinate_covector_is_finite 0) (coordinate_covector_is_finite m) hd1
    inf_le_right inf_le_left (d := single 0 1) (d' := single m 1) (by simp [coordinateCovector])
    (by simp_all [coordinateCovector]) (by simp_all [coordinateCovector]) $ by simp [coordinateCovector]
  have hSuccessorBoxPairingLower := O.sum_pairing_le_pairing h hG hd1 (tail.mono (Z' := restrictDigitCoordinates $ prefixDigitCoordinates _ evenIndexEmbedding _) fun _ _ e ↦
    digit_linear_form_depends_on_prefix evenIndexEmbedding (Finset.subset_range_sup_succ _) fun n hn ↦ congrFun e ⟨n, hn⟩)
    (by simp : (single 0 1 : DigitVector p) ≠ 0)
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_smul_right, cone_pairing_comm _ $ O.G' _, cone_pairing_comm _ $ O.Z.F _ _, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (pairing_sum_le_pairing_box _ _ _) le_rfl).trans $ pairing_sum_le_pairing_box _ _ _) <;> linarith
end
variable {η l : ℝ}

theorem successor_digit_weight_eq_ite {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ truncateAtLevel η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    successorDigitWeight η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  by_cases hm : μ ∈ truncateAtLevel η l <;>
    simp [successorDigitWeight, windowIndicator, hm, hγ] <;> split_ifs <;> simp_all
/-- The squared log measure error of the capped scaled bump from the weighted indicator is at most the squared window center divided by the scale. -/
theorem capped_scaled_bump_l2_error (h : FlatLocus p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ ↦ l.toNNReal) ⊓ ρ • windowBump η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logDigitMeasure p
      ≤ l ^ 2 / ρ := open Set in by
  have hl : 0 < l := by linarith [h.scale_at_least_one]
  refine le_trans (le_of_eq ?_) (h.integral_bump_shortfall_sq_le $ by simp_all)
  rw [← integral_indicator (show MeasurableSet (truncateAtLevel η l) from measurableSet_Ioo)]
  congr 1
  funext μ
  by_cases u : μ ∈ truncateAtLevel η l
  · simp [u, windowIndicator]
    grind
  · simp [u, windowIndicator, nonpos_iff_eq_zero.1 $ not_lt.1 fun e ↦ u $ (h.bump_le_and_pos_iff_mem μ).2.1 e]
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j} {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l)
  (hG : IsDiscriminantCoprimePrime D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltration W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
-- @[keep_shukta_api]
/-- A positive shift scalar bounded by the lower lift weight produces a lift with the top weight capped at that scalar. -/
theorem lift_shifted_projection_capped (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ truncateAtLevel η l, β μ = 0) :
    O.Lift c ((fun _ ↦ c) ⊓ β) (shiftedProjection W c x) := by
  let γ := (fun _ ↦ c) ⊓ β
  have eqv := hx.is_equivariant_replication_family.eqv
  have hp := le_trans (by decide : 3 ≤ 7) h.seven_le_prime
  have hd1 := (IsDigitWeight.const (p := p) c).min hx.filtrationEntropyProfile.1
  have h0 := standard_even_eval_uniform (p := p) (j := j) 0
  have hm := shiftedProjection_equivariant eqv c
  set Q := shiftedProjection W c x (evalEvenResidueVector $ residueBasisVector 0) with hQ
  let a := O.G' (residueBasisVector 0)
  let b := O.Z.F γ (Finsupp.single 0 1)
  let ξ := c • a ⊞₂ b
  have z : conePairing a b = 0 :=
    ((O.lifted_vector_is_negligible h hG $ reduced_standard_basis_ne_zero 0).filtrationEntropyProfile hd1).1 _ $ by simp
  have hNormLimit : radialNorm ξ ^ 2 =
      c * c * (j * windowLogWidth η) + ∫ μ, (γ μ * γ μ : ℝ) ∂O.Z.m := by
    dsimp only [ξ]
    rw [radial_norm_sq_box, cone_pairing_smul_left, z, radial_norm_smul, mul_pow]
    dsimp only [a, b]
    rw [graded_residue_basis_norm_sq h hG, ← cone_pairing_self, O.Z.vector_pairing_eq_basis_pairing hd1 hd1 $ by simp]
    ring
  have up := isSplitSurjective_fromRows_left D c (successor_digit_weight_admissible hx.filtrationEntropyProfile) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ ↦ by
      rw [successor_digit_weight_eq_ite supp]
      split_ifs <;> by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, hμ, hβ]) eqv hx.tendsto_of_approximation even_basis_sequence_joint_uniform
  have cap : (fun _ _ ↦ c) ⊓ successorDigitWeight η l j ϱ β = successorDigitWeight η l j c γ := by
    funext i μ
    change min c (successorDigitWeight η l j ϱ β i μ) = _
    by_cases hμ : μ ∈ truncateAtLevel η l <;>
      simp [γ, successorDigitWeight, windowIndicator, hμ, supp] <;> split_ifs <;> simp_all [min_eq_left le]
  rw [cap, ← hQ, ← degreeDefect, ← cone_pairing_self $ degreeDefect .., successor_digit_pairing h hd1 hd1 h0,
    ← O.slopeMeasure h hG, ← hNormLimit] at up
  have lim := even_basis_sequence_joint_uniform.tendsto_pair_barycenter_to_projection
    (rename_shifted_partition_box eqv c)
  erw [← shiftedProjection_eq_of_joint_uniform eqv c
    (even_basis_sequence_joint_uniform.commonRefinement zero_ne_one)] at lim
  have bounds (i : ℕ) := eventually_le_rank_bound h hG hx i.succ_ne_zero le
  have mem i := (bounds i).1
  have cone := shear_matched_closure_is_closed_cone h hG (1 : PrimePowerFinitaryAut p j)
  have hBarycentersMemShearClosure N := (uniform_barycenter_properties _ N).2.2.2 _ (cone.1.is_nonempty_closed_geodesic_convex cone.2) fun i _ ↦ mem i
  have limitMatchingWitness := cone.2.mem_of_tendsto lim $ .of_forall hBarycentersMemShearClosure
  have low : radialNorm ξ ^ 2 ≤ conePairing (O.gradedTarget Q) ξ := by
    refine FiniteDigitModels.pairing_lower_bound_of_tendsto (tendsto_iff_dist_tendsto_zero.2
      $ (tendsto_iff_dist_tendsto_zero.1 lim).congr fun N ↦ (embedding_preserves_matched_geometry h hG O.T (hBarycentersMemShearClosure N) limitMatchingWitness).1.symm) (fun i ↦ hNormLimit.trans_le $ (bounds i).2) fun N ↦ ?_
    simp [embedding_preserves_matched_averages h hG O.T mem]
  have hShiftLimitNormPreserved : radialNorm (O.gradedTarget Q) = radialNorm Q := (ValuedFiltration.pairing_le_map_and_radial_norm_eq _ _ _ Q 0).2
  rw [← hShiftLimitNormPreserved] at up
  have invariantWeight : O.gradedTarget Q = ξ := ConeCalculus.eq_of_norm_sq_sum_le_pairing $ by nlinarith
  rw [invariantWeight, add_le_iff_nonpos_right] at up
  have hShiftLimitRayEquiv := (pow_eq_zero_iff two_ne_zero).1 $ le_antisymm up $ sq_nonneg _
  have hLimitModelEquiv L (hL : IsLocallyUniform L) :
      IsReductionCompatible (truncationSumFiltration W (j + 1) L) (shiftedProjection W c x L) (degreeDefect D η l j c γ L) := by
    obtain ⟨g, rfl⟩ := IsLocallyUniform.conj h0 hL
    rw [← truncation_sum_equivariant _ g _ h0, ← hm g _ h0, degreeDefect, ← (weighted_digit_filtration_regular $ successor_digit_weight_admissible hd1).eqv g _ h0]
    unfold IsReductionCompatible
    refine Eq.trans ?_ hShiftLimitRayEquiv
    unfold commonRayDistance
    congr 1
    funext t
    rw [← smul_comm g t, ← smul_box_eq, ← smul_box_eq, _root_.dist_smul]
    rfl
  have l_sq_le_budget := O.up_is_zero_weight_lift h hG
  refine ⟨hd1, ⟨hm, fun L hL ↦ ?_⟩, shiftedProjection_le_scaled_partition eqv c, fun L hL ↦ ?_, invariantWeight, hLimitModelEquiv⟩
  · simpa using ((hLimitModelEquiv L hL).zmodBaseDigit hL hp $ successor_digit_weight_admissible hd1).1 0
  · rw [Eqv.cone_pairing_eq_joint_moment hm l_sq_le_budget.is_equivariant_replication_family.eqv h0 hL]
    refine (O.embedding_pairing_on_matched_closure h hG limitMatchingWitness (l_sq_le_budget.lift_eventually_shear_matched h hG 1 0).stepBoxUnion_mem_sublattice).symm.trans ?_
    rw [invariantWeight, cone_pairing_comm]
    change conePairing a (c • a ⊞₂ b) = _
    rw [(two_generator_cone_is_additive a b).add (c • a) ⟨c, 0, by simp⟩ b ⟨0, 1, by simp⟩ a ⟨1, 0, by simp⟩, cone_pairing_smul_right, z, add_zero]
    exact congrArg (_ * ·) $ O.embedded_lift_self_pairing h hG 1 0
end ShiftedDigitProjections
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}
section
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
  [W.IsDense]

-- @[keep_shukta_api]
/-- Shifting a scaled bump lift at the window center gives the corresponding capped bump lift. -/
theorem SuccessorFiltrationRealization.lift_scaled_bump_shifted_projection (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
    {q : PrimePowerFiltration W (j + 1)} (hq : O.Lift (windowUpperNNReal η l) (windowBump η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ ↦ l.toNNReal) ⊓ ρ • windowBump η l)
      (shiftedProjection W l.toNNReal fun E ↦ ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
  have hR : l ≤ (windowUpperNNReal η l : ℝ) := le_trans (b := windowUpperEndpoint η l)
    (by unfold windowUpperEndpoint; nlinarith [h.width_pos]) $ Real.le_coe_toNNReal _
  refine ShiftedDigitProjections.lift_shifted_projection_capped h hG (hq.smul h hG ρ) (by simp_all) ?_ (fun μ ↦ ?_)
    fun μ hμ ↦ ?_
  · exact (Real.toNNReal_le_iff_le_coe.2 hR).trans $ le_mul_of_one_le_left bot_le hρ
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
    dist (shiftedProjection W l.toNNReal (fun E ↦ ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ

variable [W.IsDense]
-- @[keep_shukta_api]
structure IsFiniteStepPresentation (D : SingleDigitFiltrationSystem W) (η l : ℝ) where
  G : ∀ j, PrimePowerFiltration W j
  q : ∀ j, PrimePowerFiltration W (j + 1)
  zero : G 0 = fun _ ↦ 0
  good : ∀ j, IsDiscriminantCoprimePrime D η l j (G j)
  step : ∀ j, IsWindowSuccessorStep D η l (G j) (G (j + 1)) (q j)

open ShiftedDigitProjections in
theorem exists_filtration_representation (h : FlatLocus p η l) : Nonempty (IsFiniteStepPresentation D η l) := open Set in by
  let c := l.toNNReal
  have H j G (hG : IsDiscriminantCoprimePrime D η l j G) : ∃ G' q, IsDiscriminantCoprimePrime D η l (j + 1) G' ∧ IsWindowSuccessorStep D η l G G' q := by
    obtain ⟨O⟩ := nonempty_successor_realization h hG
    obtain ⟨q, hq, -⟩ := FiniteDigitModels.exists_bump_lift_shared O h hG h MeasurableSet.univ (subset_univ _) $ by
      simpa [Pi.smul_def] using (O.successor_is_unit_weight_lift h hG).smul h hG c
    have hl : (0 : ℝ) < l := by linarith [h.scale_at_least_one]
    let φ (n : ℕ) : ℝ → ℝ≥0 := (fun _ ↦ c) ⊓ ((n : ℝ≥0) + 1) • windowBump η l
    have B {ρ : ℝ≥0} (hρ : 1 ≤ ρ) := O.lift_scaled_bump_shifted_projection h hG hq hρ
    have lim (n : ℕ) : O.Lift 1 (c⁻¹ • φ n)
        fun E ↦ c⁻¹ • shiftedProjection W c (fun E ↦ ((n : ℝ≥0) + 1) • q E) E := by
      have := (B (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG c⁻¹
      aesop
    refine (SuccessorFiltrationRealization.exists_lift_of_weight_l2_limit h hG lim (isDigitWeight_windowIndicator η l) $ squeeze_zero (fun n ↦ integral_nonneg fun μ ↦ sq_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat).elim fun G' hG' ↦ ?_
    · have eq μ : (((c⁻¹ • φ n) μ : ℝ) - windowIndicator η l μ) ^ 2 =
          l⁻¹ ^ 2 * ((φ n μ : ℝ) - (c • windowIndicator η l) μ) ^ 2 := by
        simp [c, Real.coe_toNNReal _ hl.le]
        field_simp
      simp only [eq, integral_const_mul]
      calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) :=
            mul_le_mul_of_nonneg_left (capped_scaled_bump_l2_error h $ by simp) (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by push_cast
                                    field_simp
    refine ⟨G', q, ⟨hG'.is_equivariant_replication_family, fun β E hE ↦ hG'.toActionUnit h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ ↦ le_rfl,
      fun E hE ↦ ?_, fun E hE ↦ ?_, ?_⟩, O, hG', hq, fun ρ hρ L hL ↦ ?_⟩
    · have e : degreeDefect D η l j 1 (windowIndicator η l) E = windowDigitFiltration D η l (j + 1) E := by
        refine finset_box_fold_congr_on fun i hi ↦ congrArg (D.specialFiberSingleDigitFiltration · _) ?_
        funext μ
        rw [successor_digit_weight_eq_ite (γ := windowIndicator η l) fun μ hμ ↦ indicator_of_notMem hμ _]
        grind
      exact e ▸ hG'.tendsto_of_approximation E hE
    · rw [hG'.totalValuation h hG hE, h.integrals_window_indicator_moments.1]
      push_cast
      ring
    · exact hG.next_up_le_prepend_of_between h hG'.is_equivariant_replication_family (by simpa using hG'.le)
        (by simpa using (O.scaled_up_is_zero_weight_lift h hG 1).mono h hG hG' le_rfl fun _ _ ↦ bot_le)
        $ hG'.mono h hG (O.successor_is_unit_weight_lift h hG) le_rfl fun μ _ ↦ indicator_le (fun _ _ ↦ le_rfl) μ
    · have a := O.lift_scaled_bump_shifted_projection h hG hq hρ
      have b : O.Lift c (c • windowIndicator η l) fun E ↦ c • G' E := by simpa using hG'.smul h hG c
      rw [a.dist_eq_scaled_dist h hG b hL]
      exact (LiftBasisCoordinates.successor_model_dist_sq_eq_l2 a.filtrationEntropyProfile b.filtrationEntropyProfile hL h).le.trans $ capped_scaled_bump_l2_error h hρ
  choose hParallelToFirstPair q hg hs using H
  let T j : {G : PrimePowerFiltration W j // IsDiscriminantCoprimePrime D η l j G} :=
    Nat.rec ⟨_, zero_digit_filtration_admissible h⟩ (fun j G ↦ ⟨_, hg j _ G.2⟩) j
  exact ⟨⟨fun j ↦ (T j).1, fun j ↦ q j _ (T j).2, rfl, fun j ↦ (T j).2, fun j ↦ hs j _ (T j).2⟩⟩
end
namespace PrimePowerLiftAssembly
section
variable {i j n : ℕ} {E E' : DigitSampleSpace → ZMod (p ^ n)}

theorem lower_truncation_uniform (h : j ≤ n) (hE : IsLocallyUniform E) : IsLocallyUniform (reducedSubspaceHom p j ∘ E) := hE.comp (equal_fiber_sizes_truncate h)

-- @[keep_shukta_api]
theorem joint_uniform_reduce_prime_power_pair (h : i ≤ n) (h' : j ≤ n) (hE : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform (commonRefinement (reducedSubspaceHom p i ∘ E) (reducedSubspaceHom p j ∘ E')) :=
  DigitCombination.joint_uniform_comp_uniform_maps hE (equal_fiber_sizes_truncate h) $ equal_fiber_sizes_truncate h'

variable {x y : PrimePowerFiltration W j}

-- @[keep_shukta_api]
theorem lift_lift_eq_lift (h : i ≤ j) (h' : j ≤ n) (x : PrimePowerFiltration W i) : (x.up j).up n = x.up n :=
  funext fun _ ↦ congrArg x (funext fun _ ↦ zmod_truncate_truncate h h' _)

-- @[keep_shukta_api]
theorem lift_prime_power_equivariant (h : j ≤ n) (hx : IsEquivariantReplicationFamily x) : IsEquivariantReplicationFamily (x.up n) :=
  DigitCombination.equivariant_replication_comp_uniform hx $ equal_fiber_sizes_truncate h

-- @[keep_shukta_api]
theorem lift_prime_power_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) :=
  DigitCombination.digit_le_comp_uniform_additive le (equal_fiber_sizes_truncate h) $ zmod_truncate_add h

theorem lift_prime_power_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → x (fun ω ↦ β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) : x.up n (fun ω ↦ β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := is_unit_truncate_prime_power h β.isUnit
  exact (congrArg x (funext fun _ ↦ by simp [zmod_truncate_mul h, hu])).trans $ hx u _ $ lower_truncation_uniform h hE

end
variable {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
  [W.IsDense] {O : SuccessorFiltrationRealization D η l G} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {G' q x : PrimePowerFiltration W (j + 1)}

include h hG

-- @[keep_shukta_api]
/-- The three point test kernel is nonpositive on fixed points and its theta restriction is the indexed bump lift. -/
theorem test_kernel_nonpositive_and_cut_eq (hq : O.Lift (windowUpperNNReal η l) (windowBump η l) q) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η l ⊆ S) (hx : O.Lift l.toNNReal (S.indicator fun _ ↦ l.toNNReal) x) {E₁ E₂}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    IsNonpositiveOnFixedPoints (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E ↦ l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    restrictToDigitInterval W (thetaSeries η l)
            (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E ↦ l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      indexedStep q (fun E ↦ windowUpperNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := open FiniteDigitModels in by
  obtain ⟨q', hq', e⟩ := FiniteDigitModels.exists_bump_lift_shared O h hG h hS hA hx
  refine ⟨by simpa using (hx.lift_plane_equiv_endpoint_model h hG hE (projectiveTestNodes p) (ProjectiveDigit.three_point_card h.seven_le_prime).ge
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

-- @[keep_shukta_api]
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
  exact (congrArg (x · ⊞₂ _) (funext fun _ ↦ by simp [zmod_truncate_add hj, zmod_truncate_mul hj, zmod_truncate_eq_cast_hom hj])).trans $
    hx.shift h hG le_rfl $ joint_uniform_reduce_prime_power_pair hj hj hE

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
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ ↦ IsDigitWeight.add) isDigitWeight_zero h
theorem uniform_full_digit_tuple {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) : IsLocallyUniform fun ω (q : σ × Fin n) ↦ zmodBaseDigit p q.2 (E q.1 ω) :=
  hE.comp (equal_fiber_sizes_of_equiv (((Equiv.refl σ).arrowCongr (.ofBijective _ (bijective_prime_power_digit_expansion n))).trans
    (Equiv.curry _ _ _).symm))
variable (D) in
/-- Collects the filtrations obtained from one residue input using admissible weights at every digit. -/
def weightedDigitFiltrationSet (E : DigitSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {y | ∃ γ, (∀ i, IsDigitWeight p (γ i)) ∧ y = weightedDigitFiltration D n γ E}

theorem weighted_digits_eq_of_eq_on_interval {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : DigitSampleSpace → ZMod (p ^ n)) :
    weightedDigitFiltration D n γ E = weightedDigitFiltration D n γ' E :=
  finset_box_fold_congr_on fun i hi ↦ by simp_all
variable [W.IsDense] {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
include hE
theorem weighted_digit_filtration_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) (c : ℝ≥0) :
    weightedDigitFiltration D n (c • γ) E = c • weightedDigitFiltration D n γ E :=
  (weighted_digits_add_smul_pairing h h c hE).2.1
theorem weighted_digit_filtration_zero : weightedDigitFiltration D n 0 E = 0 := FiniteDigitModels.weighted_digit_filtration_zero (D := D) hE
theorem weighted_digit_filtration_set_flat : IsFlatSubcone (weightedDigitFiltrationSet D E) := by
  obtain ⟨𝒦, hCone, mem, -⟩ :=
    D.flat (DigitCombination.uniform_full_digit_tuple hE)
  refine hCone.additive_cone_of_box_cone_subset ⟨⟨0, fun _ ↦ isDigitWeight_zero, (weighted_digit_filtration_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro a _ ⟨γ, hγ, rfl⟩
    exact ⟨a • γ, fun i ↦ (hγ i).smul a, (weighted_digit_filtration_smul hE hγ a).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i ↦ (hγ i).add (hγ' i), (weighted_digits_add_smul_pairing hγ hγ' 0 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hCone.finset_box_fold_mem_cone fun i hi ↦ mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
theorem box_fold_eq_weighted_digit_sum {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsDigitWeight p (γ q i)) :
    finsetBoxFold s (fun q ↦ weightedDigitFiltration D n (γ q) E) = weightedDigitFiltration D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weighted_digit_filtration_zero (D := D) hE).symm
  | insert a s ha ih =>
    rw [finset_box_fold_insert_of_mem_cone (weighted_digit_filtration_set_flat (D := D) hE) ha fun q _ ↦ ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha]
    exact ((weighted_digits_add_smul_pairing (h a) (fun i ↦ by
      rw [Finset.sum_apply]
      exact is_digit_weight_finset_sum fun q _ ↦ h q i) 0 hE).1).symm
end Shukta.DigitFiltrations.WeightedDigitAssembly
end
end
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
@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.WeightedDigitAssembly

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

/-- Expresses invariance of a filtration convolution when the first uniform input is sheared by a multiple of the second. -/
def IsPrimePowerShearCompatible (κ : ZMod (p ^ n)) (x y : PrimePowerFiltration W n) : Prop :=
  ∀ E E', IsLocallyUniform (commonRefinement E E') → x (fun ω ↦ E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem joint_uniform_add_left {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : IsLocallyUniform (commonRefinement (fun ω ↦ β * E ω + κ * E' ω) E') :=
  hE.shearTransform fun c ↦ (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem joint_uniform_add_smul_fst_keep_snd {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) (κ : ZMod (p ^ n)) :
    IsLocallyUniform (commonRefinement (fun ω ↦ E ω + κ * E' ω) E') :=
  hE.joint_uniform_add_fiberwise fun c ↦ κ * c

theorem IsPrimePowerShearCompatible.smul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (t : ℝ≥0) :
    IsPrimePowerShearCompatible κ (fun E ↦ t • x E) fun E ↦ t • y E :=
  fun E E' hE ↦ by rw [← smul_box_distrib, ← smul_box_distrib, h E E' hE]

theorem IsPrimePowerShearCompatible.mul {κ : ZMod (p ^ n)} {x y : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y) (χ : ZMod (p ^ n)) :
    IsPrimePowerShearCompatible (κ * χ) x y := by
  suffices ∀ m : ℕ, IsPrimePowerShearCompatible (κ * (m : ZMod (p ^ n))) x y by simpa using this χ.val
  intro m
  induction m with
  | zero => simp [IsPrimePowerShearCompatible]
  | succ m ih =>
    intro E E' u
    simpa only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc] using
      (h _ _ (joint_uniform_add_smul_fst_keep_snd u (κ * m))).trans (ih E E' u)

theorem IsPrimePowerShearCompatible.congr {κ : ZMod (p ^ n)} {x y x' y' : PrimePowerFiltration W n} (h : IsPrimePowerShearCompatible κ x y)
    (hx : ∀ E, IsLocallyUniform E → x' E = x E) (hy : ∀ E, IsLocallyUniform E → y' E = y E) :
    IsPrimePowerShearCompatible κ x' y' := fun E E' hE ↦ by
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
    IsLocallyUniform fun ω ↦ E ω + E' ω := (FiniteDigitModels.joint_uniform_add_keep_second h).joint_uniform_fst

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}
-- @[keep_shukta_api]
theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) :=
  (fixed_over_variable_is_closed_cone Z).1.box _ hx _ hy
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (u : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z u) := FiniteDigitModels.proj_fixed_left Z u
theorem projected_norm_le_add_dist (u u' : W.M.F) : radialNorm (projGloballyFixed u) ≤ radialNorm (projGloballyFixed u') + dist u u' := by
  have ⟨hc, cl⟩ := globally_fixed_is_closed_cone (X := W.M.F)
  have d := (lipschitzWith_proj_closed_convex (hc.is_nonempty_closed_geodesic_convex cl)).dist_le_mul u u'
  simp only [NNReal.coe_one, one_mul] at d
  exact (dist_triangle (projGloballyFixed u) (projGloballyFixed u') 0).trans
    ((add_le_add_left d _).trans_eq (add_comm _ _))


end EntropyProjection
end Shukta.DigitFiltrations
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

open Finset in
/-- Independent digit inputs allow their fixed replicable flat subcones to embed into a common flat subcone with additive component pairings. -/
theorem exists_joint_flat_subcone {K : Type} [Field K] {W : FilteredSubspaceSystem K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, IsFlatSubcone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (Z α) x) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α ↦ Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        conePairing (finsetBoxFold univ x) (finsetBoxFold univ x') = ∑ α, conePairing (x α) (x' α) := by
  classical
  have P {x y : σ → W.M.F} (hx : ∀ i, x i ∈ 𝒦 i) (hy : ∀ i, y i ∈ 𝒦 i) :=
    finset_box_independent_cones h (DigitProbability.indep_const_of_local (Loc.indexedSubspaceProduct h.1))
      (fun i ↦ (flat i).is_box_cone_of_additive_cone) hN hx hy (fun g _ ↦ digit_smul_zero g) (fun g _ ↦ digit_smul_zero g)
  simp at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ i, x i ∈ 𝒦 i) ∧ finsetBoxFold univ x = y},
    ⟨⟨fun _ ↦ 0, fun i ↦ (flat i).zero, finset_box_fold_eq_zero fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩,
    ?_, ?_, fun _ _ hx hy ↦ (P hx hy).2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun i ↦ (flat i).smul c _ (hx i), (smul_box_fold_finset c _ x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨_, fun i ↦ (flat i).box _ (hx i) _ (hy i), (P hx hy).2.2.2.symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hy).2.2.2, (P hz fun i ↦ (flat i).box _ (hx i) _ (hy i)).2.2.1,
      (P hz hx).2.2.1, (P hz hy).2.2.1, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ (flat i).add _ (hx i) _ (hy i) _ (hz i)
  · intro i x hx
    exact ⟨fun j ↦ if j = i then x else 0, fun j ↦ by
      beta_reduce
      split_ifs with e
      · exact e ▸ hx
      · exact (flat j).zero,
      DigitFrameOperations.finset_box_fold_eq_of_unique_nonzero (mem_univ i) x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun i _ ↦
      (hN i _ (hx i)).2.mono fun _ _ e ↦ congrFun e i⟩
namespace WeightedDigitAssembly
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, FiniteFiltrationAssembly D n η l) {σ : Type} [Fintype σ]


variable [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
  (hE : IsLocallyUniform fun ω α ↦ E α ω)
include hE
open Function in
theorem uniform_of_fiberwise_coordinate_update {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsLocallyUniform fun ω δ ↦ update E α (fun ω ↦ β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    ⟨fun c ↦ update c α (β * c α + κ * c γ),
      fun c ↦ update c α (↑β⁻¹ * (c α - κ * c γ)),
      fun c ↦ funext fun δ ↦ by by_cases hδ : δ = α <;> simp [e.symm, hδ],
      fun c ↦ funext fun δ ↦ by by_cases hδ : δ = α <;> simp [e.symm, hδ]⟩
  convert hE.comp (equal_fiber_sizes_of_equiv f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, hδ]
end WeightedDigitAssembly
end Shukta.DigitFiltrations
end
end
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





theorem project_eq_self_of_stabilizer_fixed {Z : DigitSampleSpace → Δ} {v : W.M.F} (h : IsFixedOverVariable Z v) : projFixedOverVariable Z v = v := CompleteCAT0Space.proj_eq_self_of_mem_closed_convex
    ((fixed_over_variable_is_closed_cone Z).elim IsBoxCone.is_nonempty_closed_geodesic_convex) h

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Δ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) := EntropyProjection.stabilizer_fixed_box hx hy

theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Δ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) := (fixed_over_variable_is_closed_cone Z).1.smul c x hx

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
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

theorem projection_comparison_bound {Γ : Type} (Z : DigitSampleSpace → Γ) (I : Finset RichIndex) : Finite (projectionAuxiliary Z I) := by
  have := finite_renamingSubgroup I
  exact Finite.of_injective (fun g ↦ (⟨g.1.1, g.2.2⟩ : renamingSubgroup I))
    fun _ _ e ↦ by simpa only [Subtype.ext_iff] using e

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [MulAction DigitRenamingGroup X] [IsIsometricSMul DigitRenamingGroup X]
  [SMulCommClass DigitRenamingGroup ℝ≥0 X]

/-- Projects a cone point onto the common fixed-point set of a subgroup of renamings. -/
abbrev projectSubgroupFixedPoints (S : Subgroup DigitRenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u



/-- Finite-support stabilizer projections eventually lie within any positive tolerance of the full stabilizer projection. -/
theorem finite_stabilizer_project_eventually_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projectSubgroupFixedPoints (projectionAuxiliary Z I) u) (projFixedOverVariable Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := exists_finite_support_proj_approx integerNodeProjectiveConv u hε ∅
  refine eventually_atTop.2 ⟨I, fun J hJ ↦ ?_⟩
  simpa [projectSubgroupFixedPoints, projectionAuxiliary, and_imp] using h J hJ

/-- Applies the sampled subgroup element at each valid index and uses the original point beyond the sample. -/
def extendSampledOrbit {S : Subgroup DigitRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

/-- The expected squared distance of a sampled orbit mean to the fixed-point projection is at most the squared radius divided by sample size. -/
theorem expected_sq_dist_orbit_mean_le (S : Subgroup DigitRenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : radialNorm u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (averageBoxPrefix (extendSampledOrbit θ u) N) (projectSubgroupFixedPoints S u) ^ 2) ≤ R ^ 2 / N := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact (mean_orbit_dist_sq_le S u hN).trans (by gcongr; exact dist_nonneg)

end Cone




end Shukta.DigitFiltrations.Lift
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
-- @[keep_shukta_api]
open Classical in
/-- Evaluates projective convolution at an integer point using the given integer-labeled filtration steps. -/
def integerNodeProjectiveConv {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  projectiveConv p (Finset.univ.image fun i ↦ ((c i : K) : OnePoint K))
    (fun v ↦ if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end IntegerProjectiveNodes

-- @[keep_shukta_api]
/-- Labels the three standard projective nodes by zero, two, and three. -/
def standardTripleLabels : Fin 3 → ℕ := ![0, 2, 3]

variable {p : ℕ} [Fact p.Prime] [NeZero p]


-- @[keep_shukta_api]
structure GridCell (auxBatchCount : PrimeFiberFilteredSystem p) (n : ℕ) (lam η : ℝ) where
  W : PrimeFiberFilteredSystem p
  [dense : W.IsDense]
attribute [instance] GridCell.dense

end Shukta.DigitFiltrations
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

variable (hc : Function.Injective fun i ↦ (c i : K))
include hc
omit [Infinite K] in
open Classical in
private theorem frame_orthogonality_at_node (z : Fin k → M.F) (i : Fin k) :
    (if h : ∃ j, ((c j : K) : OnePoint K) = (c i : K) then z h.choose else 0) = z i := by
  split
  · exact congrArg z (hc (OnePoint.coe_injective ‹∃ _ : Fin k, _›.choose_spec))
  · simp_all

/-- Convolution at a fixed integer point changes by at most the sum of the changes in its input steps. -/
theorem integer_node_conv_dist_le_sum (z z' : Fin k → M.F) (s : ℤ) :
    dist (integerNodeProjectiveConv p c z s) (integerNodeProjectiveConv p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold integerNodeProjectiveConv
  refine (dist_projective_conv_le ..).trans_eq ?_
  rw [Finset.sum_image fun _ _ _ _ e ↦ hc (OnePoint.coe_injective e)]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg₂ dist
    (frame_orthogonality_at_node hc _ _) (frame_orthogonality_at_node hc _ _)


open RankedSubspaceSystem in
/-- A rank-preserving subspace map commutes with convolution at integer-labeled projective nodes. -/
theorem map_integer_node_projective_conv {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ S : M.Sub Unit, subspaceRank (M := N) (φ.app Unit S) = subspaceRank S) (z : Fin k → M.F)
    (s : ℤ) : integerNodeProjectiveConv p c (fun v ↦ mapFiltration φ hφ (z v)) s = mapFiltration φ hφ (integerNodeProjectiveConv p c z s) := by
  classical
  unfold integerNodeProjectiveConv
  rw [← projective_conv_map_hom]
  refine projective_conv_congr_nodes p _ _ _ _ fun v hv ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  simp

open PolynomialFiltrations in
/-- When the node matrices match the integer nodes, projective convolution agrees with evaluation in the associated frame. -/
theorem integer_node_conv_eq_frame_eval (hM : M.totalValuation = 1) (D : DivisorFiltrationData M k)
    (hg : ∀ v, D.g v = projectiveChartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    integerNodeProjectiveConv p c D.z s = (D.h hM).evaluationFiber ((s : K), 1) :=
  projective_conv_eq_divisor_fiber p _ _ _ D (fun i ↦ ((c i : K) : OnePoint K)) (fun _ ↦ by classical simp)
    (fun v ↦ by simp [DivisorFiltrationData.windowLogLinearForm, hg v, projectiveChartMatrix, toRealCoordinates]) fun v ↦ (frame_orthogonality_at_node hc _ v).symm


end IntegerProjectiveNodes

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ Δ : Type}



-- @[keep_shukta_api]
theorem standard_triple_labels_injective (hp : 7 ≤ p) :
    Function.Injective fun i ↦ ((standardTripleLabels i : ℤ) : AlgebraicClosure (ZMod p)) := by
  have h i : standardTripleLabels i ∈ Set.Iio p := by
    fin_cases i <;> simp [standardTripleLabels] <;> omega
  exact fun i j e ↦ (by decide : Function.Injective standardTripleLabels)
    (CharP.natCast_injOn_Iio _ p (h i) (h j) (by simpa using e))

end Shukta.DigitFiltrations
end
end
@[expose] public section

open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations.IsGridStep
open MetricCone CompleteCAT0Space

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}
omit [CompleteCAT0Space X] in
theorem radial_norm_le_add_dist (x y : X) : radialNorm x ≤ radialNorm y + dist x y := by
  unfold radialNorm
  linarith [dist_triangle x y 0]
theorem projection_comparison_le (x y : X) : radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y :=
  by simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Cone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type}
theorem total_valuation_eq_one (W : FilteredSubspaceSystem K) : totalValuation (W.M.Sub Unit) = 1 := W.mass
theorem dist_centered_eq_abs_mean (x : W.M.F) : dist x.centerBySlopeMoment x = |x.slopeMoment| := by
  rw [dist_comm]
  exact PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates.dist_centered_eq_abs_mean (total_valuation_eq_one W) x
theorem stabilizer_fixed_project (Z : DigitSampleSpace → Γ) (x : W.M.F) : IsFixedOverVariable Z (projFixedOverVariable Z x) := EntropyProjection.stabilizer_fixed_project Z x

end Shukta.DigitFiltrations.IsGridStep
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.Lift
open MetricCone
theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hL : totalValuation L = 1) (x : ValuedFiltration L) :
    dist x.centerBySlopeMoment x = |x.slopeMoment| := dist_comm x x.centerBySlopeMoment ▸ PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates.dist_centered_eq_abs_mean hL x
end Shukta.DigitFiltrations.Lift
namespace Shukta.DigitFiltrations.HasIteratedValuationContraction
open MetricCone
theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := by
  simpa [radialNorm] using dist_box_le_sum_dist x y 0 0

end Shukta.DigitFiltrations.HasIteratedValuationContraction
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
open MetricCone

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ Δ Θ : Type}

theorem stabilizer_fixed_box {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) := HasIteratedValuationContraction.stabilizer_fixed_box hx hy
theorem stabilizer_fixed_smul {Z : DigitSampleSpace → Γ} {x : W.M.F} (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  HasIteratedValuationContraction.stabilizer_fixed_smul hx c



variable [W.IsDense]
theorem projection_norm_comparison {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsNonpositiveOnFixedPoints a)
    (ha : IsFixedOverVariable Z a) (hy : IsFixedOverVariable Z' y) (hb : IsFixedOverVariable Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  simpa using (box_product_identities_of_indep (x := 0) h DigitCombination.replication_bound_zero
    hN (by simpa) (fixed_over_variable_is_closed_cone Z).1.zero ha hy hb).2.2.symm
end Shukta.DigitFiltrations.DigitFiltrationStabilizerProjection
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone







theorem projection_comparison_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x y : X) :
    radialNorm (x ⊞₂ y) ≤ radialNorm x + radialNorm y := HasIteratedValuationContraction.projection_comparison_le x y

theorem abs_sub_radial_norm_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    |radialNorm x - radialNorm y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_centered_eq_abs_mean {L : Type*} [NormalizedCompleteValuedLattice L] (hm : totalValuation L = 1) (y : ValuedFiltration L) :
    dist y.centerBySlopeMoment y = |y.slopeMoment| := Lift.dist_centered_eq_abs_mean hm y







end Shukta.DigitFiltrations.DigitWindowLifts
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.DigitWindowLifts
open MetricCone


-- @[keep_shukta_api]
def chartTransformedFamily (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem interpolation_node_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v ↦ (chartTransformedFamily k v : K) := by
  intro v w h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk)
    (by simpa [chartTransformedFamily] using h))

theorem cast_shear_matrix_eq_node_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1] = PolynomialFiltrations.projectiveChartMatrix (((chartTransformedFamily k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castIntMatrix, chartTransformedFamily, PolynomialFiltrations.projectiveChartMatrix]

def configOfDistinctPoints {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
    (hk : Function.Injective fun v ↦ (chartTransformedFamily k v : K))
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
    D.IsOffDivisor ((Q : K), ((1 : ℤ) : K)) := by constructor <;> simp_all [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm]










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

open DigitFiltrations in
theorem lo_projective_grid_center (h : η < 1 / 4) (k : ℕ) :
    lo η (projectiveGridCenter η k) = projectiveRatio η ^ k ∧
    windowUpperEndpoint η (projectiveGridCenter η k) = projectiveRatio η ^ (k + 1) := by
  constructor <;> grind [lo, windowUpperEndpoint, projectiveGridCenter, projectiveRatio, pow_succ]

end Shukta.PrimeLocalFiltrationGeometry.ProjectiveWindowGrid
namespace Shukta.DigitFiltrationSynthesis.ProjectorDecomposition
open DigitFiltrations hiding projectiveRatio
open PrimeLocalFiltrationGeometry.ProjectiveWindowGrid

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance log_digit_measure_finite : IsFiniteMeasure (logDigitMeasure p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ ↦
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem log_measure_compl_interval : logDigitMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := DigitReplication.log_measure_compl_interval

theorem ae_not_mem_countable_log_measure {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logDigitMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

/-- Bounds the number of geometric grid steps by rounding up the prime divided by the ratio increment. -/
def projectiveGridSize (p : ℕ) (η : ℝ) : ℕ := ⌈p / (projectiveRatio η - 1)⌉₊
open Classical in
def gridStepJoin (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (projectiveGridSize p η)).image (projectiveGridCenter η)).filter fun l ↦ truncateAtLevel η l ⊆ U
def add_degree_step (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ gridStepJoin p U η, g (lo η l) • windowIndicator η l

open Classical in
theorem exists_sequence_variance_center :
    l ∈ gridStepJoin p U η ↔ (∃ k < projectiveGridSize p η, projectiveGridCenter η k = l) ∧ truncateAtLevel η l ⊆ U := by
  simp [gridStepJoin]

section
variable (hη : 0 < η) (hContEps : η < 1 / 4)
include hη hContEps


end

def clampedGrade (n : ℕ) : ℝ := 1 / (n + 1) / 5
variable [Fact p.Prime]
open Set in
theorem exists_common_cell_realization (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : IsDigitWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ WeightedDigitAssembly.HasDisjointFlatWindows p η Λ ∧ (∀ l ∈ Λ, truncateAtLevel η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logDigitMeasure p < ε := by
  let c n := projectiveGridCenter (clampedGrade n)
  let R n := projectiveRatio (clampedGrade n)
  let f n := add_degree_step p U (clampedGrade n) g
  let S n := gridStepJoin p U (clampedGrade n)
  have t0 : Tendsto clampedGrade atTop (𝓝 0) := by
    unfold clampedGrade
    simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)
  have mesh n : 0 < clampedGrade n ∧ clampedGrade n < 1 / 4 := by
    unfold clampedGrade
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ratio n : 1 < R n ∧ R n ≤ 1 + clampedGrade n := by
    have d : 0 < 1 - clampedGrade n / 4 := by linarith [(mesh n).2]
    unfold R projectiveRatio
    rw [lt_div_iff₀ d, div_le_iff₀ d]
    constructor <;> nlinarith [(mesh n).1, (mesh n).2]
  have endpoints n := lo_projective_grid_center (mesh n).2
  have win n k : truncateAtLevel (clampedGrade n) (c n k) =
      Ioo (R n ^ k) (R n ^ (k + 1)) := by
    rw [truncateAtLevel, (endpoints n k).1, (endpoints n k).2]
  have w n : WeightedDigitAssembly.HasDisjointFlatWindows p (clampedGrade n) (S n) := by
    have hr := (ratio n).1
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨⟨k, -, rfl⟩, hs⟩ := exists_sequence_variance_center.1 hl
      rw [win] at hs
      obtain ⟨a, b⟩ := (Ioo_subset_Ioo_iff (pow_lt_pow_right₀ hr k.lt_succ_self)).1 (hs.trans hU')
      exact ⟨hp, (mesh n).1, (mesh n).2, (endpoints n k).1 ▸ a, (endpoints n k).2 ▸ b⟩
    · intro a ha b hb lt
      obtain ⟨k, -, rfl⟩ := (exists_sequence_variance_center.1 ha).1
      obtain ⟨m, -, rfl⟩ := (exists_sequence_variance_center.1 hb).1
      rw [(endpoints n k).2, (endpoints n m).1]
      exact pow_le_pow_right₀ hr.le ((pow_lt_pow_iff_right₀ hr).1
        ((div_lt_div_iff_of_pos_right (by linarith [(mesh n).2])).1 lt))
  have hit n {l x} (hl : l ∈ S n) (hx : x ∈ truncateAtLevel (clampedGrade n) l) :
      f n x = g (lo (clampedGrade n) l) := by
    simp only [f, add_degree_step, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp [windowIndicator, hx]
    intro a ha ne
    have d := (w n).disjoint_base_supports
    have : x ∉ truncateAtLevel (clampedGrade n) a := by grind [truncateAtLevel, lt_or_gt_of_ne]
    simp [windowIndicator, this]
  have zero n {x} (h : ∀ l ∈ S n, x ∉ truncateAtLevel (clampedGrade n) l) : f n x = 0 := by
    simp only [f, add_degree_step, Finset.sum_apply]
    exact Finset.sum_eq_zero fun l hl ↦ by simp [windowIndicator, h l hl]
  have T : Tendsto (fun n ↦ ∫ μ, ((U.indicator g μ : ℝ≥0) - f n μ : ℝ) ^ 2 ∂logDigitMeasure p) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hg'.2
    have hC' x hx := hC ⟨x, hx, rfl⟩
    rw [← integral_zero (μ := logDigitMeasure p) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C : ℝ) ^ 2) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ae_of_all _ fun μ ↦ ?_) ?_
    · have : Measurable (f n) := (WeightedDigitAssembly.is_digit_weight_finset_sum (p := p)
        fun l _ => (isDigitWeight_windowIndicator _ l).smul _).1
      have := hg.measurable.indicator hU.measurableSet
      fun_prop
    · have a :=
        indicator_apply_le' (fun h ↦ hC' μ (Ioo_subset_Ico_self (hU' h))) fun _ ↦ zero_le
      have b : f n μ ≤ C := by
        by_cases e : ∃ l ∈ S n, μ ∈ truncateAtLevel (clampedGrade n) l
        · obtain ⟨l, hl, hm⟩ := e
          rw [hit n hl hm]
          obtain ⟨_, _, _, h1, hp⟩ := (w n).par l hl
          exact hC' _ ⟨h1, hm.1.trans (hm.2.trans_le hp)⟩
        · rw [zero n (by simpa using e)]
          exact zero_le
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [NNReal.coe_le_coe.2 a, NNReal.coe_le_coe.2 b]
    · filter_upwards [ae_not_mem_countable_log_measure (p := p)
        (countable_range fun q : ℕ × ℕ ↦ R q.1 ^ q.2)] with μ hμ
      have t : Tendsto (fun n ↦ f n μ) atTop (𝓝 (U.indicator g μ)) := by
        by_cases hμU : μ ∈ U
        · rw [indicator_of_mem hμU, Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨δ, hδ, ball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hμU)
            (hg.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g μ) hε)))
          have small : Tendsto (fun n ↦ clampedGrade n * μ) atTop (𝓝 0) := by
            simpa using t0.mul_const μ
          filter_upwards [small.eventually_lt_const hδ] with n hn
          let η := clampedGrade n
          have ep := (hU' hμU).2
          obtain ⟨r1, r2⟩ := ratio n
          obtain ⟨k, a, b⟩ := exists_nat_pow_near (hU' hμU).1.le r1
          let r := R n
          have len : r ^ (k + 1) - r ^ k ≤ η * μ := by
            rw [pow_succ]
            dsimp [r, R, η]
            nlinarith [pow_pos (zero_lt_one.trans r1) k]
          have D {x} (hx : r ^ k ≤ x) (hy : x ≤ r ^ (k + 1)) : dist x μ ≤ η * μ := by
            rw [Real.dist_eq, abs_le]
            constructor <;> linarith only [a, b.le, hx, hy, len]
          have hk : k < projectiveGridSize p η := by
            rw [projectiveGridSize, Nat.lt_ceil, lt_div_iff₀ (sub_pos.2 r1)]
            linarith only [one_add_mul_sub_le_pow (a := r) (by linarith [show 1 < r from r1]) k, ep, a]
          have hsub : truncateAtLevel η (c n k) ⊆ U := by
            rw [win n k]
            exact fun x hx ↦ (ball ((D hx.1.le hx.2.le).trans_lt hn)).1
          have hm : μ ∈ truncateAtLevel η (c n k) := by
            rw [win n k]
            exact ⟨a.lt_of_ne fun e ↦ hμ ⟨(n, k), e⟩, b⟩
          rw [hit n (exists_sequence_variance_center.2 ⟨⟨k, hk, rfl⟩, hsub⟩) hm, (endpoints n k).1]
          exact (ball ((D le_rfl (a.trans b.le)).trans_lt hn)).2
        · simp [fun n ↦ zero n fun l hl h ↦ hμU ((exists_sequence_variance_center.1 hl).2 h), hμU]
      simpa using ((NNReal.tendsto_coe.2 t).const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2
  obtain ⟨n, h1, h2⟩ := ((t0.eventually_lt_const hε).and (T.eventually_lt_const hε)).exists
  exact ⟨clampedGrade n, _, h1, w n, fun _ hl ↦ (exists_sequence_variance_center.1 hl).2, h2⟩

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
theorem IsSupportedDigitWeight.inducedConstruction : IsSupportedDigitWeight p 0 := ⟨WeightedDigitAssembly.isDigitWeight_zero, fun _ _ ↦ rfl⟩
theorem IsSupportedDigitWeight.add (h : IsSupportedDigitWeight p γ) (h' : IsSupportedDigitWeight p γ') : IsSupportedDigitWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ ↦ by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem IsSupportedDigitWeight.smul (h : IsSupportedDigitWeight p γ) (c : ℝ≥0) : IsSupportedDigitWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ ↦ by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.subtractProfiles (h : IsSupportedDigitWeight p γ) (h' : Measurable γ') : IsSupportedDigitWeight p (γ - γ') :=
  ⟨h.1.subtractProfiles h', fun μ hμ ↦ by simp [h.2 μ hμ]⟩
theorem IsSupportedDigitWeight.joinVal {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsSupportedDigitWeight p (f i)) :
    IsSupportedDigitWeight p (∑ i ∈ s, f i) :=
  ⟨WeightedDigitAssembly.is_digit_weight_finset_sum fun i hi ↦ (h i hi).1, fun μ hμ ↦ by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ (h i hi).2 μ hμ⟩
theorem is_supported_digit_weight_open_indicator : IsSupportedDigitWeight p (openDigitIntervalIndicator p) :=
  ⟨WeightedDigitAssembly.isDigitWeight_one.nonneg_memLp_indicator measurableSet_Ioo,
    fun _ h ↦ Set.indicator_of_notMem h _⟩
theorem is_supported_digit_weight_window (h : truncateAtLevel η l ⊆ openDigitInterval p) : IsSupportedDigitWeight p (windowIndicator η l) :=
  ⟨isDigitWeight_windowIndicator η l, fun _ e ↦ Set.indicator_of_notMem (fun hx ↦ e (h hx)) _⟩
theorem digit_weight_dist_sq_eq_pairings (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    digitWeightDistSq p γ γ' = digitWeightPairing p γ γ + digitWeightPairing p γ' γ' - 2 * digitWeightPairing p γ γ' :=
  IsDigitWeight.quantile_linear_comb_normSq log_measure_compl_interval h h'
theorem digit_weight_pairing_add_right (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' := by
  have I {f} (hf : IsDigitWeight p f) := (hδ.mul hf).integrable_of_moment_or_weight log_measure_compl_interval
  simpa [digitWeightPairing, Pi.add_apply, mul_add] using integral_add (I h) (I h')
/-- An interval within the prime digit bounds with upper endpoint less than six fifths of its lower endpoint is a flat window. -/
theorem exists_flat_window_of_short_interval (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, FlatLocus p η l ∧ lo η l = a ∧ windowUpperEndpoint η l = b := by
  let η := 4 * (b - a) / (2 * a + b)
  let l := (2 * a + b) / 3
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo η l = a := by grind [lo]
  have e2 : windowUpperEndpoint η l = b := by grind [windowUpperEndpoint]
  exact ⟨η, l, ⟨hp, div_pos (by linarith) hs, (div_lt_iff₀ hs).2 (by linarith), e1 ▸ ha, e2 ▸ hb⟩, e1, e2⟩
/-- Every supported digit weight at a prime at least seven admits a finite weighted window approximation with arbitrarily small squared error. -/
theorem exists_window_sum_approx_digit_weight (hp : 7 ≤ p) (h : IsSupportedDigitWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, FlatLocus p (η i) (l i) ∧ truncateAtLevel (η i) (l i) ⊆ openDigitInterval p) ∧
      digitWeightDistSq p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  have I {f} (hf : IsDigitWeight p f) := hf.profile_value_bound (log_measure_compl_interval (p := p))
  have hL := I h.1
  have hL' := hL
  rw [← ENNReal.ofReal_ofNat] at hL'
  obtain ⟨f, hf, hm⟩ := hL'.exists_boundedContinuous_integral_rpow_sub_le two_pos (show 0 < ε / 4 by positivity)
  let g μ := (f μ).toNNReal
  have cg := continuous_real_toNNReal.comp f.continuous
  have hg : IsDigitWeight p g :=
    ⟨cg.measurable, (isCompact_Icc.bddAbove_image cg.continuousOn).mono (Set.image_mono Set.Ico_subset_Icc_self)⟩
  have hApprox : digitWeightDistSq p γ ((openDigitInterval p).indicator g) ≤ ε / 4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hL.sub (by simpa using hm)).integrable_sq (ae_of_all _ fun μ ↦ ?_)).trans (by simpa using hf)
    by_cases hμ : μ ∈ openDigitInterval p
    · simpa [g, hμ, sq_le_sq, NNReal.dist_eq, Real.dist_eq] using Real.lipschitzWith_toNNReal.dist_le_mul (γ μ : ℝ) (f μ)
    · simp [hμ, h.2 μ hμ, sq_nonneg]
  obtain ⟨η, Λ, -, hW, hsub, hExtensionProperty⟩ :=
    exists_common_cell_realization hp isOpen_Ioo subset_rfl cg hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ ↦ η, fun i ↦ e i, fun i ↦ g (lo η (e i)),
    fun i ↦ ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  let a := (openDigitInterval p).indicator g
  let f l := g (lo η l) • windowIndicator η l
  let b := ∑ l ∈ Λ, f l
  have hs :=
    (e.sum_comp fun i ↦ f i).trans (Finset.sum_coe_sort Λ f)
  change digitWeightDistSq p a b < _ at hExtensionProperty
  change digitWeightDistSq p γ (∑ i, f (e i)) < _
  rw [hs]
  have ha := I (f := a) (hg.nonneg_memLp_indicator measurableSet_Ioo)
  have hb : MemLp (fun μ ↦ (b μ : ℝ)) 2 (logDigitMeasure p) :=
    I (WeightedDigitAssembly.is_digit_weight_finset_sum fun l _ ↦ (isDigitWeight_windowIndicator η l).smul (g (lo η l)))
  suffices digitWeightDistSq p γ b ≤ 2 * digitWeightDistSq p γ a + 2 * digitWeightDistSq p a b by linarith
  have u := (hL.sub ha).integrable_sq.const_mul 2
  have v := (ha.sub hb).integrable_sq.const_mul 2
  simp only [digitWeightDistSq, ← integral_const_mul]
  erw [← integral_add u v]
  refine integral_mono (hL.sub hb).integrable_sq (u.add v) fun μ ↦ ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * a μ + b μ)]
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

variable {x x' : (DigitSampleSpace → Γ) → W.M.F} {y y' : (DigitSampleSpace → Δ) → W.M.F}
section
variable [AddCommGroup Γ]
theorem lim_le_of_rel_tendsto_zero {xs : ℕ → (DigitSampleSpace → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsLocallyUniform E → Tendsto (fun n ↦ xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE ↦ by
  have t {D} (u : IsLocallyUniform D) :=
    DigitRealizationLemmas.tendsto_box (lim D u) (tendsto_const_nhds (x := x' E'))
  exact tendsto_nhds_unique ((t (hE.joint_uniform_add_fiberwise id).joint_uniform_fst).congr
    fun n ↦ h n E E' hE) (t hE.joint_uniform_fst)

theorem family_le_of_smul_le {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E ↦ c • x E) fun E ↦ c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem family_le_congr_right_uniform {x'' : (DigitSampleSpace → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, IsLocallyUniform E → x' E = x'' E) : Le x x'' :=
  fun E E' hE ↦ e E' hE.snd ▸ h E E' hE

variable [AddCommGroup Δ]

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
  have a := u.joint_uniform_fst
  have b := u.snd
  exact (box_product_identities_of_indep i (hx.replication_bound A a)
    (hy.replication_bound B b) (pair_box_nonpositive_on_fixed hx hy u)
    ((hx.eqv.idempotent_fixes_image a).mono (determined_by_pair_left _ _))
    ((hy.eqv.idempotent_fixes_image b).mono (determined_by_pair_right _ _))
    ((hx'.idempotent_fixes_image u'.joint_uniform_fst).mono (determined_by_pair_left _ _))
    ((hy'.idempotent_fixes_image u'.snd).mono (determined_by_pair_right _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
omit [Fintype Γ] [W.IsDense] in
theorem proj_sheared_pair_eq_proj_pair (A A' : DigitSampleSpace → Γ) (u : W.M.F) :
    projFixedOverVariable (commonRefinement (fun ω ↦ A ω + A' ω) A') u = projFixedOverVariable (commonRefinement A A') u := proj_over_eq_of_mutual_determination (fun _ _ e ↦ by simp_all) (fun _ _ e ↦ by grind) u

end
section
variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def rescaledDigitWeight {Γ : Type} [AddCommGroup Γ] (f : Γ →+ Γ) : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.1 + f c.2, c.2)
  invFun c := (c.1 - f c.2, c.2)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := by simp [add_add_add_comm]

omit [AddCommGroup Γ] in
theorem regular_filtration_nnreal_smul {x : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (c : ℝ≥0) : IsEquivariantReplicationFamily fun E ↦ c • x E :=
  FiniteDigitModels.regular_filtration_nnreal_smul hx c

variable [W.IsDense] {x y : (DigitSampleSpace → Γ) → W.M.F}
/-- Shifted projection preserves the family order under the equivariance and replication hypotheses. -/
theorem shifted_projection_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (c : ℝ≥0) (hx' : IsEquivariantReplicationFamily (shiftedProjection W c x))
    (hy' : IsEquivariantReplicationFamily (shiftedProjection W c y)) (h : Le x y) : Le (shiftedProjection W c x) (shiftedProjection W c y) := fun E V h ↦ by
  have F := regular_filtration_nnreal_smul partitionFiltration_is_equivariant_family (W := W) (Γ := Γ) c
  let z (u : (DigitSampleSpace → Γ) → W.M.F) (A A' : DigitSampleSpace → Γ) :=
    u A' ⊞₂ c • kernelPartitionFiltration W fun ω ↦ A ω + A' ω
  have key {E E' V V' : DigitSampleSpace → Γ}
      (h : IsLocallyUniform (commonRefinement (commonRefinement E E') (commonRefinement V V'))) :
      projFixedOverVariable (commonRefinement E V) (z x E E' ⊞₂ z y V V') =
        shiftedProjection W c x E ⊞₂ shiftedProjection W c y V := by
    have part {A A' : DigitSampleSpace → Γ} {z : (DigitSampleSpace → Γ) → W.M.F}
        (hz : IsEquivariantReplicationFamily z) (u : IsLocallyUniform (commonRefinement A A')) :=
      have t := (u.joint_uniform_add_fiberwise id).swap
      And.intro (pair_box_nonpositive_on_fixed hz F t)
        ((FiniteDigitModels.product_filtration_fixed_by_pair hz.eqv F.eqv t).mono (determined_by_of_comp (fun c : Γ × Γ ↦ (c.2, c.1 + c.2)) (commonRefinement A A')))
    obtain ⟨a, fa⟩ := part hx h.joint_uniform_fst
    have e₁ := shiftedProjection_eq_of_joint_uniform hx.eqv c h.joint_uniform_fst
    have e₂ := shiftedProjection_eq_of_joint_uniform hy.eqv c h.snd
    simpa [z, ← e₁, ← e₂, (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hy'.replication_bound V h.snd.joint_uniform_fst)]
      using dist_proj_joint_box_le_of_indep h.indep_generated_of_disjoint_supports (determined_by_pair_left E E')
        (determined_by_pair_left V V') fa (part hy h.snd).2 a (e₁ ▸ hx'.replication_bound E h.joint_uniform_fst.joint_uniform_fst)
  obtain ⟨B, hB, ind⟩ := exists_uniform_indep_of_local (Γ × Γ) h.1
  have all := (locally_uniform_pair_iff.2 ⟨h, hB, ind.symm⟩).comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm ..))
  let e : Γ × Γ ≃+ Γ × Γ := (rescaledDigitWeight (AddMonoidHom.id Γ)).trans AddEquiv.prodComm
  have step := DigitCombination.digit_le_comp_uniform_additive
    (FiniteDigitModels.product_filtration_mono hx hy F.eqv F.eqv ‹Le x y› (partitionFiltration_le_self.smul c))
    (equal_fiber_sizes_of_equiv e.toEquiv) e.map_add _ _ all
  exact (key (all.joint_uniform_add_fiberwise id)).symm.trans
    ((proj_sheared_pair_eq_proj_pair E V _).trans ((congrArg (projFixedOverVariable (commonRefinement E V)) step).trans (key all)))

end
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem fourier_kernel_fixed_over_variable {Z : DigitSampleSpace → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, IsFixedOverVariable Z (y v)) (s) : IsFixedOverVariable Z (realPlaceFourierKernel p C y s) :=
  (is_fiber_cone_variable_fixed Z).fib C y s hy

def proj_plane_conv_norm_sq_le (x y : PrimePowerFiltration W n) (s : OnePoint (ZMod p)) (E : DigitSampleSpace → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  indexedStep x y (fun ω ↦ (E ω).1) (fun ω ↦ (E ω).2) s

theorem exists_coprime_representative (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : PrimePowerFiltration W n, proj_plane_conv_norm_sq_le x y s = fun E ↦ FiniteDigitModels.subspaceTensorBox x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ ↦ rfl⟩
  | coe t => exact ⟨rescaledDigitWeight (AddMonoidHom.mulLeft (t.val : ZMod (p ^ n))), fun _ _ ↦ rfl⟩

variable {x y x' y' : PrimePowerFiltration W n}
theorem indexed_pair_eqv (hx : Eqv x) (hy : Eqv y) (s) : Eqv (proj_plane_conv_norm_sq_le x y s) := fun g E hE ↦ by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  have u := hE.comp (equal_fiber_sizes_of_equiv e.toEquiv)
  simp only [FiniteDigitModels.subspaceTensorBox, smul_box_eq]
  exact congrArg₂ box (hx g _ u.joint_uniform_fst) (hy g _ u.snd)

variable [W.IsDense]
theorem indexed_pair_nonpositive_on_fixed (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (s) {E} (hE : IsLocallyUniform E) : IsNonpositiveOnFixedPoints (proj_plane_conv_norm_sq_le x y s E) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  rw [he]
  exact pair_box_nonpositive_on_fixed hx hy (hE.comp (equal_fiber_sizes_of_equiv e.toEquiv))

theorem indexed_pair_mono (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s) := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  simp only [he]
  refine DigitCombination.digit_le_comp_uniform_additive (fun E E' h ↦ ?_)
    (equal_fiber_sizes_of_equiv e.toEquiv) e.map_add
  have all := h.comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm ..))
  obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 all
  simp only [FiniteDigitModels.subspaceTensorBox, Function.comp_def]
  erw [pair_input_box_exchange hx hy hx' hy' (h.joint_uniform_add_fiberwise id), h₁ _ _ a, h₂ _ _ b,
    pair_input_box_exchange hx hy hx' hy' h]

open FiniteDigitModels in
theorem left_le_of_indexed_pair_le (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hx' : Eqv x') (hy' : IsEquivariantReplicationFamily y') {s}
    (h : Le (proj_plane_conv_norm_sq_le x y s) (proj_plane_conv_norm_sq_le x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := exists_coprime_representative (W := W) n s
  simp only [he] at h
  have hh := DigitCombination.digit_le_comp_uniform_additive h (equal_fiber_sizes_of_equiv e.symm.toEquiv) e.symm.map_add
  simp only [Function.comp_def, AddEquiv.apply_symm_apply] at hh
  intro A A' hA
  obtain ⟨F, hF, i⟩ := exists_uniform_indep_of_local (ZMod (p ^ n) × ZMod (p ^ n)) hA.1
  have u :=
    (locally_uniform_pair_iff.2 ⟨hA, hF, i.symm⟩).comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm ..))
  have proj {A A' B B' : DigitSampleSpace → ZMod (p ^ n)}
      (h : IsLocallyUniform (commonRefinement (commonRefinement A B) (commonRefinement A' B'))) :
      projFixedOverVariable (commonRefinement A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
    have all := h.comp (equal_fiber_sizes_of_equiv (Equiv.prodProdProdComm ..))
    obtain ⟨u, u', i⟩ := locally_uniform_pair_iff.1 all
    have fixed := product_filtration_fixed_by_pair hx.eqv hx' u
    rw [pair_input_box_exchange hx hy hx' hy'.eqv h, cone_box_comm, proj_box_eq_proj_right_of_indep i.symm (fun _ _ e ↦ e)
      (pair_box_nonpositive_on_fixed hy hy' u') (product_filtration_fixed_by_pair hy.eqv hy'.eqv u') fixed,
      HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed fixed]
  have e := congrArg (projFixedOverVariable (commonRefinement (fun ω ↦ A ω + A' ω) A')) (hh _ _ u)
  simp [subspaceTensorBox, Function.comp_def] at e
  erw [proj (u.joint_uniform_add_fiberwise id), proj_sheared_pair_eq_proj_pair,
    proj u] at e
  exact e

/-- Compatible comparisons of the source families induce the order on the resulting filtrations. -/
theorem le_of_compatible_comparison [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (DigitSampleSpace → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', IsLocallyUniform (commonRefinement E E') →
      realPlaceFourierKernel p C (fun v ↦ X v E ⊞₂ Y v E') s = realPlaceFourierKernel p C (fun v ↦ X v E) s ⊞₂ realPlaceFourierKernel p C (fun v ↦ Y v E') s)
    {Φ Ψ : (DigitSampleSpace → Γ) → W.M.F} (baseSectionNormSq : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Φ E)) (hTargetNonpositiveOnFixed : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (Ψ E))
    (hSourceKernelRestriction : ∀ E, IsLocallyUniform E → IsNonpositiveOnFixedPoints (realPlaceFourierKernel p C (fun v ↦ X v E) s) ∧ restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v ↦ X v E) s) = Φ E)
    (hDifferenceCompatibleWithTest : ∀ E, IsLocallyUniform E → restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v ↦ Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key A B (h : IsLocallyUniform (commonRefinement A B)) :
      restrictToDigitInterval W θ (realPlaceFourierKernel p C (fun v ↦ X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    have u := h.joint_uniform_fst
    have v := h.snd
    obtain ⟨n, e⟩ := hSourceKernelRestriction A u
    have sq := dist_restrict_box_le_split_error u h.indep_generated_of_disjoint_supports
      (fourier_kernel_fixed_over_variable (C := C) (fun i _ ↦ (hX i).idempotent_fixes_image u) s)
      (fourier_kernel_fixed_over_variable (C := C) (fun i _ ↦ (hY i).idempotent_fixes_image v) s)
      θ n (e ▸ baseSectionNormSq A u)
    simpa [← add A B h, e, hDifferenceCompatibleWithTest B v,
      (nonpositive_on_fixed_iff_proj_eq_zero _).1 (hTargetNonpositiveOnFixed B v)] using sq
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω ↦ E ω + E' ω) E' (hE.joint_uniform_add_fiberwise id)]
  simp [fun v ↦ le v E E' hE]

end Shukta.DigitFiltrationSynthesis.PairedFiltrationComparison
namespace Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
open MetricCone CompleteCAT0Space DigitFiltrations DigitFiltrations.FiniteDigitModels
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {η l η' l' : ℝ} {D : SingleDigitFiltrationSystem W} {G : PrimePowerFiltration W j}
variable {mainLineWeight otherLineWeight : ℝ → ℝ≥0} {S : Set ℝ}

def gradedWindowPair (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (a b : PrimePowerCoordinateModule p j) : O.T.N.F :=
  FiniteDigitModels.gradedWindowPair O a b (windowUpperNNReal η' l') (windowBump η' l')
def windowPairModel (D : SingleDigitFiltrationSystem W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  FiniteDigitModels.windowPairModel D η l j (windowUpperNNReal η' l') (windowBump η' l')
variable [W.IsDense]
variable (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG
variable {O} {u Φ : W.M.F}
-- @[keep_shukta_api]
theorem projectiveConvolution (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ ↦ l'.toNNReal) x) {g : PrimePowerFinitaryAut p j} (hg : Base g) :
    FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) (realPlaceFourierKernel p (projectiveTestNodes p)
      (indexedStep x (fun E ↦ l'.toNNReal • G.up (j + 1) E) (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1)))
        (6 : ZMod p)) :=
  FiniteDigitModels.projectiveConvolution h hG hb hS hx hg
structure ConfigurationConvergence (O : SuccessorFiltrationRealization D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  mem_coordinate_matched_closure : Φ ∈ coordinateMatchedClosure G 1 {0, 1} (windowUpperNNReal η' l')
  gradedTarget : O.gradedTarget Φ = gradedWindowPair O η' l' (residueBasisVector 0) (residueBasisVector 1)
  on : IsFixedOffCoordinates (evenCoordinatePairSupport p j 0 1) Φ
  tendsto_of_approximation : IsReductionCompatible (evenPairTruncationSum W j) Φ (windowPairModel D η l j η' l')
  cut : IsFixedOverVariable (evenResiduePair p j 0 1) Φ → restrictToDigitInterval W (thetaSeries η' l') u = Φ
variable (h' : DigitFiltrations.FlatLocus p η' l')
include h'
-- @[keep_shukta_api]
theorem exists_limit_of_valuation_cauchy (hb : IsThreePointConvolutionSplit p η' l' mainLineWeight otherLineWeight) (hS : MeasurableSet S) (hA : truncateAtLevel η' l' ⊆ S)
    (hu : FiniteGradedFamilyFiltration O (recoverAtThreePoints p l') (S.indicator mainLineWeight) (S.indicator otherLineWeight) u) : ∃ Φ, ConfigurationConvergence O η' l' u Φ := (FiniteDigitModels.exists_limit_of_valuation_cauchy h hG h' hb hS hA hu).imp
    fun _ ⟨mc, gt, on, approx, cut⟩ ↦ ⟨mc, gt, on, approx, cut⟩
end Shukta.DigitFiltrationSynthesis.CrossWindowConvolution
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l η' l' : ℝ} {G : PrimePowerFiltration W j}

-- @[keep_shukta_api]
/-- A constant successor lift on a containing set yields a bump lift for another flat window by restricting its projective test convolution. -/
theorem exists_cross_window_bump_lift [W.IsDense] (O : SuccessorFiltrationRealization D η l G) (h : DigitFiltrations.FlatLocus p η l)
    (hG : IsDiscriminantCoprimePrime D η l j G) (h' : DigitFiltrations.FlatLocus p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : truncateAtLevel η' l' ⊆ S) {x : PrimePowerFiltration W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ ↦ l'.toNNReal) x) :
    ∃ q, O.Lift (windowUpperNNReal η' l') (windowBump η' l') q ∧ ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
      restrictToDigitInterval W (thetaSeries η' l')
              (realPlaceFourierKernel p (projectiveTestNodes p) (indexedStep x (fun E ↦ l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        indexedStep q (fun E ↦ windowUpperNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) :=
  FiniteDigitModels.exists_bump_lift_shared O h hG h' hS hA hx

end Shukta.DigitFiltrationSynthesis
end
end
end
end
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section

section
namespace Shukta

-- @[keep_shukta_api]
/-- Real-indexed family of equivalence relations on a product configuration space. -/
abbrev PartitionFiltration2 (N : Type) [AlphabetFamily N] : Type := IndexedPartitionFiltration N

namespace PartitionFiltration2
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

-- @[keep_shukta_api]
/-- Partition obtained by joining a filtration step with the coordinate partition of a finite index set. -/
def truncateToFinset (x : PartitionFiltration2 N) (I : Finset N) (t : ℝ) : ConstraintTerm N := x t ⊔ coordPartition I

-- @[keep_shukta_api]
/-- A monotone, left-constant, finite-range partition filtration supported on a finite index set (fields `mono`, `finite`,
`left`, `low`, `high`, `pos`, `neg`). -/
abbrev IsSupportedFiltration (x : PartitionFiltration2 N) (I : Finset N) : Prop := IndexedPartitionFiltration.IsSupportedFiltration x I

-- @[keep_shukta_api]
/-- A partition filtration supported on some finite index set. -/
def HasFiniteSupport2 (x : PartitionFiltration2 N) : Prop := ∃ I, x.IsSupportedFiltration I

end PartitionFiltration2

namespace DigitFiltrations
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type}

-- @[keep_shukta_api]
/-- The unit filtration of the kernel partition of a random variable. -/
def partitionFiltration2 (Z : DigitSampleSpace → Γ) : W.M.F := kernelPartitionFiltration W Z

-- @[keep_shukta_api]
/-- Every step of the filtration lies in the closure generated by the generating filtration steps. -/
def HasGeneratedFiltrationSteps (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.generatedSubspaceClosure W.generatingFiltrationSteps Unit

-- @[keep_shukta_api]
/-- The filtration has generated steps and is fixed over the given variable. -/
def IsGeneratedAndVariableFixed {Γ : Type} (Z : DigitSampleSpace → Γ) (y : W.M.F) : Prop :=
  HasGeneratedFiltrationSteps W y ∧ IsFixedOverVariable Z y

end DigitFiltrations

namespace DigitFiltrations.DigitIntervalProjection

-- @[keep_shukta_api]
theorem joint_coords_factors_through_union (I J : Finset RichIndex) :
    IsDeterminedBy (commonRefinement (restrictDigitCoordinates I) (restrictDigitCoordinates J)) (restrictDigitCoordinates (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

end DigitFiltrations.DigitIntervalProjection

namespace DigitFiltrations.StabilizerProjection2
variable {Γ Δ Θ : Type}

-- @[keep_shukta_api]
theorem joint_coords_factors_through_union {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Z'' : DigitSampleSpace → Θ}
    (h : IsDeterminedBy Z Z'') (h' : IsDeterminedBy Z' Z'') : IsDeterminedBy (commonRefinement Z Z') Z'' :=
  fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)

-- @[keep_shukta_api]
theorem exists_factor_of_constant_on_fibers [Nonempty Γ] {f : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (h : IsDeterminedBy f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩

end DigitFiltrations.StabilizerProjection2

namespace DigitFiltrations
open MetricCone

-- @[keep_shukta_api]
/-- The digit-valued linear combination `E₁ + s • E₂`. -/
def digitConeSpan {m : ℕ} (E₁ E₂ : DigitSampleSpace → ZMod m) (s : ℤ) : DigitSampleSpace → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω

-- @[keep_shukta_api]
/-- Interpolates two cone points by the weights `1 - α` and `α`. -/
def boxInterpolate {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

-- @[keep_shukta_api]
/-- The contracted cutoff `l (2 - η / 2)` of a window. -/
def contractedWindowCutoff (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

end DigitFiltrations
end Shukta
end

section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space StabilizerProjection2 DigitProbabilityLemmas
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ Δ : Type}

namespace EntropyProjection
section ProjectiveNodeBounds
variable {m : ℕ} [NeZero m] {E₁ E₂ : DigitSampleSpace → ZMod m}

-- @[keep_shukta_api]
omit [NeZero m] in
theorem determined_by_digit_cone_span {Z : DigitSampleSpace → Δ} (h₁ : IsDeterminedBy E₁ Z) (h₂ : IsDeterminedBy E₂ Z) (s : ℤ) :
    IsDeterminedBy (digitConeSpan E₁ E₂ s) Z := fun ω ω' h => by simp only [digitConeSpan, h₁ ω ω' h, h₂ ω ω' h]

-- @[keep_shukta_api]
theorem valuation_contraction_comparison2 (h : IsLocallyUniform (commonRefinement E₁ E₂)) (s : ℤ) :
    IsLocallyUniform (commonRefinement (digitConeSpan E₁ E₂ s) E₂) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv h
    ⟨fun a => (a.1 + (s : ZMod m) * a.2, a.2), fun a => (a.1 - (s : ZMod m) * a.2, a.2), fun a => by simp, fun a => by simp⟩

-- @[keep_shukta_api]
omit [NeZero m] in
theorem indep_digit_cone_span_pair {Z : DigitSampleSpace → Δ} (h : Indep (commonRefinement E₁ E₂) Z) (s : ℤ) :
    Indep (commonRefinement (digitConeSpan E₁ E₂ s) E₂) Z :=
  h.mono (joint_coords_factors_through_union (determined_by_digit_cone_span (determined_by_pair_left _ _) (determined_by_pair_right _ _) s)
    (determined_by_pair_right _ _)) (determined_by_refl Z)

-- @[keep_shukta_api]
omit [NeZero m] in
theorem digit_cone_span_add (V₁ V₂ : DigitSampleSpace → ZMod m) (s : ℤ) :
    digitConeSpan (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s = fun ω => digitConeSpan E₁ E₂ s ω + digitConeSpan V₁ V₂ s ω := by
  funext ω; simp only [digitConeSpan]; ring

-- @[keep_shukta_api]
omit [NeZero m] in
theorem rename_digits_digit_cone_span (g : DigitRenamingGroup) (s : ℤ) :
    renameDigits g (digitConeSpan E₁ E₂ s) = digitConeSpan (renameDigits g E₁) (renameDigits g E₂) s := rfl

end ProjectiveNodeBounds
end EntropyProjection

-- @[keep_shukta_api]
/-- The nonnegative lower endpoint `l (1 - η / 4)` of a window. -/
def windowLowerEndpointNNReal (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal

-- @[keep_shukta_api]
/-- The nonnegative upper endpoint `l (1 + η / 2)` of a window. -/
def windowUpperEndpointNNReal (η l : ℝ) : ℝ≥0 := (windowUpperEndpoint η l).toNNReal

namespace InvariantSplitWitness

-- @[keep_shukta_api]
theorem valuation_contraction_comparison2 {n : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : ℤ) :
    IsLocallyUniform (commonRefinement (digitConeSpan E₁ E₂ s) E₂) :=
  hE.joint_uniform_add_fiberwise fun e => (s : ZMod (p ^ n)) * e

end InvariantSplitWitness

namespace HasIteratedValuationContraction

-- @[keep_shukta_api]
omit [Fact p.Prime] in
theorem valuation_contraction_comparison2 [NeZero p] {n : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement E₁ E₂)) (s : ℤ) :
    IsLocallyUniform (commonRefinement (digitConeSpan E₁ E₂ s) E₂) :=
  EntropyProjection.valuation_contraction_comparison2 h s

end HasIteratedValuationContraction

namespace DigitWindowLifts

-- @[keep_shukta_api]
theorem valuation_contraction_comparison2 {m : ℕ} [NeZero m] {E₁ E₂ : DigitSampleSpace → ZMod m} (h : IsLocallyUniform (commonRefinement E₁ E₂)) (c : ℤ) :
    IsLocallyUniform (digitConeSpan E₁ E₂ c) :=
  (locally_uniform_pair_iff.1 (EntropyProjection.valuation_contraction_comparison2 h c)).1

end DigitWindowLifts

section EquivariantLimits
variable [NeZero p]

-- @[keep_shukta_api]
/-- Data of equivariant limit families: lifted level families `G`, bump families `q` and successor families `f`, with the
regularity, order, norm and convolution properties used in the prime-power window comparison. -/
structure EquivariantLimitData (W : PrimeFiberFilteredSystem p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (DigitSampleSpace → ZMod (p ^ n)) → W.M.F
  q : ℕ → (DigitSampleSpace → ZMod (p ^ n)) → W.M.F
  f : ℕ → (DigitSampleSpace → ZMod (p ^ n)) → W.M.F
  lifted_level_zero : ∀ E, IsLocallyUniform E → G 0 E = 0
  lifted_filtration_regular : ∀ j ≤ n, IsEquivariantReplicationFamily (G j)
  limit_family_le_self : ∀ j ≤ n, Le (G j) (G j)
  limit_family_neg_invariant : ∀ j ≤ n, ∀ E, IsLocallyUniform E → G j (fun ω => -E ω) = G j E
  lifted_level_congr_mod : ∀ j ≤ n, ∀ E E', IsLocallyUniform E → IsLocallyUniform E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  lifted_levels_monotone : ∀ j ≤ n, Le (G j) (partitionFiltration2 W)
  limit_norm_sq_and_gaussian_moments : ∀ j ≤ n, ∀ E, IsLocallyUniform E →
    radialNorm (G j E) ^ 2 = j * windowLogWidth η ∧ HasGaussianEvenMomentBounds (G j E)
  splice_regular_and_order_bounds : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, IsEquivariantReplicationFamily fun E => boxInterpolate α (G j E) (G (j + 1) E)
  interpolated_family_le_partition : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => boxInterpolate α (G j E) (G (j + 1) E)) (partitionFiltration2 W)
  interpolation_moments_and_dist_sq : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, IsLocallyUniform E →
    HasGaussianEvenMomentBounds (boxInterpolate α (G j E) (G (j + 1) E)) ∧
    radialNorm (boxInterpolate α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * windowLogWidth η ∧
    dist (boxInterpolate α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowLogWidth η
  bump_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (q j)
  bump_filtration_le_scaled_partition : ∀ j < n, Le (q j) fun E => windowUpperEndpointNNReal η lam • partitionFiltration2 W E
  bump_filtration_norm_le : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (q j E) ≤ 2 * lam * √(n + 1)
  successor_filtration_regular : ∀ j < n, IsEquivariantReplicationFamily (f j)
  final_family_le_partition : ∀ j < n, Le (f j) (partitionFiltration2 W)
  prepend_digit_norm_sq : ∀ j < n, ∀ E, IsLocallyUniform E → radialNorm (f j E) ^ 2 = Real.log p + j * windowLogWidth η
  quotient_box_gaussian_moments : ∀ j < n, ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
    HasGaussianEvenMomentBounds (q j E₁ ⊞₂ windowUpperEndpointNNReal η lam • G j E₂)
  quotient_box_eq_of_congruent_slopes : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), IsLocallyUniform (commonRefinement E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (digitConeSpan E₁ E₂ s) ⊞₂ windowUpperEndpointNNReal η lam • G j E₂ = q j (digitConeSpan E₁ E₂ s') ⊞₂ windowUpperEndpointNNReal η lam • G j E₂
  triple_conv_restriction_and_split : ∀ j < n, ∀ (r : (DigitSampleSpace → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, IsLocallyUniform (commonRefinement E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (digitConeSpan E₁ E₂ (standardTripleLabels v)) ⊞₂ lam.toNNReal • G j E₂
    let u := integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) x 6
    IsNonpositiveOnFixedPoints u ∧
    restrictToDigitInterval W (contractedWindowCutoff η lam) u = q j (digitConeSpan E₁ E₂ 6) ⊞₂ windowUpperEndpointNNReal η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : DigitSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (commonRefinement E₁ E₂) Z → (∀ v, IsFixedOverVariable Z (y v)) →
      integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) (fun v => x v ⊞₂ y v) 6 =
        u ⊞₂ integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) y 6
  shifted_projection_dist_sq_le_inv : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, IsLocallyUniform E →
    IsNonpositiveOnFixedPoints (shiftedProjection W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (shiftedProjection W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  project_shifted_partition_box : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', IsLocallyUniform (commonRefinement E E') →
    projFixedOverVariable E (lam.toNNReal • partitionFiltration2 W (digitConeSpan E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  interpolated_projective_conv_estimate : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (windowLogWidth η) / k ≤ α → α ≤ 1 →
    IsLocallyUniform (commonRefinement E₁ E₂) →
    let x := fun v : Fin k =>
      windowLowerEndpointNNReal η lam • (boxInterpolate α (G j (digitConeSpan E₁ E₂ (c v))) (G (j + 1) (digitConeSpan E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * radialNorm (x v)) ^ 2 - radialNorm (integerNodeProjectiveConv p c x s) ^ 2 ≤ 2 * k * lo η lam * (windowUpperEndpoint η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * windowLowerEndpointNNReal η lam)⁻¹ • integerNodeProjectiveConv p c x s)
      (boxInterpolate (α - 1 / k) (G j (digitConeSpan E₁ E₂ s)) (G (j + 1) (digitConeSpan E₁ E₂ s)) ⊞₂
        boxInterpolate (1 / k) (G j E₂) (G (j + 1) E₂)) ≤ η * √(2 * windowLogWidth η) / k
  quotient_projective_conv_dist_le : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → IsLocallyUniform (commonRefinement E₁ E₂) →
    dist (integerNodeProjectiveConv p c (fun v => q j (digitConeSpan E₁ E₂ (c v)) ⊞₂ windowUpperEndpointNNReal η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (digitConeSpan E₁ E₂ s) ⊞₂ windowUpperEndpointNNReal η lam • G j E₂)) ≤ 7 * lam * √(windowLogWidth η)

-- @[keep_shukta_api]
/-- The interpolation between consecutive lifted levels of equivariant limit data. -/
def EquivariantLimitData.interpolateSuccessorFiltration {W : PrimeFiberFilteredSystem p} {n : ℕ} {lam η : ℝ} (T : EquivariantLimitData W n lam η)
    (j : ℕ) (α : ℝ) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F := boxInterpolate α (T.G j E) (T.G (j + 1) E)

-- @[keep_shukta_api]
theorem DigitWindowLifts.interpolate_successor_filtration_one {W : PrimeFiberFilteredSystem p} {n : ℕ} {lam η : ℝ} {T : EquivariantLimitData W n lam η}
    (j : ℕ) : T.interpolateSuccessorFiltration j 1 = T.G (j + 1) := by
  funext E; simp [EquivariantLimitData.interpolateSuccessorFiltration, boxInterpolate]

-- @[keep_shukta_api]
theorem EntropyProjection.successor_or_next_level_regular {n : ℕ} {lam η : ℝ} {T : EquivariantLimitData W n lam η} {j : ℕ} (hj : j < n)
    {r : (DigitSampleSpace → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    IsEquivariantReplicationFamily r ∧ Le r (partitionFiltration2 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.successor_filtration_regular j hj, T.final_family_le_partition j hj⟩,
    ⟨T.lifted_filtration_regular (j + 1) hj, T.lifted_levels_monotone (j + 1) hj⟩]

end EquivariantLimits

-- @[keep_shukta_api]
theorem EntropyProjection.stabilizer_fixed_smul {K : Type} [Field K] {W : FilteredSubspaceSystem K} {Z : DigitSampleSpace → Γ} {x : W.M.F}
    (hx : IsFixedOverVariable Z x) (c : ℝ≥0) : IsFixedOverVariable Z (c • x) :=
  (fixed_over_variable_is_closed_cone Z).1.smul c _ hx

end Shukta.DigitFiltrations
end

section
namespace Shukta.DigitFiltrations.IsQuadraticallyExposed
variable {p : ℕ} [Fact p.Prime]

-- @[keep_shukta_api]
/-- Summing a constant over the projective line over `ZMod p` multiplies it by `p + 1`. -/
theorem sum_const_eq_card_mul (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [standard_triple_card]

end Shukta.DigitFiltrations.IsQuadraticallyExposed

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

section IntegerProjectiveNodes
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

-- @[keep_shukta_api]
open Classical in
/-- Integer-node convolution is projective convolution over the image of the integer labels, with the node filtrations
read off along the labels. -/
theorem integer_node_conv_eq_projective_conv (z : Fin k → M.F) (s : ℤ) :
    integerNodeProjectiveConv p c z s = projectiveConv p (Finset.univ.image fun i ↦ ((c i : K) : OnePoint K))
      (fun v ↦ if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K) :=
  rfl

-- @[keep_shukta_api]
omit [Infinite K] in
open Classical in
/-- Membership in the set of integer-labelled projective nodes. -/
theorem mem_standard_triple_iff {v : OnePoint K} :
    v ∈ (Finset.univ.image fun i ↦ ((c i : K) : OnePoint K)) ↔ ∃ i, ((c i : K) : OnePoint K) = v := by
  simp

variable (hc : Function.Injective fun i ↦ (c i : K))
include hc

omit [Infinite K] in
open Classical in
private theorem integer_node_choice_at_node (z : Fin k → M.F) (i : Fin k) :
    (if h : ∃ j, ((c j : K) : OnePoint K) = (c i : K) then z h.choose else 0) = z i := by
  split
  · exact congrArg z (hc (OnePoint.coe_injective ‹∃ _ : Fin k, _›.choose_spec))
  · simp_all

-- @[keep_shukta_api]
omit [Infinite K] in
open Classical in
/-- A sum over the integer-labelled projective nodes is the sum over the labels. -/
theorem sum_const_eq_card_mul {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ Finset.univ.image (fun i ↦ ((c i : K) : OnePoint K)), f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h ↦ hc (OnePoint.coe_injective h)

-- @[keep_shukta_api]
open Classical in
/-- Integer-node convolution agrees with projective convolution of any node family that matches the given filtrations
at the integer nodes. -/
theorem integer_node_conv_eq_of_node_agreement {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    integerNodeProjectiveConv p c z s =
      projectiveConv p (Finset.univ.image fun i ↦ ((c i : K) : OnePoint K)) w ((s : K) : OnePoint K) :=
  (integer_node_conv_eq_projective_conv p z s).trans <| projective_conv_congr_nodes p _ _ _ _ fun v hv ↦ by
    obtain ⟨i, rfl⟩ := mem_standard_triple_iff.1 hv
    rw [integer_node_choice_at_node hc, h]

-- @[keep_shukta_api]
/-- The norm of an integer-node convolution is at most the sum of the norms of its node filtrations. -/
theorem norm_integer_node_conv_le_sum (z : Fin k → M.F) (s : ℤ) :
    radialNorm (integerNodeProjectiveConv p c z s) ≤ ∑ v, radialNorm (z v) := by
  rw [integer_node_conv_eq_projective_conv p z s]
  exact (norm_projective_conv_le_sum p _ _ _).trans_eq
    (by simp only [sum_const_eq_card_mul hc, integer_node_choice_at_node hc])

-- @[keep_shukta_api]
/-- A common compatible filtration added with the same weight at every integer node contributes `k` times its weight
to the integer-node convolution. -/
theorem integer_node_conv_box_smul_common {a a' : M.F} (h : ValuedFiltration.IsOppositeFiltration a a') {y : Fin k → M.F}
    (hy : ∀ v, ValuedFiltration.IsSplitAlongFiltration a a' (y v)) (α : ℝ≥0) (s : ℤ) :
    integerNodeProjectiveConv p c (fun v ↦ y v ⊞₂ α • a) s = integerNodeProjectiveConv p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  classical
  rw [integer_node_conv_eq_of_node_agreement p hc
      (w := fun v ↦ (if h : ∃ i, ((c i : K) : OnePoint K) = v then y h.choose else 0) ⊞₂ α • a)
      (fun i ↦ by rw [integer_node_choice_at_node hc]) s,
    projective_conv_box_smul_common p _ _ _ h (fun v hv ↦ ?_) fun _ ↦ α, sum_const_eq_card_mul hc,
    ← integer_node_conv_eq_projective_conv]
  · simp
  · obtain ⟨i, rfl⟩ := mem_standard_triple_iff.1 hv
    rw [integer_node_choice_at_node hc]
    exact hy i

end IntegerProjectiveNodes

section
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ Δ : Type}

-- @[keep_shukta_api]
/-- Digit renamings commute with convolution at integer-labelled projective nodes. -/
theorem smul_integer_node_projective_conv {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i ↦ (c i : AlgebraicClosure (ZMod p))) (g : DigitRenamingGroup)
    (z : Fin k → W.M.F) (s : ℤ) :
    g • integerNodeProjectiveConv p c z s = integerNodeProjectiveConv p c (fun v ↦ g • z v) s :=
  (map_integer_node_projective_conv p hc (W.act.hom g) (W.subspace_action_preserves_rank g Unit) z s).symm

-- @[keep_shukta_api]
/-- Integer-node convolution of filtrations fixed over a variable is fixed over that variable. -/
theorem integer_node_conv_fixed_over_variable {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i ↦ (c i : AlgebraicClosure (ZMod p))) {Z : DigitSampleSpace → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, IsFixedOverVariable Z (z v)) (s : ℤ) :
    IsFixedOverVariable Z (integerNodeProjectiveConv p c z s) :=
  fun g hg ↦ (smul_integer_node_projective_conv hc g z s).trans
    (congrArg (integerNodeProjectiveConv p c · s) (funext fun v ↦ hz v g hg))

namespace EntropyProjection

-- @[keep_shukta_api]
/-- The digit-interval restriction of the integer-node convolution at the standard triple of labels, evaluated at `6`. -/
abbrev restrictedTripleConv (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F :=
  restrictToDigitInterval W θ (integerNodeProjectiveConv p (fun v ↦ (standardTripleLabels v : ℤ)) y 6)

end EntropyProjection

variable [W.IsDense]

-- @[keep_shukta_api]
/-- A weighted partition filtration of a locally uniform variable, independent of the variable fixing the node
filtrations, can be pulled out of an integer-node convolution with total weight `k α`. -/
theorem integer_node_conv_smul_partition_box [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i ↦ (c i : AlgebraicClosure (ZMod p))) {E : DigitSampleSpace → Γ}
    {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (hi : Indep E Z) {y : Fin k → W.M.F}
    (hy : ∀ v, IsFixedOverVariable Z (y v)) (α : ℝ≥0) (s : ℤ) :
    integerNodeProjectiveConv p c (fun v ↦ α • partitionFiltration2 W E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • partitionFiltration2 W E ⊞₂ integerNodeProjectiveConv p c y s := by
  obtain ⟨B, hB, hoff⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE hi
  have hk : ∀ v, ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) (y v) :=
    fun v ↦ DigitBlock.compatible_of_generated_away_block ((hy v).complCoordPartition hoff)
  have hswap : (fun v ↦ α • partitionFiltration2 W E ⊞₂ y v) = fun v ↦ y v ⊞₂ α • B.top W :=
    funext fun v ↦ by rw [partitionFiltration2, ← hB.top, cone_box_comm]
  rw [hswap, cone_box_comm _ (integerNodeProjectiveConv p c y s), partitionFiltration2, ← hB.top]
  exact integer_node_conv_box_smul_common p hc B.opposite_pairs hk α s

namespace EntropyProjection
variable (hp : 7 ≤ p)
include hp

-- @[keep_shukta_api]
/-- The restricted triple convolution of filtrations fixed over a local variable is fixed over that variable. -/
theorem restricted_triple_conv_fixed_over_variable {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedOverVariable Z (y v)) (θ : ℝ≥0) :
    IsFixedOverVariable Z (restrictedTripleConv θ y) :=
  restrict_fixed_by_local_variable integerNodeProjectiveConv
    (integer_node_conv_fixed_over_variable (standard_triple_labels_injective hp) hy 6) θ

-- @[keep_shukta_api]
/-- Digit renamings commute with the restricted triple convolution of filtrations fixed over a local variable. -/
theorem smul_restricted_triple_conv {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {y : Fin 3 → W.M.F}
    (hy : ∀ v, IsFixedOverVariable Z (y v)) (θ : ℝ≥0) (g : DigitRenamingGroup) :
    g • restrictedTripleConv θ y = restrictedTripleConv θ fun v ↦ g • y v := by
  rw [restrictedTripleConv, smul_restrictToDigitInterval g
    ((integer_node_conv_fixed_over_variable (standard_triple_labels_injective hp) hy 6).fixed_over_finite_digits_of_local
      integerNodeProjectiveConv), smul_integer_node_projective_conv (standard_triple_labels_injective hp)]

-- @[keep_shukta_api]
/-- The restricted triple convolution moves by at most the sum of the distances between its inputs. -/
theorem dist_restricted_triple_conv_le_sum {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F} (hy : ∀ v, IsFixedOverVariable Z (y v))
    (hy' : ∀ v, IsFixedOverVariable Z' (y' v)) (θ : ℝ≥0) :
    dist (restrictedTripleConv θ y) (restrictedTripleConv θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_restrict_le_of_finite_support
    ((integer_node_conv_fixed_over_variable (standard_triple_labels_injective hp) hy 6).fixed_over_finite_digits_of_local
      integerNodeProjectiveConv)
    ((integer_node_conv_fixed_over_variable (standard_triple_labels_injective hp) hy' 6).fixed_over_finite_digits_of_local
      hZ') θ).trans
    (integer_node_conv_dist_le_sum p (standard_triple_labels_injective hp) y y' 6)

-- @[keep_shukta_api]
/-- A digit renaming moves the restricted triple convolution by at most the total displacement of its inputs. -/
theorem dist_smul_restricted_triple_conv_le_sum {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedOverVariable Z (y v)) (θ : ℝ≥0) (g : DigitRenamingGroup) :
    dist (g • restrictedTripleConv θ y) (restrictedTripleConv θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [smul_restricted_triple_conv hp integerNodeProjectiveConv hy]
  exact dist_restricted_triple_conv_le_sum hp (integerNodeProjectiveConv.renameDigits g) integerNodeProjectiveConv
    (fun v ↦ (hy v).smul g) hy θ

end EntropyProjection

end

end Shukta.DigitFiltrations
end

section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space DigitProbabilityLemmas EntropyProjection
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Δ : Type} [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : EquivariantLimitData W n lam η}

-- @[keep_shukta_api]
/-- Renaming digits moves the restricted triple convolution of the limit data by at most the summed node displacement
plus a square-root error controlled by the invariant part of the restricted convolution. -/
theorem triple_conv_restriction_smul_dist_le (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (DigitSampleSpace → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {Z : DigitSampleSpace → Δ} (hi : Indep (commonRefinement E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedOverVariable Z (y v))
    (σ : DigitRenamingGroup) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (digitConeSpan E₁ E₂ (standardTripleLabels v)) ⊞₂ lam.toNNReal • T.G j E₂
    let cellAssignment := restrictToDigitInterval W (contractedWindowCutoff η lam) (integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) y 6)
    let Φ := T.q j (digitConeSpan E₁ E₂ 6) ⊞₂ windowUpperEndpointNNReal η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ cellAssignment)) (Φ ⊞₂ cellAssignment) ≤
      δ + 2 * √(2 * (∑ v, radialNorm (x v) + contractedWindowCutoff η lam * √(H (commonRefinement E₁ E₂))) *
        radialNorm (projGloballyFixed cellAssignment)) := by
  intro x cellAssignment Φ hδ
  obtain ⟨hN, hDecompositionEq, hsplit⟩ := T.triple_conv_restriction_and_split j hj r hr E₁ E₂ hE
  have hinj := standard_triple_labels_injective hp
  have hG := T.lifted_filtration_regular j hj.le
  have fx : ∀ v, IsFixedOverVariable (commonRefinement E₁ E₂) (x v) := fun v =>
    EntropyProjection.stabilizer_fixed_box (stabilizer_fixed_smul (((successor_or_next_level_regular hj hr).1.eqv.idempotent_fixes_image
      (locally_uniform_pair_iff.1 (valuation_contraction_comparison2 hE _)).1).mono
      (determined_by_digit_cone_span (determined_by_pair_left _ _) (determined_by_pair_right _ _) _)) _)
      (stabilizer_fixed_smul ((hG.eqv.idempotent_fixes_image (locally_uniform_pair_iff.1 hE).2.1).mono (determined_by_pair_right _ _)) _)
  have hx6 := integer_node_conv_fixed_over_variable hinj fx 6
  have hy6 := integer_node_conv_fixed_over_variable hinj hy 6
  set w := integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) x 6 ⊞₂
    integerNodeProjectiveConv p (fun v => (standardTripleLabels v : ℤ)) y 6 with hw
  have hwfix : IsFixedOverVariable (commonRefinement (commonRefinement E₁ E₂) Z) w :=
    EntropyProjection.stabilizer_fixed_box (hx6.mono (determined_by_pair_left _ _)) (hy6.mono (determined_by_pair_right _ _))
  have hloc := hi.1.commonRefinement hi.2.1
  obtain ⟨h₁, h₂, h₁₂⟩ := locally_uniform_pair_iff.1 (valuation_contraction_comparison2 hE 6)
  have hΦ : IsNonpositiveOnFixedPoints Φ := (invariant_part_box_of_indep h₁₂ ((T.bump_filtration_regular j hj).replication_bound _ h₁)
    ((T.bump_filtration_regular j hj).eqv.idempotent_fixes_image h₁)
    (stabilizer_fixed_smul (hG.eqv.idempotent_fixes_image h₂) _)).2 ((hG.replication_bound _ h₂).smul _)
  have hcb := dist_restrict_box_le_split_error hE hi hx6 hy6 (contractedWindowCutoff η lam) hN (hDecompositionEq ▸ hΦ)
  rw [hDecompositionEq] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (norm_integer_node_conv_le_sum p hinj x 6) le_rfl) zero_le_two) (radial_norm_nonneg _))))
  set e := restrictToDigitInterval W (contractedWindowCutoff η lam) w with he
  have hσ : dist (σ • e) e ≤ δ := by
    rw [he, smul_restrictToDigitInterval σ (hwfix.fixed_over_finite_digits_of_local hloc)]
    refine (dist_restrict_le_of_finite_support ((hwfix.smul σ).fixed_over_finite_digits_of_local (hloc.renameDigits σ))
      (hwfix.fixed_over_finite_digits_of_local hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, smul_integer_node_projective_conv hinj]
    exact (integer_node_conv_dist_le_sum p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ cellAssignment)) (σ • e) e (Φ ⊞₂ cellAssignment)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ cellAssignment)] at h4
  linarith

end Shukta.DigitFiltrations
end

section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space StabilizerProjection2
variable {Γ Δ Θ Λ : Type} {K : Type} [Field K] {W : FilteredSubspaceSystem K}

namespace EntropyProjection

-- @[keep_shukta_api]
/-- An independent uniform variable can be translated by any function of a second variable using a renaming that fixes
the second variable. -/
theorem exists_rename_add_of_determined [Fintype Γ] [AddCommGroup Γ] {E f : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ}
    (hE : IsLocallyUniform E) (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    ∃ g : DigitRenamingGroup, renameDigits g E = (fun ω => E ω + f ω) ∧ renameDigits g Z = Z := by
  obtain ⟨κ, hκ⟩ := exists_factor_of_constant_on_fibers hf
  obtain ⟨g, hg, keep⟩ := exists_rename_by_dependent_equiv hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩

-- @[keep_shukta_api]
/-- A jointly uniform pair independent of a variable can be translated componentwise by functions of that variable using
a renaming that fixes the variable. -/
theorem exists_rename_add_pair_of_determined [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : DigitSampleSpace → Γ}
    {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (h : Indep (commonRefinement E₁ E₂) Z)
    (h₁ : IsDeterminedBy f₁ Z) (h₂ : IsDeterminedBy f₂ Z) :
    ∃ g : DigitRenamingGroup, renameDigits g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ renameDigits g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      renameDigits g Z = Z := by
  obtain ⟨g, hg, keep⟩ := exists_rename_add_of_determined hE h (joint_coords_factors_through_union h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩

-- @[keep_shukta_api]
/-- If a pair is independent and jointly independent of a third variable, then its first coordinate is independent of the
remaining pair. -/
theorem indep_coordinate_and_remaining_tuple {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ}
    (hAB : Indep A B) (h : Indep (commonRefinement A B) Z) : Indep A (commonRefinement B Z) :=
  (h.symm.box_assoc_on_compatible_points hAB).2.mono (DigitProbabilityLemmas.determined_by_refl A)
    (joint_coords_factors_through_union (DigitProbabilityLemmas.determined_by_pair_right Z B)
      (DigitProbabilityLemmas.determined_by_pair_left Z B))

-- @[keep_shukta_api]
/-- Approximate domination by a scaled partition realization bounds the distance between two uniform inputs in terms of
the probability that they differ (Fano bound). -/
theorem dist_bound_of_mismatch_prob [Fintype Γ] [AddCommGroup Γ] [W.IsDense] {δ τ : ℝ} {x : (DigitSampleSpace → Γ) → W.M.F}
    (hx : Eqv x) {ϱ : ℝ≥0} (h : IsApproxDigitLe δ x fun E => ϱ • partitionFiltration2 W E) {E E' : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform E) (hPointwiseCompatibility : IsLocallyUniform E')
    (hτ : uniformEventProb (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have fanoBound := entropy_le_of_prob_ne_constant ((hE.1.commonRefinement hPointwiseCompatibility.1).comp
    fun p : Γ × Γ => p.1 - p.2) 0
  have eq_of_matching_invariants : (uniformEventProb fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ commonRefinement E E') ω ≠ 0) =
      uniformEventProb fun ω => E ω ≠ E' ω := DigitProbabilityLemmas.fin_prob_congr fun ω => sub_ne_zero
  rw [eq_of_matching_invariants] at fanoBound
  have p0 := DigitProbabilityLemmas.uniform_event_prob_nonneg fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (fanoBound.trans (by nlinarith))
  have := dist_bound_of_difference_entropy hx h hE hPointwiseCompatibility
  nlinarith [ϱ.2]

end EntropyProjection

-- @[keep_shukta_api]
/-- Projecting a convolution of two replication-bounded filtrations fixed by independent variables and a third filtration
to a joint factor keeps the first filtration and projects the third. -/
theorem proj_joint_box_box_of_indep [W.IsDense] {Γ' : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ}
    {Z₃ : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ'}
    (h₁ : Indep Z₁ (commonRefinement Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (integerNodeProjectiveConv : IsDeterminedBy Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : IsNonpositiveOnFixedPoints x₁) (f₁ : IsFixedOverVariable Z₁ x₁) (n₂ : IsNonpositiveOnFixedPoints x₂)
    (f₂ : IsFixedOverVariable Z₂ x₂) (hu : IsFixedOverVariable Z₃ u) :
    projFixedOverVariable (commonRefinement Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ projFixedOverVariable Z u := by
  have hfix : IsFixedOverVariable (commonRefinement Z₂ Z₃) (x₂ ⊞₂ u) :=
    (fixed_over_variable_is_closed_cone (commonRefinement Z₂ Z₃)).1.box _
      (IsFixedOverVariable.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (IsFixedOverVariable.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [proj_joint_box_of_indep h₁ (fun _ _ h => integerNodeProjectiveConv _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    proj_box_eq_proj_right_of_indep h₂ integerNodeProjectiveConv n₂ f₂ hu]

namespace EntropyProjection

-- @[keep_shukta_api]
/-- Projecting `(a ⊞₂ b) ⊞₂ u` to the joint factor of `A` and a function `C` of `Z` keeps `a` and projects `u` to `C`,
when `A`, `B` are independent, jointly independent of `Z`, and `a`, `b` are replication bounded. -/
theorem proj_joint_box_assoc_of_indep [W.IsDense] {A : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ}
    {Z : DigitSampleSpace → Θ} {C : DigitSampleSpace → Λ}
    (hAB : Indep A B) (h : Indep (commonRefinement A B) Z) (hC : IsDeterminedBy C Z) {a b u : W.M.F}
    (hAtomlessLaw : IsNonpositiveOnFixedPoints a) (fa : IsFixedOverVariable A a) (nb : IsNonpositiveOnFixedPoints b)
    (fb : IsFixedOverVariable B b) (hu : IsFixedOverVariable Z u) :
    projFixedOverVariable (commonRefinement A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ projFixedOverVariable C u := by
  have iA := indep_coordinate_and_remaining_tuple hAB h
  rw [← (box_dist_assoc_of_indep iA hAtomlessLaw fa (fb.mono (DigitProbabilityLemmas.determined_by_pair_left B Z))
    (hu.mono (DigitProbabilityLemmas.determined_by_pair_right B Z))).2]
  exact proj_joint_box_box_of_indep iA
    (DigitProbability.indep_of_left_factor h (DigitProbabilityLemmas.determined_by_pair_right A B)) hC hAtomlessLaw fa nb fb hu

end EntropyProjection
end Shukta.DigitFiltrations
end

section
namespace Shukta.AdditiveSeparation

variable {A B : Type*}

-- @[keep_shukta_api]
/-- Multiset combinations of generators are additive in the multiplicities. -/
theorem multiset_combination_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    multisetCombination c (n + n') = multisetCombination c n + multisetCombination c n' :=
  map_add _ _ _

end Shukta.AdditiveSeparation

namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta}

-- @[keep_shukta_api]
/-- Combinations of weighted relation coefficients are additive in the multiplicities. -/
theorem multiset_combination_add (n n' : WeightedRelation A →₀ ℕ) :
    AdditiveSeparation.multisetCombination relationCoefficients (n + n') =
      AdditiveSeparation.multisetCombination relationCoefficients n + AdditiveSeparation.multisetCombination relationCoefficients n' :=
  AdditiveSeparation.multiset_combination_add _ _ _

end Shukta.SubspaceDegreeConstruction

namespace Shukta.DigitFiltrations.InvariantSplitWitness
open MetricCone StabilizerProjection

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ} {η l : ℝ}

-- @[keep_shukta_api]
/-- Box interpolation of two prime power filtration values agrees with their splice at the truncated weight. -/
theorem boxInterpolate_eq_spliceConfig (x y : PrimePowerFiltration W n) {α : ℝ} (hα : 0 ≤ α) (E : DigitSampleSpace → ZMod (p ^ n)) :
    boxInterpolate α (x E) (y E) = spliceConfig x y α.toNNReal E := by
  rw [boxInterpolate, spliceConfig, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

-- @[keep_shukta_api]
/-- Splicing with full weight on the second filtration returns the second filtration. -/
theorem spliceConfig_one_eq_partitionFiltration (x y : PrimePowerFiltration W n) : spliceConfig x y 1 = y :=
  funext fun E => by simp [spliceConfig]

variable {D : SingleDigitFiltrationSystem W}
variable (T : FiniteFiltrationAssembly D n η l) {j : ℕ}
variable (hj : j < n)
include hj

-- @[keep_shukta_api]
/-- Interpolating between consecutive lifted levels preserves Gaussian moment bounds, controls the norm, and has explicit
distance to the upper level. -/
theorem interpolation_moments_and_dist_sq (h : FlatLocus p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) :
    HasGaussianEvenMomentBounds (boxInterpolate α (T.G j E) (T.G (j + 1) E)) ∧
      radialNorm (boxInterpolate α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * windowLogWidth η ∧
      dist (boxInterpolate α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowLogWidth η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.splice_pairing_eq_level_add_product j hj _ ha _ ha E hE
  have m1 := T.splice_pairing_eq_level_add_product j hj _ ha 1 le_rfl E hE
  have o := T.splice_pairing_eq_level_add_product j hj 1 le_rfl 1 le_rfl E hE
  rw [spliceConfig_one_eq_partitionFiltration] at m1 o
  rw [boxInterpolate_eq_spliceConfig _ _ hα.1, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, m, m1, o,
    Real.coe_toNNReal _ hα.1]
  obtain ⟨E', hu, hi⟩ := exists_uniform_indep_of_local (ZMod (p ^ n)) hE.1
  refine ⟨(T.finite_digit_box_gaussian_moments j hj _ ha E E' (locally_uniform_pair_iff.2 ⟨hE, hu, hi.symm⟩)).1, ?_,
    by push_cast; ring⟩
  have weightOffset : 0 ≤ windowLogWidth η := by linarith [h.window_log_width_bounds.1, h.width_pos]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) weightOffset, mul_nonneg (sub_nonneg.2 hα.2) weightOffset]

end Shukta.DigitFiltrations.InvariantSplitWitness

namespace Shukta.DigitFiltrations
open MetricCone

section DigitCombinationSystem

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeFiberFilteredSystem p)

-- @[keep_shukta_api]
/-- A system of weighted digit combinations: filtrations attached to tuples of residue-valued digit variables and
nonnegative weights indexed by the tuple, a finite set of levels and digit positions, with additivity, scaling, Gram,
equivariance, congruence, shear, partition, product, positivity, moment, entropy, mean and unit compatibilities. -/
structure DigitCombinationSystem (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → DigitSampleSpace → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  multiset_combination_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b,
    IsLocallyUniform (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  comb_smul_weights : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (t : ℝ≥0)
    a, IsLocallyUniform (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b,
    IsLocallyUniform (fun ω α => E α ω) →
    conePairing (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowLogWidth η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → DigitSampleSpace → ZMod (p ^ n))
    (i : τ ↪ σ) a, IsLocallyUniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  commutes_with_action : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a
    (g : DigitRenamingGroup),
    IsLocallyUniform (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  comb_congr_of_digit_congruence : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α => E α ω) → IsLocallyUniform (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  shearTransform : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → IsLocallyUniform (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  comb_shift_box_partition : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ)
    (κ : Δ → ZMod (p ^ n)) a (ϱ : ℝ≥0), IsLocallyUniform E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • partitionFiltration2 W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • partitionFiltration2 W Z
  mass : ∀ (E : DigitSampleSpace → ZMod (p ^ n)) a, IsLocallyUniform E →
    conePairing (comb (fun _ : Unit => E) a) (partitionFiltration2 W E) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowLogWidth η
  comb_pairing_joint_partition : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a,
    IsLocallyUniform E → Indep E Z →
    conePairing (comb (fun _ : Unit => E) a) (partitionFiltration2 W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowLogWidth η
  comb_has_generated_steps : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α => E α ω) → HasGeneratedFiltrationSteps W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ)
    a b (y y' : W.M.F), IsLocallyUniform (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    IsGeneratedAndVariableFixed W Z y → IsGeneratedAndVariableFixed W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a (y : W.M.F),
    IsLocallyUniform E → Loc Z → IsGeneratedAndVariableFixed W Z y → 0 ≤ conePairing (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (k : ℕ),
    IsLocallyUniform (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (comb E a) ^ (2 * k)
  comb_dist_le_difference_entropy : ∀ (E E' : DigitSampleSpace → ZMod (p ^ n)) a (ϱ : ℝ≥0), IsLocallyUniform E →
    IsLocallyUniform E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α => E α ω) → (comb E a).slopeMoment = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), IsLocallyUniform (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

end DigitCombinationSystem

end Shukta.DigitFiltrations
end

section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.PrimeLocalFiltrationGeometry
open MetricCone

-- @[keep_shukta_api]
/-- The tower pairing on weighted digit indices: digits of the same variable pair through their common prefix length. -/
def limitTowerPairing (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0

/-- The total valuation of a digit weight vector, each weight counted with its depth. -/
def totalValuation (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

section ProjectiveConvolutionShifts
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}
-- @[keep_shukta_api]
open Classical in
/-- Evaluation of the divisor filtration attached to the chart matrices of the given nodes, when such divisor data exists. -/
def divisorChartEvaluation [Infinite K] (hM : M.totalValuation = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : PolynomialFiltrations.DivisorFiltrationData M k, (∀ v, D.g v = PolynomialFiltrations.projectiveChartMatrix (N v)) ∧ D.z = z then (h.choose.h hM).evaluationFiber s else 0
-- @[keep_shukta_api]
open Classical in
/-- Projective convolution of a node-indexed family, extended by zero off the nodes. -/
def nodeProjectiveConv [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  DigitFiltrations.projectiveConv p (Finset.univ.image N) (Function.extend N z 0) s
/-- The kernel partition filtration of a random variable, scaled by the given level. -/
def indexedStep (W : FilteredSubspaceSystem K) (l : ℝ≥0) {Γ : Type} (Z : DigitSampleSpace → Γ) : W.M.F :=
  l • W.F (IndexedPartitionFiltration.F (Setoid.ker Z))
end ProjectiveConvolutionShifts

variable {p : ℕ} [Fact p.Prime] [NeZero p]
-- @[keep_shukta_api]
/-- The point of the projective line over the algebraic closure given by a residue modulo `p`. -/
def primeFieldPoint (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
-- @[keep_shukta_api]
/-- The reduction modulo `p` of a residue modulo `p ^ n`. -/
def residueDigit {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

/-- Maps assigning a filtration to every finite family of digit variables and digit weights. -/
def IsSubspaceConvolution (W : DigitFiltrations.PrimeFiberFilteredSystem p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → DigitSampleSpace → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

-- @[keep_shukta_api]
/-- The defining properties of a tower convolution: additivity, homogeneity, the tower Gram law, restriction, equivariance, shear invariance,
box absorption, entropy continuity, pairing, generation, product, centering and tail bounds. -/
structure IsTowerConvolution {W : DigitFiltrations.PrimeFiberFilteredSystem p} {n : ℕ} (ζ : IsSubspaceConvolution W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b,
    IsLocallyUniform (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) a,
    IsLocallyUniform (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a b, IsLocallyUniform (fun ω α => E α ω) →
    MetricCone.conePairing (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * limitTowerPairing σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (i : τ ↪ σ) a,
    IsLocallyUniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  commutes_with_action : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (g : finiteRenamingGroup),
    IsLocallyUniform (fun ω α => E α ω) → g • ζ E a = ζ (fun α => renameDigits g (E α)) a
  shearTransform : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → IsLocallyUniform (fun ω α => E α ω) → (∀ m, realizeFiltration (fun j => a (α, j)) m ≤ realizeFiltration (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  comb_shift_box_partition : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) (f : Δ → ZMod (p ^ n)) a, IsLocallyUniform E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ indexedStep W l Z = ζ (fun _ : Unit => E) a ⊞₂ indexedStep W l Z
  mod : ∀ (E E' : DigitSampleSpace → ZMod (p ^ n)) a, IsLocallyUniform E → IsLocallyUniform E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(DigitFiltrations.H fun ω => E ω - E' ω)
  pairing_joint_indexed_step : ∀ {Δ : Type} (E : DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a, IsLocallyUniform E → Indep E Z →
    MetricCone.conePairing (ζ (fun _ : Unit => E) a) (indexedStep W 1 fun ω => (E ω, Z ω)) = totalValuation n κ₁ fun j => a ((), j)
  comb_has_generated_steps : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α => E α ω) → DigitFiltrations.HasGeneratedFiltrationSteps W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) (Z : DigitSampleSpace → Δ) a b
    (y y' : W.M.F), IsLocallyUniform (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → DigitFiltrations.IsGeneratedAndVariableFixed W Z y → DigitFiltrations.IsGeneratedAndVariableFixed W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a,
    IsLocallyUniform (fun ω α => E α ω) → (ζ E a).slopeMoment = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → DigitSampleSpace → ZMod (p ^ n)) a (A : ℝ≥0),
    IsLocallyUniform (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).truncateRange A)) ^ 2 ≤ 3 * MetricCone.radialNorm (ζ E a) ^ 4

-- @[keep_shukta_api]
/-- The shear lower bound: the pairing of the projective convolution of the sheared filtrations with a further shear
dominates `k` times the squared norm, up to the valuation gap and the error `e`. -/
def HasShearPairingLowerBound {W : DigitFiltrations.PrimeFiberFilteredSystem p} {n : ℕ} (ζ : IsSubspaceConvolution W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → DigitSampleSpace → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    IsLocallyUniform (fun ω α => E α ω) → Function.Injective (fun v => residueDigit (N v)) → IsUnit β → s * residueDigit β = residueDigit χ →
    k * MetricCone.radialNorm (ζ E a) ^ 2 - (totalValuation n κ (fun j => a (α, j)) - totalValuation n κ fun j => a (γ, j)) - e ≤
      MetricCone.conePairing (nodeProjectiveConv p (fun v => primeFieldPoint (residueDigit (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (primeFieldPoint s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)


section DivisorChartEvaluation
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (hM : M.totalValuation = 1)

omit [Infinite K] in
private theorem chart_rows_nodes_injective (D : PolynomialFiltrations.DivisorFiltrationData M k) {N : Fin k → OnePoint K}
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • PolynomialFiltrations.projectiveChartMatrix (N v) 0) : Function.Injective N := by
  intro v w hvw
  by_contra hne
  obtain ⟨c, hc⟩ := hg v
  obtain ⟨d, hd⟩ := hg w
  have ev : ∀ j, D.g v 0 j = c * PolynomialFiltrations.projectiveChartMatrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have ew : ∀ j, D.g w 0 j = d * PolynomialFiltrations.projectiveChartMatrix (N v) 0 j := fun j => by
    simpa only [Pi.smul_apply, smul_eq_mul, hvw] using congrFun hd j
  apply D.pairwise_distinct_directions hne
  rw [ev, ev, ew, ew]
  ring

-- @[keep_shukta_api]
/-- If the first rows of the divisor matrices are proportional to the chart rows of the nodes, the chart evaluation is the
evaluation fiber of the divisor filtration. -/
theorem divisor_chart_evaluation_eq (D : PolynomialFiltrations.DivisorFiltrationData M k) (N : Fin k → OnePoint K)
    (hg : ∀ v, ∃ c : K, D.g v 0 = c • PolynomialFiltrations.projectiveChartMatrix (N v) 0)
    {s : K × K} (hs : s ≠ 0) : divisorChartEvaluation hM N D.z s = (D.h hM).evaluationFiber s := by
  have ex : ∃ E : PolynomialFiltrations.DivisorFiltrationData M k,
      (∀ v, E.g v = PolynomialFiltrations.projectiveChartMatrix (N v)) ∧ E.z = D.z :=
    ⟨PolynomialFiltrations.FiltrationDegreeObjectives.configOfDistinctPoints (chart_rows_nodes_injective D hg) D.z D.R D.int,
      fun _ => rfl, rfl⟩
  unfold divisorChartEvaluation
  rw [dite_eq_left ex]
  obtain ⟨hgE, hzE⟩ := ex.choose_spec
  have key := PolynomialFiltrations.generated_fiber_shift_of_embedding ex.choose D (Function.Embedding.refl _) 0
    (fun v => by obtain ⟨c, hc⟩ := hg v; exact ⟨c, by rw [hgE v]; exact hc⟩)
    (fun v => by rw [hzE]; simp [ValuedFiltration.translate_levels_zero])
    (fun w hw => (hw ⟨w, rfl⟩).elim) s 1 one_ne_zero
  simpa [ValuedFiltration.translate_levels_zero] using key.symm

-- @[keep_shukta_api]
/-- For distinct nodes and bounded integral inputs, the chart evaluation is the evaluation fiber of the associated
divisor data. -/
theorem divisor_chart_evaluation_eq_config {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    {ρ : Fin k → ℕ} (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) :
    divisorChartEvaluation hM N z s =
      (PolynomialFiltrations.FiltrationDegreeObjectives.configOfDistinctPoints hN z ρ hz).divisorFiltration.evaluationFiber s :=
  divisor_chart_evaluation_eq hM (PolynomialFiltrations.FiltrationDegreeObjectives.configOfDistinctPoints hN z ρ hz) N
    (fun _ => ⟨1, (one_smul K _).symm⟩) hs

-- @[keep_shukta_api]
/-- Divisor data with vanishing inputs has vanishing evaluation fibers away from the origin. -/
theorem eval_zero_fourier_section (D : PolynomialFiltrations.DivisorFiltrationData M k) (hz : ∀ v, D.z v = 0) {s : K × K}
    (hs : s ≠ 0) : D.divisorFiltration.evaluationFiber s = 0 := by
  let D₀ : PolynomialFiltrations.DivisorFiltrationData M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := PolynomialFiltrations.generated_fiber_shift_of_embedding D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0)
    (fun v _ => hz v) s 1 one_ne_zero
  simpa [PolynomialFiltrations.generated_fiber_empty_eq_zero D₀ s hs, ValuedFiltration.translate_levels_zero] using drop

-- @[keep_shukta_api]
open Classical in
/-- A sum over the image of an injective node map is the sum over the node indices. -/
theorem sum_const_eq_card_mul {N : Fin k → OnePoint K} (hN : Function.Injective N) (f : OnePoint K → ℝ) :
    ∑ v ∈ Finset.univ.image N, f v = ∑ v, f (N v) :=
  Finset.sum_image fun _ _ _ _ h => hN h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM

-- @[keep_shukta_api]
/-- For distinct nodes and bounded integral inputs, the node projective convolution is the chart evaluation at the
coordinates of the point. -/
theorem node_projective_conv_eq_divisor_chart_evaluation {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, PolynomialFiltrations.IsBoundedIntegralFiltration (z v) ρ) (s : OnePoint K) :
    nodeProjectiveConv p N z s = divisorChartEvaluation hM N z (PolynomialFiltrations.toRealCoordinates s) := by
  classical
  choose ρ hz using hz
  have hs : PolynomialFiltrations.toRealCoordinates s ≠ 0 := by
    induction s using OnePoint.rec <;> simp [PolynomialFiltrations.toRealCoordinates]
  rw [divisor_chart_evaluation_eq_config hM hN hz hs, nodeProjectiveConv]
  refine DigitFiltrations.projective_conv_eq_divisor_fiber p _ _ s _ N (fun v => by simp) (fun v => ?_)
    fun v => (hN.extend_apply z 0 v).symm
  show PolynomialFiltrations.projectiveChartMatrix (N v) 0 0 * (PolynomialFiltrations.toRealCoordinates (N v)).1 +
    PolynomialFiltrations.projectiveChartMatrix (N v) 0 1 * (PolynomialFiltrations.toRealCoordinates (N v)).2 = 0
  generalize N v = t
  induction t using OnePoint.rec <;> simp [PolynomialFiltrations.projectiveChartMatrix, PolynomialFiltrations.toRealCoordinates]

-- @[keep_shukta_api]
/-- The node projective convolution is nonexpansive in its inputs and its norm is at most the sum of the input norms. -/
theorem node_projective_conv_dist_le_and_norm_le {N : Fin k → OnePoint K} (hN : Function.Injective N) (z z' : Fin k → M.F)
    (s : OnePoint K) :
    dist (nodeProjectiveConv p N z s) (nodeProjectiveConv p N z' s) ≤ ∑ v, dist (z v) (z' v) ∧
      MetricCone.radialNorm (nodeProjectiveConv p N z s) ≤ ∑ v, MetricCone.radialNorm (z v) := by
  unfold nodeProjectiveConv
  refine ⟨(DigitFiltrations.dist_projective_conv_le p _ _ _ s).trans_eq ?_,
    (DigitFiltrations.norm_projective_conv_le_sum p _ _ s).trans_eq ?_⟩ <;>
    rw [sum_const_eq_card_mul hN] <;> simp only [hN.extend_apply]

end DivisorChartEvaluation

end Shukta.PrimeLocalFiltrationGeometry
end

end
end


@[expose] public section
noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

-- @[keep_shukta_api]
theorem ShiftedDigitProjections.indep_coordinate_and_remaining_tuple {Γ σ : Type}
    [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → Γ}
    (h : IsLocallyUniform fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (locally_uniform_pair_iff.1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.piSplitAt a fun _ => Γ))).2.2

namespace EntropyProjection

variable {Γ Δ : Type}

-- @[keep_shukta_api]
theorem rename_digits_eq_of_determined_by {g : DigitRenamingGroup} {Z : DigitSampleSpace → Γ}
    {V : DigitSampleSpace → Δ} (h : renameDigits g Z = Z) (hV : IsDeterminedBy V Z) :
    renameDigits g V = V := funext fun ω => hV _ _ (congrFun h ω)

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K}

-- @[keep_shukta_api]
theorem dist_proj_over_variable_le (Z : DigitSampleSpace → Γ) (u u' : W.M.F) :
    dist (projFixedOverVariable Z u) (projFixedOverVariable Z u') ≤ dist u u' := by
  have ⟨hc, cl⟩ := fixed_over_variable_is_closed_cone (X := W.M.F) Z
  simpa only [projFixedOverVariable, NNReal.coe_one, one_mul] using
    (lipschitzWith_proj_closed_convex (hc.is_nonempty_closed_geodesic_convex cl)).dist_le_mul u u'

-- @[keep_shukta_api]
theorem dist_box_left_le (x x' y : W.M.F) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using MetricCone.dist_box_le_sum_dist x y x' y

-- @[keep_shukta_api]
theorem dist_box_right_le (x y y' : W.M.F) :
    dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using MetricCone.dist_box_le_sum_dist x y x y'

-- @[keep_shukta_api]
theorem dist_smul_proj_over_variable_le {g : DigitRenamingGroup} {Z : DigitSampleSpace → Γ}
    (h : IsDeterminedBy (renameDigits g Z) Z) (h' : IsDeterminedBy Z (renameDigits g Z))
    (u : W.M.F) :
    dist (g • projFixedOverVariable Z u) (projFixedOverVariable Z u) ≤ dist (g • u) u := by
  rw [smul_proj_over_variable, proj_over_eq_of_mutual_determination h h']
  exact dist_proj_over_variable_le Z _ _

-- @[keep_shukta_api]
theorem approx_digit_le_of_joint_uniform_pair [Fintype Γ] [AddCommGroup Γ]
    {δ : ℝ} {x y : (DigitSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {E E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform (commonRefinement E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) :
    IsApproxDigitLe δ x y := by
  intro F F' hF
  obtain ⟨g, rfl, rfl⟩ := DigitProbabilityLemmas.exists_rename_pair_of_same_law hE.1 hF.1
    (DigitProbabilityLemmas.same_law_of_locally_uniform hE hF)
  obtain ⟨u, u', -⟩ := locally_uniform_pair_iff.1 hE
  rwa [show (fun ω => renameDigits g E ω + renameDigits g E' ω) =
      renameDigits g (fun ω => E ω + E' ω) from rfl,
    ← hx g _ (joint_uniform_add_keep_second hE), ← hx g E u, ← hy g E' u',
    ← smul_box_eq, ← smul_box_eq, _root_.dist_smul]

end EntropyProjection

-- @[keep_shukta_api]
theorem PrimePowerLiftAssembly.reduce_prime_power_input_add {p : ℕ} [Fact p.Prime] {j n : ℕ}
    (h : j ≤ n) (E E' : DigitSampleSpace → ZMod (p ^ n)) :
    (reducedSubspaceHom p j ∘ fun ω => E ω + E' ω) =
      fun ω => (reducedSubspaceHom p j ∘ E) ω + (reducedSubspaceHom p j ∘ E') ω :=
  funext fun _ => zmod_truncate_add h _ _

namespace GridCell

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}
  {n : ℕ} {lam η : ℝ}

/-- The rank-preserving map from a cell's dense system to the ambient system. -/
class RankEmbedding (S : GridCell W n lam η) where
  φ : S.W.M.toSubspaceSystem.Hom W.M.toSubspaceSystem
  subspaceRank : ∀ A : S.W.M.Sub Unit,
    RankedSubspaceSystem.subspaceRank (M := W.M) (φ.app Unit A) =
      RankedSubspaceSystem.subspaceRank A

def levelSliceRel (S : GridCell W n lam η) [e : RankEmbedding S] (x : S.W.M.F) : W.M.F :=
  RankedSubspaceSystem.mapFiltration e.φ e.subspaceRank x

-- @[keep_shukta_api]
theorem dist_level_slice_rel (S : GridCell W n lam η) [e : RankEmbedding S] (x y : S.W.M.F) :
    dist (S.levelSliceRel x) (S.levelSliceRel y) = dist x y :=
  (RankedSubspaceSystem.isometry_map_filtration e.φ e.subspaceRank).dist_eq x y

end GridCell

end Shukta.DigitFiltrations

end
end
