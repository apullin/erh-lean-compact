module

public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Probability.StabilizerGeometry

/-! Constructs signed basis filtrations, realizes their coefficient pairings, and uses a common mirror renaming for compatible basis changes. -/

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.CoordinateShears

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : PrimePowerFinitaryAut p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem two_le_residue_prime (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

/-- Evaluates the transformed basis vector against the coordinates selected by the embedding. -/
abbrev transformedBasisCoordinate ι (g : PrimePowerFinitaryAut p j) l := constraintProjection _ ι (basisImage g l)

private theorem transformed_coord_eq_rename_standard ι (g : PrimePowerFinitaryAut p j) l :
    transformedBasisCoordinate ι g l = renameDigits (asymptoticSlope _ ι g) (tensorFunctional _ (ι l)) :=
  (basis_renaming_apply_coordinate (two_le_residue_prime p j) ι g l).symm

private theorem modular_digit_eq_iff_coordinate_eq m ω ω' :
    tensorFunctional (p ^ (j + 1)) m ω = tensorFunctional _ m ω' ↔ ω (digitCoordinate (p ^ (j + 1)) m) = ω' (digitCoordinate _ m) := by
  have lt : ∀ ω : DigitSampleSpace, (ω (digitCoordinate (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω ↦ (ω _).2.trans_eq (Nat.sub_add_cancel (two_le_residue_prime p j))
  rw [tensorFunctional, tensorFunctional, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem coord_family_dependsOn_image q (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) ↦ tensorFunctional q (ι l) ω) ↑(s.image fun l ↦ digitCoordinate q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ ↦ (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem transformed_basis_family_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) {σ} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ transformedBasisCoordinate ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := IsLocallyUniform.renameDigits (uniform_of_distinct_digit_coordinates (two_le_residue_prime p j) (i.trans ι)) (asymptoticSlope _ ι g)
  convert h using 1; funext ω α; exact congrFun (transformed_coord_eq_rename_standard ι g (i α)) ω

theorem transformed_basis_subfamily_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) : IsLocallyUniform fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω :=
  transformed_basis_family_uniform ι g (Function.Embedding.subtype _)

theorem transformed_basis_coordinate_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (l : ℕ) : IsLocallyUniform (transformedBasisCoordinate ι g l) :=
  (locally_uniform_pi_iff.1 (transformed_basis_family_uniform ι g (Function.Embedding.punit l))).1 ()

theorem transformed_block_is_coordinate ι (g : PrimePowerFinitaryAut p j) l : (transformedCoordinateBlock ι g l).Is (transformedBasisCoordinate ι g l) := by
  have h := modular_digit_realizes_singleton_block (two_le_residue_prime p j) (ι l)
  unfold DigitBlock.Is at h ⊢; rw [transformed_coord_eq_rename_standard, ker_rename_digits, h]; rfl

theorem rename_transformed_coord_eq_mul (g' : PrimePowerFinitaryAut p j) l : renameDigits (asymptoticSlope _ ι g') (transformedBasisCoordinate ι g l) = transformedBasisCoordinate ι (g' * g) l :=
  finitary_rename_digit_linear_form ι (two_le_residue_prime p j) g' _

theorem transformed_disjoint_subfamilies_indep ι (g : PrimePowerFinitaryAut p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω) fun ω (l : t) ↦ transformedBasisCoordinate ι g l ω := by
  have key := Indep.renameDigits (indep_of_disjoint_coordinate_support (coord_family_dependsOn_image (p ^ (j + 1)) ι s)
    (coord_family_dependsOn_image (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e ↦ ι.injective (digit_coordinate_eq_iff_copy_eq.1 e)).2 h))
    (asymptoticSlope _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (transformed_coord_eq_rename_standard ι g l) ω

theorem basis_renaming_fixes_away {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I z)
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I) (g : PrimePowerFinitaryAut p j) : asymptoticSlope _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  refine h _ _ (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hn) (Finset.disjoint_left.2 fun a ha hb ↦ ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem block_supported_in_basis_range (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {l} (hl : l < d) {z : W.M.F} (h : (transformedCoordinateBlock ι g l).IsFinitelySupportedSubspace z) :
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d) z := by
  have h1 := IsFixedOffCoordinates.mono (I := {digitCoordinate (p ^ (j + 1)) (ι l)}) (y := (asymptoticSlope _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (mem_coordinate_range_iff.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using IsFixedOffCoordinates.renaming h1 (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hg)

def IsWeightStable (W : PrimeFiberFilteredSystem p) (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) :=
  {z | ∀ l, MetricCone.FlatLocus ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) z}

theorem basis_compatible_set_is_cone : IsBoxCone (IsWeightStable W ι g) := by
  have o l := DigitBlock.opposite_pairs (W := W) (transformedCoordinateBlock ι g l)
  refine ⟨fun l ↦ by simp [MetricCone.FlatLocus, cone_pairing_zero_left], fun c z hz l ↦ ?_,
    fun x hx y hy l ↦ ?_⟩
  · exact (o l).is_split_along_iff_flat_locus.1 ((o l).is_split_along_smul ((o l).is_split_along_iff_flat_locus.2 (hz l)) c)
  · exact (o l).is_split_along_iff_flat_locus.1
      ((o l).is_split_along_box ((o l).is_split_along_iff_flat_locus.2 (hx l)) ((o l).is_split_along_iff_flat_locus.2 (hy l)))

private theorem rename_coordinate_complement_eq_self {a : DigitRenamingGroup} {I} (h : Renaming a.1 I) :
    a • digitSupportComplement W I = digitSupportComplement W I :=
  (DigitBlock.block_complement_eq_of_support_eq (B := ⟨a, I⟩) (B' := DigitBlock.replicatedSupport I) h.renaming_fixes_coord_and_compl.2).trans (one_smul _ _)

open DigitProbabilityLemmas Equiv in
theorem rename_preserves_coordinate_opposites {a : DigitRenamingGroup} {I} (h : Renaming a.1 I) :
    a • kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates I) ∧ a • digitSupportComplement W I = digitSupportComplement W I := by
  refine ⟨?_, rename_coordinate_complement_eq_self h⟩
  rw [smul_partitionFiltration a ⟨I, depends_on_restrict_digit_coordinates I⟩]
  refine partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ (depends_on_rename_of_renaming h (depends_on_restrict_digit_coordinates I))
    fun n hn ↦ congrFun e ⟨n, hn⟩) fun ω ω' hω ↦ ?_
  have := h.2 ((↑a : Perm DigitSampleSpace).symm ω) ((↑a : Perm DigitSampleSpace).symm ω') hω
  simp only [apply_symm_apply] at this; exact this

theorem smul_signed_filtration (a : DigitRenamingGroup) (n n' : W.M.F) b : a • realizeFiltration n n' b = realizeFiltration (a • n) (a • n') b := by
  unfold realizeFiltration; rw [smul_box_eq, action_commutes_with_weight_smul, action_commutes_with_weight_smul]

open DigitBlock in
theorem smul_signed_basis_filtration (g' : PrimePowerFinitaryAut p j) : asymptoticSlope _ ι g' • assembledFiltration W ι g β = assembledFiltration W ι (g' * g) β := by
  unfold assembledFiltration; rw [smul_finset_box_fold]; refine finset_box_fold_congr_on fun l _ ↦ ?_
  have hB : transformedCoordinateBlock ι (g' * g) l = move (asymptoticSlope (p ^ (j + 1)) ι g') (transformedCoordinateBlock ι g l) := by
    simp [transformedCoordinateBlock, move, map_mul]
  rw [hB, (move_block_filtration_pair _ _).1, (move_block_filtration_pair _ _).2, smul_signed_filtration]

theorem signed_basis_filtration_supported (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ Finset.range d) :
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d) (assembledFiltration W ι g β) := by
  have hc := (fixed_off_is_closed_cone (X := W.M.F) (prefixDigitCoordinates (p ^ (j + 1)) ι d)).1
  unfold assembledFiltration; refine IsBoxCone.finsetBoxFold hc fun l hl ↦ ?_
  have hCoordinateBound := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := DigitBlock.finitely_supported_top (W := W) (transformedCoordinateBlock ι g l)
  exact hc.box _ (hc.smul _ _ (block_supported_in_basis_range hg hCoordinateBound ht)) _ (hc.smul _ _ (block_supported_in_basis_range hg hCoordinateBound hn))

open DigitBlock in
/-- A single mirror renaming transports every signed filtration whose basis change and coefficients are supported below the cutoff. -/
theorem exists_mirror_signed_filtration (W : PrimeFiberFilteredSystem p) (j d : ℕ) : ∃ τ : DigitRenamingGroup, ∀ (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ),
    finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d → β.support ⊆ Finset.range d → τ • assembledFiltration W evenIndexEmbedding g β = assembledFiltration W oddIndexEmbedding g β := by
  obtain ⟨τ, hc, hm⟩ := exists_mirror_intertwining_renaming (two_le_residue_prime p j) d
  refine ⟨τ, fun g β hg hβ ↦ ?_⟩
  unfold assembledFiltration; rw [smul_finset_box_fold]; refine finset_box_fold_congr_on fun l hl ↦ ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : move τ (transformedCoordinateBlock evenIndexEmbedding g l) = ⟨asymptoticSlope _ oddIndexEmbedding g * τ, {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding l)}⟩ := by
    simp [transformedCoordinateBlock, move, hc g hg]
  have ht : (move τ (transformedCoordinateBlock evenIndexEmbedding g l)).top W = (transformedCoordinateBlock oddIndexEmbedding g l).top W := by
    rw [hB]; unfold top quadraticEnergyBound; simp [transformedCoordinateBlock, Subgroup.coe_mul, ConstraintTerm.move_mul, h1]
  have hn : (move τ (transformedCoordinateBlock evenIndexEmbedding g l)).negateInput W = (transformedCoordinateBlock oddIndexEmbedding g l).negateInput W := by
    refine block_complement_eq_of_support_eq ?_
    rw [hB]; unfold offBlockSetoid; simp [transformedCoordinateBlock, Subgroup.coe_mul, ConstraintTerm.move_mul, h2]
  rw [smul_signed_filtration, ← (move_block_filtration_pair _ _).1, ← (move_block_filtration_pair _ _).2, ht, hn]

variable [W.IsDense]

private theorem supported_filtration_compatible_with_block {I : Finset RichIndex} {x} (h : IsFixedOffCoordinates I x) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 h.pairwise_split

private theorem disjoint_support_compatible_with_block {I J : Finset RichIndex} {x} (h : IsFixedOffCoordinates J x) (hd : Disjoint I J) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates I)) (digitSupportComplement W I) x :=
  (partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 fun t ↦ away_subspace_compatible_support_pair (h.complCoordPartition hd t)

omit [W.IsDense] in
private theorem compatible_of_inverse_smul_compatible (r : DigitRenamingGroup) {a b z : W.M.F} (hp : MetricCone.FlatLocus a b (r⁻¹ • z)) :
    MetricCone.FlatLocus (r • a) (r • b) z := by
  unfold MetricCone.FlatLocus at hp ⊢; rw [← smul_inv_smul r z, pairing_smul_eq, pairing_smul_eq]; exact hp

/-- A filtration lies in the compatible set when its inverse transport is supported away from each coordinate or entirely on that coordinate. -/
theorem mem_basis_compatible_of_support_pattern {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I ((asymptoticSlope _ ι g)⁻¹ • z))
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {digitCoordinate (p ^ (j + 1)) (ι l)}) : z ∈ IsWeightStable W ι g := by
  intro l; rw [DigitBlock.partition_filtration_eq_box_complement]; apply compatible_of_inverse_smul_compatible
  rcases hI l with hn | hsub
  · exact disjoint_support_compatible_with_block h (Finset.disjoint_singleton_left.2 hn)
  · exact supported_filtration_compatible_with_block (IsFixedOffCoordinates.mono h hsub)

theorem mem_basis_compatible_of_block_support {m : ℕ} {z : W.M.F} (h : (transformedCoordinateBlock ι g m).IsFinitelySupportedSubspace z) : z ∈ IsWeightStable W ι g := by
  refine mem_basis_compatible_of_support_pattern (I := {digitCoordinate (p ^ (j + 1)) (ι m)}) h fun l ↦ ?_
  by_cases hl : digitCoordinate (p ^ (j + 1)) (ι l) = digitCoordinate (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem mem_basis_compatible_of_coord_fixed {m : ℕ} {z} (h : IsFixedOverVariable (transformedBasisCoordinate ι g m) z) : z ∈ IsWeightStable W ι g := by
  refine mem_basis_compatible_of_block_support (m := m) ?_
  have h' := IsFixedOverVariable.smul h (asymptoticSlope _ ι g)⁻¹
  rw [transformed_coord_eq_rename_standard, ← rename_digits_mul, inv_mul_cancel] at h'
  exact h'.fixed_off_of_depends_on (coordinate_dependsOn_of_mem (Finset.mem_singleton_self _))

theorem mem_basis_compatible_of_away {I : Finset RichIndex} {z : W.M.F} (h : IsFixedOffCoordinates I z)
    (hI : ∀ l, digitCoordinate (p ^ (j + 1)) (ι l) ∉ I) (g : PrimePowerFinitaryAut p j) : z ∈ IsWeightStable W ι g :=
  mem_basis_compatible_of_support_pattern (I := I) (by rwa [inv_smul_eq_iff.2 (basis_renaming_fixes_away h hI g).symm])
    fun l ↦ Or.inl (hI l)

theorem signed_coordinate_has_pairing_model (l : ℕ) (b : ℝ) :
    IsConvolutionModel (IsWeightStable W ι g) (realizeFiltration ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) b)
      fun z ↦ b * conePairing z ((transformedCoordinateBlock ι g l).top W) := by
  obtain ⟨h1, h2⟩ := DigitBlock.finitely_supported_top (W := W) (transformedCoordinateBlock ι g l)
  exact IsConvolutionModel.realizeFiltration basis_compatible_set_is_cone (mem_basis_compatible_of_block_support h1) (mem_basis_compatible_of_block_support h2) (fun z hz ↦ hz l) b

/-- The signed basis filtration realizes the coefficient weighted sum of coordinate pairings on the compatible set. -/
theorem signed_basis_has_sum_pairing_model (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) : IsConvolutionModel (IsWeightStable W ι g) (assembledFiltration W ι g β)
    fun z ↦ β.sum fun l b ↦ b * conePairing z ((transformedCoordinateBlock ι g l).top W) :=
  (IsConvolutionModel.finsetBoxFold basis_compatible_set_is_cone fun l _ ↦ signed_coordinate_has_pairing_model l (β l)).congr fun _ _ ↦ rfl

omit [W.IsDense] in
theorem signed_basis_filtration_zero : assembledFiltration W ι g 0 = 0 := by simp [assembledFiltration]

theorem signed_basis_filtration_add : assembledFiltration W ι g (β + β') = assembledFiltration W ι g β ⊞₂ assembledFiltration W ι g β' :=
  (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (IsConvolutionModel.box basis_compatible_set_is_cone (signed_basis_has_sum_pairing_model ι g β) (signed_basis_has_sum_pairing_model ι g β'))
    fun z _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

theorem signed_basis_filtration_smul (c : ℝ≥0) : assembledFiltration W ι g ((c : ℝ) • β) = c • assembledFiltration W ι g β := by
  refine (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (IsConvolutionModel.smul basis_compatible_set_is_cone (signed_basis_has_sum_pairing_model ι g β) c) fun z _ ↦ ?_
  rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem signed_basis_filtration_single l (b : ℝ) :
    assembledFiltration W ι g (Finsupp.single l b) = realizeFiltration ((transformedCoordinateBlock ι g l).top W) ((transformedCoordinateBlock ι g l).negateInput W) b :=
  (signed_basis_has_sum_pairing_model ι g _).eq_of_same_limit_data (signed_coordinate_has_pairing_model l b) fun z _ ↦ Finsupp.sum_single_index (zero_mul _)

theorem signed_basis_single_nonnegative l (c : ℝ≥0) :
    assembledFiltration W ι g (Finsupp.single l c) = c • kernelPartitionFiltration W (transformedBasisCoordinate ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [signed_basis_filtration_single, (transformed_block_is_coordinate ι g l).top]; simp [realizeFiltration, h0, zero_smul_cone_point]

/-- Signed sums with coefficients one and negative one give the transported full block and its complement. -/
theorem signed_basis_ones_and_neg_ones s :
    assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l 1) =
        asymptoticSlope _ ι g • kernelPartitionFiltration W (restrictDigitCoordinates (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l))) ∧
      assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        asymptoticSlope _ ι g • digitSupportComplement W (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : kernelPartitionFiltration W (restrictDigitCoordinates (∅ : Finset RichIndex)) = 0 := by
      rw [← partitionFiltration_const (W := W) ()]
      exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦ rfl
    have h1 : digitSupportComplement W (∅ : Finset RichIndex) = 0 := by
      have := partition_and_support_complement_opposite (W := W) (∅ : Finset RichIndex)
      rwa [ValuedFiltration.IsOppositeFiltration, h0, box_zero_left] at this
    simp [h0, h1, digit_smul_zero, signed_basis_filtration_zero]
  | insert a s ha ih =>
    have hd : Disjoint {digitCoordinate (p ^ (j + 1)) (ι a)} (s.image fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h ↦ by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (digit_coordinate_eq_iff_copy_eq.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, signed_basis_filtration_add, signed_basis_filtration_add, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, partition_union_eq_box_of_disjoint hd, complement_union_eq_box_of_disjoint hd, smul_box_eq, smul_box_eq,
      signed_basis_filtration_single, signed_basis_filtration_single]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [realizeFiltration, DigitBlock.partition_filtration_eq_box_complement, DigitBlock.negateInput, transformedCoordinateBlock, hm, zero_smul_cone_point]

/-- For a basis change supported in the range, the signed sums with all coefficients one or negative one give the coordinate block endpoints. -/
theorem signed_basis_range_ones_and_neg_ones (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    assembledFiltration W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d)) ∧
    assembledFiltration W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) ι d) := by
  have hr := rename_preserves_coordinate_opposites (W := W) (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hg)
  exact ⟨(signed_basis_ones_and_neg_ones _).1.trans hr.1, (signed_basis_ones_and_neg_ones _).2.trans hr.2⟩

theorem signed_basis_sum_ones_eq_joint_full (s : Finset ℕ) :
    assembledFiltration W ι g (∑ l ∈ s, Finsupp.single l 1) = kernelPartitionFiltration W fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω := by
  rw [(signed_basis_ones_and_neg_ones s).1, smul_partitionFiltration _ ⟨_, DigitProbabilityLemmas.depends_on_restrict_digit_coordinates _⟩]
  refine partitionFiltration_eq_of_mutual_factor (fun ω ω' e ↦ funext fun n ↦ ?_) fun ω ω' e ↦ funext fun l ↦ ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [transformed_coord_eq_rename_standard, renameDigits] at this ⊢
    exact (modular_digit_eq_iff_coordinate_eq _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l ↦ digitCoordinate (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [transformed_coord_eq_rename_standard, renameDigits] at this ⊢
    exact (modular_digit_eq_iff_coordinate_eq _ _ _).2 this

end Shukta.DigitFiltrations.CoordinateShears
