module

public import DigitFiltration.Shears.SignedBasisModels
import DigitFiltration.Projective.SlicesAndFlats
import DigitFiltration.Shears.CarrylessComparison

/-! Shows that constant-mass basis sums depend only on the spanned subspace and proves the shear identity between even and odd blocks. -/

@[expose] public section

noncomputable section

namespace Shukta.DigitFiltrations.CoordinateShears

open MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : PrimePowerFinitaryAut p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem linear_digit_eq_linearCombination {q} a ω :
    constraintProjection q ι a ω = Finsupp.linearCombination (ZMod q) (fun l ↦ tensorFunctional q (ι l) ω) a := rfl

theorem transformed_basis_linear_independent {R} [CommRing R] (g : finitaryLinearAutomorphismGroup R) (s : Finset ℕ) :
    LinearIndependent R fun l : s ↦ g.1 (Finsupp.single l 1) :=
  ((Finsupp.linearIndependent_single_one R ℕ).map' _ g.1.ker).linearIndepOn s

open Finsupp in
theorem exists_matrix_of_finitely_supported_rows {R : Type} [CommRing R] [Nontrivial R] {g g' : finitaryLinearAutomorphismGroup R}
    (e : Submodule.span R ((fun l ↦ g.1 (single l 1)) '' s) =
      Submodule.span R ((fun l ↦ g'.1 (single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (single (i α) 1) = ∑ β, M α β • g.1 (single β 1) := by
  simp [Set.image_eq_range] at e
  let b := Module.Basis.span (transformed_basis_linear_independent g s)
  let c := (Module.Basis.span (transformed_basis_linear_independent g' s')).map (.ofEq _ _ e.symm)
  let f := c.reindex (b.indexEquiv c).symm
  use b.indexEquiv c, (b.toMatrix f).transpose, by
    simpa using IsUnit.of_mul_eq_one _ (b.toMatrix_mul_toMatrix_flip f)
  intro a
  symm
  simpa [b, f, c, b.toMatrix_apply] using congrArg Subtype.val (b.sum_repr (f a))

open Submodule in
theorem basis_span_range_eq_standard (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : span (ZMod (p ^ (j + 1))) (basisImage g '' Finset.range d) =
    span (ZMod (p ^ (j + 1))) (basisImage (1 : PrimePowerFinitaryAut p j) '' Finset.range d) := by
  simpa [DigitFrameOperations.coordinate_submodule_eq_span_single, map_span, Set.image_image]
    using! DigitFrameOperations.supported_aut_maps_range_onto_range hg

omit [Fact p.Prime] in
theorem eval_vector_determined_by_basis_span {a : PrimePowerCoordinateModule p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)) :
    IsDeterminedBy (constraintProjection _ ι a) fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω := by
  intro _ _ e
  simp [linear_digit_eq_linearCombination]
  apply LinearMap.eqOn_span' _ ha
  simpa [Set.EqOn] using! congrFun e

theorem uniform_pair_of_uniform_frame {R} [AddCommGroup R] [Fintype R] {E : σ → DigitSampleSpace → R}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) {a b}
    (hab : a ≠ b) : IsLocallyUniform (commonRefinement (E a) (E b)) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv (hE.of_reindexing (injective_pair_iff_ne.2 hab))
    (finTwoArrowEquiv R)

/-- A constant mass digit filtration is regular, flat, bounded by the full filtration, invariant under units, and has the prescribed pairing mass. -/
structure IsConstantMassDigitFiltration (x : PrimePowerFiltration W (j + 1)) (m : ℝ) : Prop where
  is_equivariant_replication_family : IsEquivariantReplicationFamily x
  flat : Le x x
  le_scaled_partition_of_weight_le : Le x (kernelPartitionFiltration W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, IsLocallyUniform E → x (fun ω ↦ β * E ω) = x E
  mass : ∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : PrimePowerFiltration W (j + 1)) g
    s := finsetBoxFold s fun l ↦ x (transformedBasisCoordinate ι g l)

variable {x y : PrimePowerFiltration W (j + 1)} {m : ℝ}

theorem smul_basis_filtration_sum (hx : Eqv x) (g' : PrimePowerFinitaryAut p j) : asymptoticSlope _ ι g' • V ι x g s = V ι x (g' * g) s := by
  simp [V, smul_finset_box_fold, hx _, transformed_basis_coordinate_uniform, rename_transformed_coord_eq_mul]

theorem basis_range_filtration_sum_supported (hx : Eqv x) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) :=
  (fixed_off_is_closed_cone _).1.finsetBoxFold fun l this ↦
    (hx.idempotent_fixes_image (transformed_basis_coordinate_uniform ι g l)).fixed_off_of_depends_on
      (digit_linear_form_depends_on_prefix ι (hg.2 l (by simpa)))

variable [W.IsDense]

theorem up_filtration_has_constant_mass {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G} (hG : IsDiscriminantCoprimePrime D η l j G) :
    IsConstantMassDigitFiltration (G.up (j + 1)) (j * windowLogWidth η) := by
  have := hG.up_filtration_properties h j.le_succ
  constructor
  all_goals aesop

theorem exists_flat_representation (hx : IsEquivariantReplicationFamily x) {E : σ → DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsNonpositiveOnFixedPoints y :=
  exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2 fun a ↦
    have := hE.trivialObject a
    ⟨hx.replication_bound _ this, hx.eqv.idempotent_fixes_image this⟩

open Matrix in
/-- The convolution of constant mass filtrations over a uniform frame is invariant under invertible changes of basis. -/
theorem constant_mass_sum_unit_matrix_invariant (hx : IsConstantMassDigitFiltration x m) {E : σ → DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform fun ω α ↦ E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (finsetBoxFold Finset.univ fun α ↦ x (windowLogLinearForm (M α) E)) = finsetBoxFold Finset.univ fun α ↦ x (E α) := by
  -- Invertibility keeps the transformed frame uniform at each step.
  let P (N : Matrix σ σ _) := IsUnit N ∧
    (finsetBoxFold .univ fun a ↦ x (windowLogLinearForm (N a) E)) = finsetBoxFold .univ fun a ↦ x (E a)
  have rowUniform {N} (u : IsUnit N) :=
    (same_truncation_fibers_of_unit_matrix E u).unitIntervalMeasure hE
  have splitRows {N a b} (u : IsUnit N) (h : a ≠ b) :=
    let ⟨_, H, f, _⟩ := exists_flat_representation hx.is_equivariant_replication_family (rowUniform u)
    H.finset_box_fold_split_two h f
  have addRow {N a b} (h : a ≠ b) : P N → P (N.updateRow a (N a + N b)) := by
    rintro ⟨u, k⟩
    have := u
    rw [isUnit_iff_isUnit_det, ← N.det_updateRow_add_self h, ← isUnit_iff_isUnit_det] at this
    use this
    simp [← k, splitRows this h, splitRows u h, h.symm]
    congr 1
    · convert hx.flat _ _ (uniform_pair_of_uniform_frame (rowUniform u) h)
      apply add_dotProduct
    · apply finset_box_fold_congr_on
      simp +contextual
  refine' (prime_power_matrix_block_induction ∅ P _ _
    (fun _ _ _ h _ ↦ addRow h) _ M hM nofun).2
  · use isUnit_one
    delta windowLogLinearForm
    simp [one_apply]
  · rintro N a u ⟨v, k⟩
    use LinearDigitRenamings.is_unit_stable_under_row_ops.scale (s := ∅) N a u v
    rw [← k]
    apply finset_box_fold_congr_on
    intro i
    by_cases h : i = a
    all_goals simp [h]
    convert hx.unit u _ ((rowUniform v).trivialObject a)
    apply smul_dotProduct
  · intro N a b h k
    -- The row addition with coefficient p follows by repeated addition.
    rw [← ZMod.natCast_zmod_val p.cast]
    induction ZMod.val _
    · simpa
    rename_i ih
    simpa [h.symm, add_smul, add_assoc] using addRow h ih

/-- Regular filtrations on a finite transformed basis family lie in a common flat of nonnegative filtrations. -/
theorem exists_flat_of_transformed_basis (hx : IsEquivariantReplicationFamily x) ι g (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, IsFlatSubcone 𝒦 ∧ (∀ l ∈ s, x (transformedBasisCoordinate ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsNonpositiveOnFixedPoints y := by
  simpa using exists_flat_representation hx (transformed_basis_subfamily_uniform ι g s)

open Finset in
/-- The basis filtration sum for a constant mass filtration depends only on the span of the selected basis vectors. -/
theorem basis_filtration_sum_eq_of_span_eq (hx : IsConstantMassDigitFiltration x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (basisImage g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have := Fact.mk (Nat.lt_of_succ_le (two_le_residue_prime p j))
  rcases exists_matrix_of_finitely_supported_rows e with ⟨i, _, u, h⟩
  have reindex g {t : Finset ℕ} (f : s ≃ t) :
      V ι x g t = finsetBoxFold .univ fun a ↦ x (transformedBasisCoordinate ι g (f a)) := by
    rcases exists_flat_of_transformed_basis hx.is_equivariant_replication_family ι g t with ⟨_, H, m, _⟩
    nth_rw 1 [← t.attach_map_val, ← univ_eq_attach,
      ← map_univ_equiv f, map_map]
    exact H.finset_box_map_embedding _ fun a _ ↦ m _ (f a).2
  rw [reindex g (.refl _), reindex g' i]
  symm
  convert! constant_mass_sum_unit_matrix_invariant hx (transformed_basis_subfamily_uniform ι g s) u
  funext
  simp [h, linear_digit_eq_linearCombination, windowLogLinearForm]

theorem basis_sum_eq_identity_of_supported_aut (hx : IsConstantMassDigitFiltration x m) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := basis_filtration_sum_eq_of_span_eq hx (basis_span_range_eq_standard hg).symm

theorem basis_filtration_sum_nonnegative (hx : IsEquivariantReplicationFamily x) : IsNonpositiveOnFixedPoints (V ι x g s) :=
  let ⟨_, h, f, n⟩ := exists_flat_of_transformed_basis hx ι g s
  n _ (h.finset_box_fold_mem_cone f)

theorem basis_filtration_sum_mem_compatible (hx : Eqv x) : V ι x g s ∈ IsWeightStable W ι g :=
  basis_compatible_set_is_cone.finsetBoxFold fun l _ ↦
    mem_basis_compatible_of_coord_fixed (hx.idempotent_fixes_image (transformed_basis_coordinate_uniform ι g l))

theorem basis_sum_pairing_at_mem (hx : IsEquivariantReplicationFamily x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : IsFixedOverVariable (transformedBasisCoordinate ι g i) u) :
    conePairing (V ι x g s) u = conePairing (x (transformedBasisCoordinate ι g i)) u := by
  rcases exists_flat_of_transformed_basis hx ι g s with ⟨K, h, f, _⟩
  have fix l := hx.eqv.idempotent_fixes_image (transformed_basis_coordinate_uniform ι g l)
  rw [V, DigitFrameOperations.IsContainedInFiltrationFlat.erase ⟨K, h, f⟩ hi, cone_box_comm]
  exact DigitCombination.pairing_box_right_of_indep
    (DigitProbability.indep_of_right_factor (transformed_disjoint_subfamilies_indep ι g
      (t := {i}) (by simp)) fun _ _ e ↦ congrFun e ⟨i, by simp⟩) (basis_filtration_sum_nonnegative hx)
    ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun l hl ↦
      (fix l).mono fun _ _ e ↦ congrFun e ⟨l, hl⟩) (fix i) hu

/-- The pairing of a finite basis filtration sum with a supported signed model is the common mass times the sum of coefficients. -/
theorem basis_sum_pairing_signed_model (hx : IsConstantMassDigitFiltration x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    conePairing (V ι x g s) (assembledFiltration W ι g β) = (β.sum fun _ b ↦ b) * m := by
  rw [(signed_basis_has_sum_pairing_model ι g β).cone_pairing_eq_joint_moment _
    (basis_filtration_sum_mem_compatible hx.is_equivariant_replication_family.eqv), Finsupp.sum_mul]
  apply Finsupp.sum_congr
  intro l hl
  have := transformed_basis_coordinate_uniform ι g l
  rw [(transformed_block_is_coordinate ι g l).top,
    basis_sum_pairing_at_mem hx.is_equivariant_replication_family (hβ hl) (partitionFiltration_fixed_by_stabilizer this.1),
    cone_pairing_comm, hx.mass _ this]

open Finsupp in
theorem signed_basis_ones_eq_full_basis_sum : assembledFiltration W ι g (∑ l ∈ s, single l 1) = V ι (kernelPartitionFiltration W) g s := by
  unfold V assembledFiltration
  symm
  convert finset_box_fold_congr_on _
  · ext
    simp [single_apply]
  intro l hl
  simp [single_apply, hl, realizeFiltration,
    (transformed_block_is_coordinate ι g l).top, Real.toNNReal_of_nonpos, zero_smul_cone_point]

/-- Convolving the two finite sums of a jointly uniform pair of regular families equals the sum of their coordinatewise convolutions. -/
theorem box_indep_convolution_eq_coordinatewise (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) {A B : ℕ → DigitSampleSpace → ZMod (p ^ (j + 1))}
    (h : IsLocallyUniform (commonRefinement (fun ω (l : s) ↦ A l ω) fun ω (l : s) ↦ B l ω)) :
    (finsetBoxFold s fun l ↦ x (A l)) ⊞₂ (finsetBoxFold s fun l ↦ y (B l)) = finsetBoxFold s fun l ↦ x (A l)
        ⊞₂ y (B l) := by
  rcases locally_uniform_pi_iff.1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.sumArrowEquivProdArrow ..).symm) with ⟨f, i⟩
  rcases exists_flat_cone_of_indep_family i
    (x := Sum.elim (x ∘ A ∘ Subtype.val) (y ∘ B ∘ Subtype.val)) fun a ↦ by
      have := f a
      cases a
      · use hx.replication_bound _ this
        exact hx.eqv.idempotent_fixes_image this
      use hy.replication_bound _ this
      exact hy.eqv.idempotent_fixes_image this
    with ⟨_, H, m, _⟩
  simp at m
  symm
  exact H.finset_box_fold_pointwise_box m.1 m.2

open Finset in
/-- Shearing the even basis sum and adjoining the full even block gives the same convolution as the odd basis sum with that block. -/
theorem shear_even_sum_box_full_eq_odd (hx : IsConstantMassDigitFiltration x m) {τ} (hτ : IsCoordinateShear (p ^ (j + 1)) (range d) τ) :
    τ • V evenIndexEmbedding x 1 (range d) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) =
      V oddIndexEmbedding x 1 (range d) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
  have q := two_le_residue_prime p j
  have u := joint_uniform_swap (even_odd_coordinate_pair_uniform q (.range d))
  have := hx.is_equivariant_replication_family
  simp [← (signed_basis_range_ones_and_neg_ones (DigitFrameOperations.identity_aut_supported_in_range d)).1,
    signed_basis_ones_eq_full_basis_sum, V, transformedBasisCoordinate, basisImage, digit_linear_form_single_one,
    smul_finset_box_fold, this.eqv τ, DigitProbability.coordinate_digit_uniform q]
  rw [finset_box_fold_congr_on fun l hl ↦ congrArg x ((hτ.2 l hl).1.trans (add_comm _ _)),
    box_indep_convolution_eq_coordinatewise this partitionFiltration_is_equivariant_family (joint_uniform_add_left u),
    box_indep_convolution_eq_coordinatewise this partitionFiltration_is_equivariant_family u]
  exact finset_box_fold_congr_on fun l _ ↦ hx.le_scaled_partition_of_weight_le _ _
    (DigitProbabilityLemmas.locally_uniform_comp_equiv (uniform_of_distinct_digit_coordinates q
      ⟨_, injective_pair_iff_ne.2 (even_index_ne_odd_index l l).symm⟩) (finTwoArrowEquiv _))

end Shukta.DigitFiltrations.CoordinateShears
