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

omit [Fact p.Prime] in
theorem eval_vector_determined_by_basis_span {a : PrimePowerCoordinateModule p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)) :
    IsDeterminedBy (constraintProjection _ ι a) fun ω (l : s) ↦ transformedBasisCoordinate ι g l ω := by
  intro ω ω' e
  exact LinearMap.eqOn_span' (f := LinearDigitRenamings.ev _ ι ω)
    (g := LinearDigitRenamings.ev _ ι ω') (by simpa [Set.EqOn] using! congrFun e) ha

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

variable {x : PrimePowerFiltration W (j + 1)} {m : ℝ}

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
  constructor <;> tauto

theorem exists_flat_representation {F : σ → PrimePowerFiltration W (j + 1)}
    (hF : ∀ a, IsEquivariantReplicationFamily (F a)) {E : σ → DigitSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsLocallyUniform fun ω a ↦ E a ω) :
    ∃ K, IsFlatSubcone K ∧ (∀ a, F a (E a) ∈ K) ∧ ∀ z ∈ K, IsNonpositiveOnFixedPoints z :=
  let ⟨uniform, indep⟩ := locally_uniform_pi_iff.1 hE
  exists_flat_cone_of_indep_family indep fun a ↦
    ⟨(hF a).replication_bound _ (uniform a), (hF a).eqv.idempotent_fixes_image (uniform a)⟩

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
    let ⟨_, H, f, _⟩ := exists_flat_representation (fun _ ↦ hx.is_equivariant_replication_family) (rowUniform u)
    H.finset_box_fold_split_two h f
  have addRow {N a b} (h : a ≠ b) : P N → P (N.updateRow a (N a + N b)) := by
    rintro ⟨u, k⟩
    have v : IsUnit (N.updateRow a (N a + N b)) := by
      simpa [isUnit_iff_isUnit_det, N.det_updateRow_add_self h] using u
    use v
    simp [← k, splitRows v h, splitRows u h, h.symm]
    congr 1
    · convert hx.flat _ _ (uniform_pair_of_uniform_frame (rowUniform u) h)
      apply add_dotProduct
    · exact finset_box_fold_congr_on (by simp +contextual)
  refine' (prime_power_matrix_block_induction ∅ P _ _
    (fun _ _ _ h _ ↦ addRow h) _ M hM nofun).2
  · use isUnit_one
    delta windowLogLinearForm
    simp [one_apply]
  · rintro N a u ⟨v, k⟩
    use LinearDigitRenamings.is_unit_stable_under_row_ops.scale (s := ∅) N a u v
    rw [← k]
    refine finset_box_fold_congr_on fun i _ ↦ ?_
    by_cases h : i = a <;> simp [h]
    convert hx.unit u _ ((rowUniform v).trivialObject a)
    apply smul_dotProduct
  · intro N a b h k
    -- The row addition with coefficient p follows by repeated addition.
    rw [← ZMod.natCast_zmod_val p.cast]
    induction ZMod.val _
    · simpa
    rename_i ih
    simpa [h.symm, add_smul, add_assoc] using addRow h ih

open Finset in
private theorem basis_filtration_sum_reindex (hx : IsEquivariantReplicationFamily x) (f : s ≃ s') :
    V ι x g s' = finsetBoxFold .univ fun a ↦ x (transformedBasisCoordinate ι g (f a)) := by
  obtain ⟨_, H, m, _⟩ := exists_flat_representation (fun _ ↦ hx) (transformed_basis_subfamily_uniform ι g s')
  nth_rw 1 [← s'.attach_map_val, ← univ_eq_attach, ← map_univ_equiv f, map_map]
  exact H.finset_box_map_embedding _ fun a _ ↦ m (f a)

open Finset in
/-- The basis filtration sum for a constant mass filtration depends only on the span of the selected basis vectors. -/
theorem basis_filtration_sum_eq_of_span_eq (hx : IsConstantMassDigitFiltration x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (basisImage g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have := Fact.mk (Nat.lt_of_succ_le (two_le_residue_prime p j))
  simp only [Set.image_eq_range] at e
  have independent (g : PrimePowerFinitaryAut p j) (t : Finset ℕ) :
      LinearIndependent (ZMod (p ^ (j + 1))) (fun l : t ↦ basisImage g l) :=
    ((Finsupp.linearIndependent_single_one (ZMod (p ^ (j + 1))) ℕ).map' g.1.toLinearMap g.1.ker).linearIndepOn t
  let b := Module.Basis.span (independent g s)
  let c := (Module.Basis.span (independent g' s')).map (.ofEq _ _ e.symm)
  let i := b.indexEquiv c
  let f := c.reindex i.symm
  rw [basis_filtration_sum_reindex hx.is_equivariant_replication_family (.refl s),
    basis_filtration_sum_reindex hx.is_equivariant_replication_family i]
  have u : IsUnit (b.toMatrix f).transpose := by
    simpa using IsUnit.of_mul_eq_one _ (b.toMatrix_mul_toMatrix_flip f)
  symm
  refine (finset_box_fold_congr_on fun a _ ↦ congrArg x (funext fun ω ↦ ?_)).trans
    (constant_mass_sum_unit_matrix_invariant hx (transformed_basis_subfamily_uniform ι g s) u)
  simpa [b, f, c, b.toMatrix_apply, windowLogLinearForm, map_sum] using!
    (congrArg (fun z ↦ LinearDigitRenamings.ev _ ι ω (Subtype.val z)) (b.sum_repr (f a))).symm

theorem basis_sum_eq_identity_of_supported_aut (hx : IsConstantMassDigitFiltration x m) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  symm
  apply basis_filtration_sum_eq_of_span_eq hx
  simpa [DigitFrameOperations.coordinate_submodule_eq_span_single, Submodule.map_span, Set.image_image]
    using! DigitFrameOperations.supported_aut_maps_range_onto_range hg

theorem basis_filtration_sum_nonnegative (hx : IsEquivariantReplicationFamily x) : IsNonpositiveOnFixedPoints (V ι x g s) :=
  let ⟨_, h, f, n⟩ := exists_flat_representation (fun _ ↦ hx) (transformed_basis_subfamily_uniform ι g s)
  n _ (h.finset_box_fold_mem_cone fun l hl ↦ f ⟨l, hl⟩)

theorem basis_filtration_sum_mem_compatible (hx : Eqv x) : V ι x g s ∈ IsWeightStable W ι g :=
  basis_compatible_set_is_cone.finsetBoxFold fun l _ ↦
    mem_basis_compatible_of_coord_fixed (hx.idempotent_fixes_image (transformed_basis_coordinate_uniform ι g l))

theorem basis_sum_pairing_at_mem (hx : IsEquivariantReplicationFamily x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : IsFixedOverVariable (transformedBasisCoordinate ι g i) u) :
    conePairing (V ι x g s) u = conePairing (x (transformedBasisCoordinate ι g i)) u := by
  obtain ⟨K, h, f, _⟩ := exists_flat_representation (fun _ ↦ hx) (transformed_basis_subfamily_uniform ι g s)
  have fix l := hx.eqv.idempotent_fixes_image (transformed_basis_coordinate_uniform ι g l)
  rw [V, DigitFrameOperations.IsContainedInFiltrationFlat.erase ⟨K, h, fun l hl ↦ f ⟨l, hl⟩⟩ hi, cone_box_comm]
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
  have u := transformed_basis_coordinate_uniform ι g l
  rw [(transformed_block_is_coordinate ι g l).top,
    basis_sum_pairing_at_mem hx.is_equivariant_replication_family (hβ hl) (partitionFiltration_fixed_by_stabilizer u.1),
    cone_pairing_comm, hx.mass _ u]

open Finset in
/-- Shearing the even basis sum and adjoining the full even block gives the same convolution as the odd basis sum with that block. -/
theorem shear_even_sum_box_full_eq_odd (hx : IsConstantMassDigitFiltration x m) {τ} (hτ : IsCoordinateShear (p ^ (j + 1)) (range d) τ) :
    τ • V evenIndexEmbedding x 1 (range d) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) =
      V oddIndexEmbedding x 1 (range d) ⊞₂ kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
  have q := two_le_residue_prime p j
  have u := joint_uniform_swap (even_odd_coordinate_pair_uniform q (range d))
  have e := hx.is_equivariant_replication_family
  have full := full_filtration_eq_coord_convolution (W := W) (DigitProbabilityLemmas.locally_uniform_snd_of_pair u) .univ
    (Z := restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))
    fun ω ω' ↦ by
      simp [restrictDigitCoordinates, funext_iff, prefixDigitCoordinates,
        LinearDigitRenamings.modular_digit_eq_iff_coordinate_eq q]
  have fold {A} (v : IsLocallyUniform (commonRefinement A fun ω (l : range d) ↦
      tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding l) ω)) :=
    let ⟨_, H, m, _⟩ := exists_flat_representation
      (F := Sum.elim (fun _ ↦ x) (fun _ ↦ kernelPartitionFiltration W))
      (fun a ↦ Sum.rec (fun _ ↦ e) (fun _ ↦ partitionFiltration_is_equivariant_family) a)
      (DigitProbabilityLemmas.locally_uniform_comp_equiv v (Equiv.sumArrowEquivProdArrow ..).symm)
    (H.finset_box_fold_pointwise_box (s := univ) (fun l _ ↦ m (.inl l)) (fun l _ ↦ m (.inr l))).symm
  simp [basis_filtration_sum_reindex e (.refl (range d)), full, transformedBasisCoordinate,
    basisImage, digit_linear_form_single_one, smul_finset_box_fold, e.eqv τ,
    DigitProbability.coordinate_digit_uniform q, -univ_eq_attach]
  rw [finset_box_fold_congr_on fun (l : range d) _ ↦ congrArg x ((hτ.2 l l.2).1.trans (add_comm _ _))]
  erw [fold (joint_uniform_add_left u), fold u]
  exact finset_box_fold_congr_on fun l _ ↦ hx.le_scaled_partition_of_weight_le _ _
    ((DigitProbabilityLemmas.locally_uniform_comp_equiv u (Equiv.arrowProdEquivProdArrow ..).symm).trivialObject l)

end Shukta.DigitFiltrations.CoordinateShears
